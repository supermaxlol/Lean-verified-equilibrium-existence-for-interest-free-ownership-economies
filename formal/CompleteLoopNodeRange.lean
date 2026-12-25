/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeHouse

/-!
# The capital range when returns, output and wages differ by node

`CompleteLoopTreeRange` derives the capital range for one output function and
one rent function at all nodes. Votes and chosen hours change output, returns
and wages from node to node. This file derives the range for any numbers at
the nodes that meet four bounds. Votes on the levy, votes on capacity and
chosen hours are uses of one theorem.

## The bounds (`FamNums`)

`E.Y` is output with enough capacity, and `o n` is output at node `n`.

- `out`: `o n` is at least the part `η` of `E.Y`, at capital up to the node's
  own floor.
- `ret`: claims earn at least the share `a0` of output and what is left after
  depreciation.
- `wage`, `pay`: each household earns at least its part of the share `w0` of
  output, and at most its part of all goods. The part may be zero.
- `goods`: households together never receive more than full output and
  undepreciated capital.

- `LabOK`: each household's part of labour may differ by node. After a node with
  financing closed nobody's part is larger than it was there.

## Results

- `euler_numbers` (**PROVED**): the first-order inequality at given numbers.
  Returns may differ between the children of a node.
- `node_step` (**PROVED**): the lower edge at one node from a bound on the
  children's returns and goods. It mentions no function of capital, no
  capacity and no vote, and no household has to work.
- `fam_edges_exist` (**PROVED**): the edges exist for any `a0`, `w0`, `η` above
  zero. It reuses `tree_edges_exist` on a surrogate with output `η Y` and
  patience `β η^σ`.
- `node_range` (**PROVED**): the range for any profile of floors that meets
  `FamFloor`. The floor at which capital is read may be below the floor that
  is proved.
- `family_range` (**PROVED**): the headline. Given a bound `k` on closures in a
  row, every `m` up to one level and one `M` serve every finite tree and every
  family. Capital carried out is at least `m (1-δ)^row`, where `row` counts
  closures in a row. An open node starts the count again, so the floor never
  falls below `m (1-δ)^k`, however long the tree is.
- `family_range_runs` (**PROVED**): the same with no bound on closures, with
  floors that count the run of closures.

## NEGATIVE

- `least_output_needed_NEGATIVE`: drop only `out`. For every technology there
  are edges and an economy with two dates in which the other bounds hold, each
  plan is best, and nobody carries any claims.

## Limits

- The tree is finite. No constant depends on its length.
- With no bound on closures, `out` has to hold with one `η` at floors that keep
  falling. A capacity floor that is one number does not give that.
- Curvature is not one. A household may have no labour at all.
- The levels `m` and `M` are proved to exist and are not computed.
-/

namespace CompleteLoopNodeRange

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopOneChain
  CompleteLoopCapitalRange CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopTreeRange
  CompleteLoopVoteTreeHouse CrraGeneralSigma

/-! ## The first-order inequality at given numbers -/

section Euler

variable {Nd I : Type*} [DecidableEq Nd] [Fintype Nd] {T : TreeEcon Nd I} {r : Nd → ℝ}
  {y : I → Nd → ℝ} {j : I} {a : Nd → ℝ} {σ : ℝ}

/-- **Marginal utility at a node with room to save (PROVED).** Returns may
differ between the children. -/
theorem euler_numbers (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hπ : ∀ n, 0 < T.π j n) (hdep : T.dep ≤ 1)
    (h : BestN T σ r y j a) {n : Nd} {ε : ℝ} (hε : 0 < ε)
    (hroom : T.κ n = 0 → a n + ε ≤ (1 - T.dep) * ain T j a n) :
    ∑ k ∈ univ.filter (fun k => T.tr.par k = some n), T.π j k * (cN T r y j a k ^ (-σ) * r k)
      ≤ T.π j n * cN T r y j a n ^ (-σ) := by
  have hb : Limits T j (bump a n ε) := fun k => by
    have hx : ain T j a k ≤ ain T j (bump a n ε) k := by
      rw [ain_bump]; split_ifs <;> linarith
    have hx' := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hdep)
    by_cases hk : k = n
    · subst hk
      have e : bump a k ε k = a k + ε := by simp [bump]
      rw [e]
      exact ⟨by linarith [(h.1 k).1], fun hκ => (hroom hκ).trans hx'⟩
    · have e : bump a n ε k = a k := by simp [bump, hk]
      rw [e]
      exact ⟨(h.1 k).1, fun hκ => ((h.1 k).2 hκ).trans hx'⟩
  have h1 := first_order hσ hσ1 hπ h hb
  have h2 : ∀ k, T.π j k * (cN T r y j a k ^ (-σ) * dir T r j a (bump a n ε) k)
      = ((if T.tr.par k = some n then T.π j k * (cN T r y j a k ^ (-σ) * r k) else 0)
        - if k = n then T.π j n * cN T r y j a n ^ (-σ) else 0) * ε := fun k => by
    unfold dir
    rw [ain_bump]
    by_cases hk : k = n
    · subst hk
      rw [ite_eq_right (par_ne k), ite_eq_right (par_ne k), ite_eq_left rfl]
      simp only [bump, ite_true]; ring
    · rw [ite_eq_right hk]
      simp only [bump, hk, ite_false]
      split_ifs <;> ring
  rw [sum_congr rfl fun k _ => h2 k, ← sum_mul, sum_sub_distrib, sum_ite_eq' univ n,
    ← sum_filter] at h1
  simp only [mem_univ, ite_true] at h1
  by_contra hne
  push Not at hne
  linarith [mul_pos (sub_pos.mpr hne) hε]

end Euler

/-! ## The households of a production economy, with the numbers left open -/

section Main

universe w

variable {Nd I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- The households' side of an economy on a tree: patience, starting claims,
chances and the switch. `x0 j` is household `j`'s part of the first capital
and may be zero. Returns and incomes are supplied as numbers. -/
noncomputable def houses (E : Econ I κ J) (x0 : I → ℝ) (tr : CompleteLoopTree.Tree Nd) (kap pr : Nd → ℝ) :
    TreeEcon Nd I where
  tr := tr
  K0 := E.P.K0
  R := fun _ _ => 0
  y := fun _ _ _ => 0
  F0 := fun j => x0 j * E.P.K0
  π := fun j n => E.P.β j ^ tr.rank n * pr n
  u := fun j => crraUtility (E.σ j)
  κ := kap
  dep := E.P.δ

/-- Capital at a node when `S n` is carried out of each node. -/
def capAt (E : Econ I κ J) (tr : CompleteLoopTree.Tree Nd) (S : Nd → ℝ) (n : Nd) : ℝ :=
  floorAt E tr S n

/-- Capital at a node, read in the band between the node's floor and `M`. -/
noncomputable def readK (E : Econ I κ J) (tr : CompleteLoopTree.Tree Nd) (ψ : Nd → ℝ) (M : ℝ)
    (S : Nd → ℝ) (n : Nd) : ℝ :=
  max (floorAt E tr ψ n) (min (capAt E tr S n) M)

variable {E : Econ I κ J} {tr : CompleteLoopTree.Tree Nd} {kap pr ψ : Nd → ℝ} {m M : ℝ}
  {r : Nd → ℝ} {y : I → Nd → ℝ} {a : I → Nd → ℝ} {x0 : I → ℝ}

theorem ain_sum (hx1 : ∑ j, x0 j = 1) (n : Nd) :
    ∑ j, ain (houses E x0 tr kap pr) j (a j) n = capAt E tr (fun n => ∑ j, a j n) n := by
  unfold capAt floorAt
  show ∑ j, (match tr.par n with
      | none => x0 j * E.P.K0
      | some i => a j i) = _
  rcases tr.par n with _ | i
  · show ∑ j, x0 j * E.P.K0 = E.P.K0
    rw [← sum_mul, hx1, one_mul]
  · rfl

theorem ain_nonneg' (hP : Regular E.P) (hx : ∀ j, 0 ≤ x0 j) {j : I} {b : Nd → ℝ}
    (hb : Limits (houses E x0 tr kap pr) j b) (n : Nd) : 0 ≤ ain (houses E x0 tr kap pr) j b n := by
  show 0 ≤ (match tr.par n with
      | none => x0 j * E.P.K0
      | some i => b i)
  rcases tr.par n with _ | i
  · exact mul_nonneg (hx j) hP.K0_pos.le
  · exact (hb i).1

variable [Fintype Nd] [DecidableEq Nd]

/-- **The lower edge at one node, for any numbers (PROVED).** `k` is the
floor to be shown, `Rl` a level that every child's return reaches and `W`
the most goods at any child. Both are needed only when less than `k` is
carried out. At a closed node the argument uses each household's own claims
and wages. It needs no household to work: `e` bounds what a household wants
when all goods at a child are its own, and capital's income at the node is at
least `e`. No function of capital, capacity, or votes appears. -/
theorem node_step (hP : Regular E.P) (hx : ∀ j, 0 ≤ x0 j) (hx1 : ∑ j, x0 j = 1)
    (hσ : ∀ j, 0 < E.σ j) (hσ1 : ∀ j, E.σ j ≠ 1)
    (hκ : ∀ n, kap n = 0 ∨ kap n = 1) (hp : ∀ n, 0 < pr n) {n : Nd}
    (hsum : ∑ k ∈ univ.filter (fun k => tr.par k = some n), pr k = pr n)
    (hch : ∃ k, tr.par k = some n)
    (hbest : ∀ j, BestN (houses E x0 tr kap pr) (E.σ j) r y j (a j))
    {k Rl W : ℝ} (hRl : 0 < Rl)
    (hret : ∑ j, a j n < k → ∀ c, tr.par c = some n → Rl ≤ r c)
    (hy0 : ∑ j, a j n < k → ∀ c, tr.par c = some n → ∀ j, 0 ≤ y j c)
    (hgoods : ∑ j, a j n < k → ∀ c, tr.par c = some n →
      r c * (∑ j, a j n) + ∑ j, y j c ≤ W)
    (hopen : kap n = 1 → k + ∑ j, W / (E.P.β j * Rl) ^ (1 / E.σ j)
      ≤ r n * capAt E tr (fun n => ∑ j, a j n) n + ∑ j, y j n)
    {e : ℝ} (hclosed : kap n = 0 → k ≤ (1 - E.P.δ) * capAt E tr (fun n => ∑ j, a j n) n ∧
      0 < capAt E tr (fun n => ∑ j, a j n) n ∧ 0 < e ∧
      e + (1 - E.P.δ) * capAt E tr (fun n => ∑ j, a j n) n
        ≤ r n * capAt E tr (fun n => ∑ j, a j n) n ∧
      (∀ j, W ≤ (E.P.β j * Rl) ^ (1 / E.σ j) * e) ∧
      (∑ j, a j n < k → ∀ j c, tr.par c = some n →
        y j c ≤ (E.P.β j * Rl) ^ (1 / E.σ j) * y j n)) :
    k ≤ ∑ j, a j n := by
  by_contra hlt
  push Not at hlt
  set T := houses E x0 tr kap pr with hT
  have hc0 : ∀ j i, 0 < cN T r y j (a j) i := fun j i => (hbest j).2.1 i
  have hx0 : ∀ j i, 0 ≤ ain T j (a j) i := fun j i => ain_nonneg' hP hx (hbest j).1 i
  have hin := ain_sum (E := E) (a := a) (kap := kap) (pr := pr) (tr := tr) hx1
  have hbal : ∀ i, ∑ j, cN T r y j (a j) i + ∑ j, a j i
      = r i * capAt E tr (fun n => ∑ j, a j n) i + ∑ j, y j i := fun i => by
    rw [← hin i, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by unfold cN; ring
  have hchild : ∀ j c, tr.par c = some n → cN T r y j (a j) c ≤ W := fun j c hc => by
    have h1 := hbal c
    have h2 : capAt E tr (fun n => ∑ j, a j n) c = ∑ j, a j n := by
      unfold capAt floorAt; rw [hc]
    rw [h2] at h1
    have h3 := single_le_sum (f := fun i => cN T r y i (a i) c) (fun i _ => (hc0 i c).le)
      (mem_univ j)
    have h4 : 0 ≤ ∑ j, a j c := sum_nonneg fun j _ => ((hbest j).1 c).1
    have h5 := hgoods hlt c hc
    linarith
  -- with room to save, consumption grows at some child
  have hgrow : ∀ j ε, 0 < ε → (kap n = 0 → a j n + ε ≤ (1 - E.P.δ) * ain T j (a j) n) →
      ∃ c, tr.par c = some n ∧
        (E.P.β j * Rl) ^ (1 / E.σ j) * cN T r y j (a j) n ≤ cN T r y j (a j) c :=
      fun j ε hε hroom => by
    have he := euler_numbers (T := T) (hσ j) (hσ1 j)
      (fun i => mul_pos (pow_pos (hP.β_pos j) _) (hp i)) hP.δ_le_one (hbest j) hε hroom
    have he' : ∑ c ∈ univ.filter (fun c => tr.par c = some n),
        E.P.β j ^ tr.rank c * pr c * (cN T r y j (a j) c ^ (-E.σ j) * Rl)
        ≤ E.P.β j ^ tr.rank n * pr n * cN T r y j (a j) n ^ (-E.σ j) := by
      refine le_trans (sum_le_sum fun c hcf => ?_) he
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hret hlt c (mem_filter.mp hcf).2) (Real.rpow_nonneg (hc0 j c).le _))
        (mul_pos (pow_pos (hP.β_pos j) _) (hp c)).le
    exact child_growth (hσ j) (hP.β_pos j) hRl hp (hc0 j) hch hsum he'
  -- so it consumes little
  have hlow : ∀ j ε, 0 < ε → (kap n = 0 → a j n + ε ≤ (1 - E.P.δ) * ain T j (a j) n) →
      cN T r y j (a j) n ≤ W / (E.P.β j * Rl) ^ (1 / E.σ j) := fun j ε hε hroom => by
    obtain ⟨c, hcp, hcg⟩ := hgrow j ε hε hroom
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (mul_pos (hP.β_pos j) hRl) _), mul_comm]
    exact hcg.trans (hchild j c hcp)
  rcases hκ n with h0 | h1
  · obtain ⟨h2, hK, he, h3, h4, h5⟩ := hclosed h0
    set K := capAt E tr (fun n => ∑ j, a j n) n
    set S := ∑ j, a j n with hS
    have ha0 : ∀ j, 0 ≤ a j n := fun j => ((hbest j).1 n).1
    have hS0 : 0 ≤ S := sum_nonneg fun j _ => ha0 j
    have hr0 : 0 < r n := by
      by_contra hn
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hK.le
      have := mul_nonneg (sub_nonneg.mpr hP.δ_le_one) hK.le
      linarith
    -- a household with room to save keeps a part of its claims
    have key : ∀ j, a j n < (1 - E.P.δ) * ain T j (a j) n →
        (r n * ain T j (a j) n - a j n) * S ≤ a j n * e := fun j hj => by
      obtain ⟨c, hc, hcg⟩ := hgrow j _ (sub_pos.mpr hj) fun _ => by linarith
      set B := (E.P.β j * Rl) ^ (1 / E.σ j)
      have hB : 0 < B := Real.rpow_pos_of_pos (mul_pos (hP.β_pos j) hRl) _
      have hac : ain T j (a j) c = a j n := by
        show (match tr.par c with
          | none => x0 j * E.P.K0
          | some i => a j i) = _
        rw [hc]
      have e1 : cN T r y j (a j) c ≤ r c * a j n + y j c := by
        unfold cN; rw [hac]; linarith [((hbest j).1 c).1]
      have e2 : cN T r y j (a j) n = r n * ain T j (a j) n + y j n - a j n := rfl
      have e3 := h5 hlt j c hc
      have e4 : B * (r n * ain T j (a j) n - a j n) ≤ r c * a j n := by
        rw [e2] at hcg; nlinarith
      have hrc : 0 ≤ r c := hRl.le.trans (hret hlt c hc)
      have e5 : r c * S ≤ B * e := by
        have h6 := hgoods hlt c hc
        have h7 : 0 ≤ ∑ i, y i c := sum_nonneg fun i _ => hy0 hlt c hc i
        linarith [h4 j]
      have e6 := mul_le_mul_of_nonneg_right e4 hS0
      have e7 := mul_le_mul_of_nonneg_left e5 (ha0 j)
      refine le_of_mul_le_mul_left ?_ hB
      linarith
    have hall : ∀ j, r n * S * ain T j (a j) n ≤ a j n * (e + S) ∨
        (1 - E.P.δ) * ain T j (a j) n ≤ a j n := fun j => by
      rcases lt_or_ge (a j n) ((1 - E.P.δ) * ain T j (a j) n) with hj | hj
      · left; linarith [key j hj]
      · exact Or.inr hj
    have hno : ¬ ∀ j, (1 - E.P.δ) * ain T j (a j) n ≤ a j n := fun h6 => by
      have h7 := sum_le_sum fun j (_ : j ∈ univ) => h6 j
      rw [← mul_sum, hin] at h7
      linarith
    have heS : 0 < e + S := by linarith
    rcases le_total (r n * S) ((1 - E.P.δ) * (e + S)) with hA | hB
    · have h6 : ∀ j, r n * S * ain T j (a j) n ≤ a j n * (e + S) := fun j => by
        rcases hall j with h7 | h7
        · exact h7
        · have h8 := mul_le_mul_of_nonneg_right hA (hx0 j n)
          have h9 := mul_le_mul_of_nonneg_right h7 heS.le
          linarith
      have h7 := sum_le_sum fun j (_ : j ∈ univ) => h6 j
      rw [← mul_sum, hin, ← sum_mul] at h7
      rcases hS0.eq_or_lt with hz | hz
      · -- nobody carries claims, and yet someone brought some in
        refine hno fun j => ?_
        have hzj : a j n = 0 := (sum_eq_zero_iff_of_nonneg fun i _ => ha0 i).mp hz.symm j (mem_univ j)
        by_contra hj
        push Not at hj
        obtain ⟨c, hc, hcg⟩ := hgrow j _ (sub_pos.mpr hj) fun _ => by linarith
        have hBp : 0 < (E.P.β j * Rl) ^ (1 / E.σ j) :=
          Real.rpow_pos_of_pos (mul_pos (hP.β_pos j) hRl) _
        have hac : ain T j (a j) c = a j n := by
          show (match tr.par c with
            | none => x0 j * E.P.K0
            | some i => a j i) = _
          rw [hc]
        have e1 : cN T r y j (a j) c ≤ y j c := by
          unfold cN; rw [hac, hzj]; linarith [((hbest j).1 c).1]
        have e2 : cN T r y j (a j) n = r n * ain T j (a j) n + y j n := by
          unfold cN; rw [hzj]; ring
        have e3 := h5 hlt j c hc
        rw [hzj] at hj
        have hxp : 0 < ain T j (a j) n := pos_of_mul_pos_right hj (sub_nonneg.mpr hP.δ_le_one)
        have := mul_pos hBp (mul_pos hr0 hxp)
        rw [e2] at hcg
        linarith
      · have h8 : r n * K ≤ e + S := le_of_mul_le_mul_left (by
          show S * _ ≤ S * _
          linarith) hz
        linarith
    · refine hno fun j => ?_
      rcases hall j with h7 | h7
      · have h8 := mul_le_mul_of_nonneg_right hB (hx0 j n)
        exact le_of_mul_le_mul_right (by linarith) heS
      · exact h7
  · have h2 := sum_le_sum fun j (_ : j ∈ univ) =>
      hlow j 1 one_pos fun h => absurd (h.symm.trans h1) zero_ne_one
    have h3 := hbal n
    have h4 := hopen h1
    linarith

/-! ## A family of economies, bounded by one production function

`E.Y` is output with enough capacity. Real output at a node, `o n`, may be
less. `a0` and `w0` are the least shares of output that reach capital and
labour, whatever the levy and its split, and `η` is the least part of
`E.Y` that is produced near a node's floor. -/

/-- The most household `j` would consume at a node whose children hold
capital `k`, at the least return the family allows there. -/
noncomputable def want (E : Econ I κ J) (a0 η : ℝ) (j : I) (k : ℝ) : ℝ :=
  fY E k / (E.P.β j * (a0 * (η * E.Y k) / k + (1 - E.P.δ))) ^ (1 / E.σ j)

/-- **The edges for a family**, conditions on technology, patience, the least
shares, `η`, and the factor `ζ`: a floor may rise by at most `1/ζ` when a
node is open. Nothing here mentions a tree, a vote or a capacity. -/
structure FamEdges (E : Econ I κ J) (a0 w0 η ζ m M : ℝ) : Prop where
  m_pos : 0 < m
  m_le : m ≤ M
  le_M : E.P.K0 ≤ M
  top : fY E M ≤ M
  drift : ∀ k, 0 < k → k ≤ m → k + ∑ j, want E a0 η j k
    ≤ (a0 + w0) * (η * E.Y (ζ * k)) + (1 - E.P.δ) * (ζ * k)
  hold_own : ∀ j k, 0 < k → k ≤ m → want E a0 η j k ≤ a0 * (η * E.Y k)
  hold_wage : ∀ j k, 0 < k → k ≤ m → want E a0 η j k ≤ w0 * (η * E.Y k)

/-- The surrogate: output cut by `η`, capital's share `a0`, labour's share
`w0`, and patience lowered to `β η^σ` to make up for the cut. Labour is
shared equally there, since the edges do not use the shares of labour. -/
noncomputable def sur (E : Econ I κ J) (a0 w0 η : ℝ) : Econ I κ J :=
  { E with
    P := { E.P with α := a0, γ := 1 - a0 - w0, β := fun j => E.P.β j * η ^ E.σ j }
    Y := fun K => η * E.Y K
    ℓ := fun _ => 1 / Fintype.card I
    lam := fun _ => 0 }

omit [Fintype Nd] [DecidableEq Nd] in
theorem sur_prim [Nonempty I] {lbar a0 w0 η : ℝ} (p : Prim E lbar) (ha : 0 < a0) (hw : 0 < w0)
    (haw : a0 + w0 < 1) (hη : 0 < η) (hη1 : η ≤ 1) : Prim (sur E a0 w0 η) 0 where
  reg :=
    { p.reg with
      β_pos := fun j => mul_pos (p.reg.β_pos j) (Real.rpow_pos_of_pos hη _)
      α_pos := ha
      α_lt_one := by show a0 < 1; linarith
      γ_pos := by show 0 < 1 - a0 - w0; linarith
      γ_lt_one := by show 1 - a0 - w0 < 1; linarith }
  Y_pos := fun hK => mul_pos hη (p.Y_pos hK)
  Y_mono := fun hK hKK => mul_le_mul_of_nonneg_left (p.Y_mono hK hKK) hη.le
  Y_cont := continuousOn_const.mul p.Y_cont
  Y_anti := fun {K K'} hK hKK => by
    show η * E.Y K' / K' ≤ η * E.Y K / K
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (p.Y_anti hK hKK) hη.le
  σ_pos := p.σ_pos
  σ_ne_one := p.σ_ne_one
  β_lt_one := fun j => by
    have h1 := Real.rpow_le_one hη.le hη1 (p.σ_pos j).le
    have h2 := mul_le_mul_of_nonneg_left h1 (p.reg.β_pos j).le
    show E.P.β j * η ^ E.σ j < 1
    linarith [p.β_lt_one j]
  δ_nonneg := p.δ_nonneg
  ℓ_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / Fintype.card I; positivity
  ℓ_sum := by
    show ∑ _j : I, (1 : ℝ) / Fintype.card I = 1
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel]
    exact_mod_cast Fintype.card_ne_zero
  lam_nonneg := fun _ => le_rfl
  lam_le := fun _ => le_rfl
  levy := by show a0 + (1 - a0 - w0) + 0 < 1; linarith

omit [Fintype Nd] [DecidableEq Nd] in
/-- Wanted consumption is below that in the surrogate. -/
theorem want_le_sur {lbar a0 w0 η η' : ℝ} (p : Prim E lbar) (ha : 0 < a0) (hδ1 : E.P.δ < 1)
    (hη' : 0 < η') (hη1 : η' ≤ 1) (hle : η' ≤ η) (j : I) {k : ℝ} (hk : 0 < k) :
    want E a0 η j k ≤ gj (sur E a0 w0 η') j k := by
  have hY := p.Y_pos hk
  have hd : 0 < 1 - E.P.δ := by linarith
  have hR : 0 < a0 * (η' * E.Y k) / k + (1 - E.P.δ) := by
    have : 0 < a0 * (η' * E.Y k) / k := by positivity
    linarith
  have hB := Real.rpow_pos_of_pos (mul_pos (p.reg.β_pos j) hR) (1 / E.σ j)
  have h0 : (E.P.β j * (a0 * (η' * E.Y k) / k + (1 - E.P.δ))) ^ (1 / E.σ j)
      ≤ (E.P.β j * (a0 * (η * E.Y k) / k + (1 - E.P.δ))) ^ (1 / E.σ j) := by
    refine Real.rpow_le_rpow (mul_pos (p.reg.β_pos j) hR).le
      (mul_le_mul_of_nonneg_left ?_ (p.reg.β_pos j).le) (one_div_pos.mpr (p.σ_pos j)).le
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hle hY.le) ha.le) hk.le
    linarith
  have h1 : (E.P.β j * η' ^ E.σ j * Rk (sur E a0 w0 η') k) ^ (1 / E.σ j)
      = η' * (E.P.β j * (a0 * (η' * E.Y k) / k + (1 - E.P.δ))) ^ (1 / E.σ j) := by
    have h2 : Rk (sur E a0 w0 η') k = a0 * (η' * E.Y k) / k + (1 - E.P.δ) := by
      rw [Prim.ret_eq hk]
      show a0 * (η' * E.Y k / k) + (1 - E.P.δ) = _
      ring
    rw [h2, show E.P.β j * η' ^ E.σ j * (a0 * (η' * E.Y k) / k + (1 - E.P.δ))
      = η' ^ E.σ j * (E.P.β j * (a0 * (η' * E.Y k) / k + (1 - E.P.δ))) by ring,
      Real.mul_rpow (Real.rpow_nonneg hη'.le _) (mul_pos (p.reg.β_pos j) hR).le,
      ← Real.rpow_mul hη'.le, mul_one_div_cancel (p.σ_pos j).ne', Real.rpow_one]
  have hf : 0 < fY E k := add_pos hY (mul_pos hd hk)
  refine (div_le_div_of_nonneg_left hf.le hB h0).trans ?_
  show _ ≤ (η' * E.Y k + (1 - E.P.δ) * k)
    / (E.P.β j * η' ^ E.σ j * Rk (sur E a0 w0 η') k) ^ (1 / E.σ j)
  rw [h1, div_le_div_iff₀ hB (mul_pos hη' hB)]
  have h3 : η' * fY E k ≤ η' * E.Y k + (1 - E.P.δ) * k := by
    have := mul_le_mul_of_nonneg_right hη1 (mul_nonneg hd.le hk.le)
    unfold fY; linarith
  have := mul_le_mul_of_nonneg_right h3 hB.le
  linarith

omit [Fintype Nd] [DecidableEq Nd] in
/-- **The edges for a family exist (PROVED)**, whatever the least shares, the
least part of output and the factor `ζ`, as long as each is above zero. -/
theorem fam_edges_exist [Nonempty I] {lbar a0 w0 η ζ : ℝ} (p : Prim E lbar) (ha : 0 < a0)
    (hw : 0 < w0) (haw : a0 + w0 < 1) (hη : 0 < η) (hη1 : η ≤ 1) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1)
    (h0 : Tendsto (fun K => E.Y K / K) (𝓝[>] 0) atTop)
    (hinf : Tendsto (fun K => E.Y K / K) atTop (𝓝 0)) :
    ∃ m M, FamEdges E a0 w0 η ζ m M ∧ m ≤ E.P.K0 := by
  have hd : 0 < 1 - E.P.δ := by linarith
  have haw0 := add_pos ha hw
  have ha1 : a0 ≤ 1 := by linarith
  set η' := η * ζ / 2 * a0 with hη'
  have hη'0 : 0 < η' := by positivity
  have hηζ : η * ζ ≤ η := mul_le_of_le_one_right hη.le hζ1
  have hηh : η' ≤ η * ζ / 2 := mul_le_of_le_one_right (by positivity) ha1
  have hle : η' ≤ η := by linarith
  have hηa : η' ≤ a0 * η := by
    have := mul_le_mul_of_nonneg_right (show η * ζ / 2 ≤ η by linarith) ha.le
    linarith
  have q := sur_prim p ha hw haw hη'0 (hle.trans hη1)
  have e1 : ∀ K, (sur E a0 w0 η').Y K / K = η' * (E.Y K / K) := fun K => mul_div_assoc _ _ _
  obtain ⟨m0, _, e⟩ := tree_edges_exist q hδ hδ1
    (fun j => by show (0 : ℝ) < 1 / Fintype.card I; positivity)
    (by simp only [e1]; exact h0.const_mul_atTop hη'0)
    (by simp only [e1]; simpa using hinf.const_mul η')
  obtain ⟨M, hM0, hMY⟩ : ∃ M, E.P.K0 ≤ M ∧ E.Y M / M < E.P.δ :=
    ((eventually_ge_atTop E.P.K0).and (hinf.eventually_lt_const hδ)).exists
  obtain ⟨m, hm, hmm, hmY⟩ : ∃ m, 0 < m ∧ m ≤ m0 ∧ 1 / ((a0 + w0) * η') ≤ E.Y m / m :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (((eventually_le_nhds e.m_pos).filter_mono nhdsWithin_le_nhds).and
        (h0.eventually_ge_atTop _))).exists
  have hg : ∀ j k, 0 < k → want E a0 η j k ≤ gj (sur E a0 w0 η') j k := fun j k hk =>
    want_le_sur p ha hδ1 hη'0 (hle.trans hη1) hle j hk
  -- what a household wants is a small part of output
  have hs : ∀ j k, 0 < k → k ≤ m → want E a0 η j k ≤ w0 * (η' * E.Y k) := fun j k hk hkm => by
    refine (hg j k hk).trans ((e.hold j k hk (hkm.trans hmm)).trans ?_)
    show (1 : ℝ) / Fintype.card I * ((1 - a0 - (1 - a0 - w0) - 0) * (η' * E.Y k)) ≤ _
    rw [show 1 - a0 - (1 - a0 - w0) - 0 = w0 by ring]
    refine mul_le_of_le_one_left (by have := p.Y_pos hk; positivity) ?_
    rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
    exact_mod_cast Fintype.card_pos (α := I)
  refine ⟨m, M, ⟨hm, hmm.trans (e.m_le.trans hM0), hM0, ?_, fun k hk hkm => ?_,
    fun j k hk hkm => ?_, fun j k hk hkm => ?_⟩, hmm.trans e.m_le⟩
  · rw [div_lt_iff₀ (p.reg.K0_pos.trans_le hM0)] at hMY
    unfold fY; linarith
  · have h1 := e.drift k hk (hkm.trans hmm)
    have h2 := sum_le_sum fun j (_ : j ∈ univ) => hg j k hk
    have h3 : flo (sur E a0 w0 η') 0 ((1 - (sur E a0 w0 η').P.δ) * k)
        = (a0 + w0) * (η' * E.Y ((1 - E.P.δ) * k)) + (1 - E.P.δ) * ((1 - E.P.δ) * k) := by
      unfold flo
      show (1 - (1 - a0 - w0) - 0) * (η' * E.Y ((1 - E.P.δ) * k)) + _ = _
      rw [show 1 - (1 - a0 - w0) - 0 = a0 + w0 by ring]; rfl
    rw [h3] at h1
    have hYk := p.Y_pos hk
    -- output at `ζ k` is at least `ζ` times output at `k`
    have h4 : ζ * E.Y k ≤ E.Y (ζ * k) := by
      have := p.Y_anti (mul_pos hζ hk) (mul_le_of_le_one_left hk.le hζ1)
      rw [div_le_div_iff₀ hk (mul_pos hζ hk)] at this
      refine le_of_mul_le_mul_right ?_ hk
      linarith
    have h5 : E.Y ((1 - E.P.δ) * k) ≤ E.Y k :=
      p.Y_mono (mul_pos hd hk) (mul_le_of_le_one_left hk.le (by linarith))
    have h6 : k ≤ (a0 + w0) * η' * E.Y k := by
      have := hmY.trans (p.Y_anti hk hkm)
      rw [div_le_div_iff₀ (mul_pos haw0 hη'0) hk] at this
      linarith
    have h7 := mul_le_mul_of_nonneg_left h5 (mul_pos haw0 hη'0).le
    have h8 := mul_le_mul_of_nonneg_left h4 (mul_pos haw0 hη).le
    have h9 : (1 - E.P.δ) * ((1 - E.P.δ) * k) ≤ k :=
      (mul_le_of_le_one_left (mul_pos hd hk).le (by linarith)).trans
        (mul_le_of_le_one_left hk.le (by linarith))
    have h10 : 0 ≤ (1 - E.P.δ) * (ζ * k) := by positivity
    have h11 : (a0 + w0) * η' * E.Y k + (a0 + w0) * η' * E.Y k
        ≤ (a0 + w0) * η * (ζ * E.Y k) := by
      have := mul_le_mul_of_nonneg_right hηh (mul_pos haw0 hYk).le
      linarith
    linarith
  · have hY := (p.Y_pos hk).le
    have h1 := mul_le_mul_of_nonneg_right hηa hY
    have h2 := mul_le_of_le_one_left (mul_nonneg hη'0.le hY) (show w0 ≤ 1 by linarith)
    linarith [hs j k hk hkm]
  · exact (hs j k hk hkm).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hle (p.Y_pos hk).le) hw.le)

omit [Fintype Nd] [DecidableEq Nd] in
/-- Any lower `m` does as well. -/
theorem FamEdges.lower {a0 w0 η ζ m' : ℝ} (e : FamEdges E a0 w0 η ζ m M) (h0 : 0 < m')
    (h : m' ≤ m) : FamEdges E a0 w0 η ζ m' M :=
  ⟨h0, h.trans e.m_le, e.le_M, e.top, fun k hk hkm => e.drift k hk (hkm.trans h),
    fun j k hk hkm => e.hold_own j k hk (hkm.trans h),
    fun j k hk hkm => e.hold_wage j k hk (hkm.trans h)⟩

/-- **A profile of floors** for the capital carried out of each node, at most
`m`. At a closed node the floor falls by the factor `1 - δ`. After an open
node it may rise by any factor up to `1/ζ`. -/
structure FamFloor (E : Econ I κ J) (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (ζ m : ℝ)
    (ψ : Nd → ℝ) : Prop where
  pos : ∀ n, 0 < ψ n
  le : ∀ n, ψ n ≤ m
  opn : ∀ n, kap n = 1 → ζ * ψ n ≤ floorAt E tr ψ n
  cls : ∀ n, kap n = 0 → ψ n ≤ (1 - E.P.δ) * floorAt E tr ψ n

omit [Fintype Nd] [DecidableEq Nd] in
/-- The floors of `CompleteLoopTreeRange` are one case. -/
theorem NodeFloor.fam (f : NodeFloor E tr kap m ψ) : FamFloor E tr kap (1 - E.P.δ) m ψ :=
  ⟨f.pos, f.le, f.opn, fun n h => f.cls n (by rw [h]; exact zero_ne_one)⟩

/-- **Labour shares at each node.** They add up to one everywhere. After a node with
financing closed no share is larger than it was there, so nobody waits for a rise in
pay to run claims down. Elsewhere they may move in any way. -/
structure LabOK (lb : I → Nd → ℝ) (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) : Prop where
  nonneg : ∀ j n, 0 ≤ lb j n
  sum : ∀ n, ∑ j, lb j n = 1
  shut : ∀ j n k, kap n = 0 → tr.par k = some n → lb j k ≤ lb j n

omit [Fintype Nd] [DecidableEq Nd] in
/-- Shares that never move are one case. -/
theorem labOK_const {lbar : ℝ} (p : Prim E lbar) : LabOK (fun j (_ : Nd) => E.ℓ j) tr kap :=
  ⟨fun j _ => p.ℓ_nonneg j, fun _ => p.ℓ_sum, fun _ _ _ _ _ => le_rfl⟩

/-- **Numbers at each node that meet the family's bounds.** `o n` is output
at the node. Capital is read in a band whose floor is `θ`, and `ψ` is the
floor to be proved, which may be higher. How the numbers come about, by a
capacity, a vote on the levy or a choice of hours, does not matter. `lb` is labour by
node, and stays at `E.ℓ` when it is not named. -/
structure FamNums (E : Econ I κ J) (tr : CompleteLoopTree.Tree Nd) (a0 w0 η m M : ℝ)
    (θ ψ S o r : Nd → ℝ) (y : I → Nd → ℝ) (lb : I → Nd → ℝ := fun j _ => E.ℓ j) : Prop where
  /-- at least the part `η` of full output, at capital up to the node's own floor -/
  out : ∀ n x, 0 < x → x ≤ floorAt E tr ψ n → x ≤ readK E tr θ M S n → x ≤ m →
    η * E.Y x ≤ o n
  /-- capital is paid at least the share `a0` -/
  ret : ∀ n, a0 * o n / readK E tr θ M S n + (1 - E.P.δ) ≤ r n
  /-- each household earns at least its part of the share `w0` -/
  wage : ∀ j n, lb j n * (w0 * o n) ≤ y j n
  /-- no household earns more than its part of all goods -/
  pay : ∀ j n, y j n ≤ lb j n * fY E (readK E tr θ M S n)
  /-- households together never receive more than full output -/
  goods : ∀ n, r n * readK E tr θ M S n + ∑ j, y j n ≤ fY E (readK E tr θ M S n)

/-- **The capital range for any family (PROVED).** Whatever the numbers at
the nodes, if they meet the family's bounds then the capital that households
carry out of every node with a next date is between the node's floor and
`M`. Returns, output and wages may differ between any two nodes. -/
theorem node_range {lbar a0 w0 η ζ : ℝ} (p : Prim E lbar) (ha : 0 < a0) (hw : 0 < w0)
    (hη : 0 < η) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hδ1 : E.P.δ < 1) (e : FamEdges E a0 w0 η ζ m M) (f : FamFloor E tr kap ζ m ψ)
    {θ : Nd → ℝ} (hθ : ∀ n, 0 < θ n) (hθψ : ∀ n, θ n ≤ ψ n)
    (hx : ∀ j, 0 ≤ x0 j) (hx1 : ∑ j, x0 j = 1)
    (hκ : ∀ n, kap n = 0 ∨ kap n = 1) (hp : ∀ n, 0 < pr n)
    (hsum : ∀ n, (∃ k, tr.par k = some n) →
      ∑ k ∈ univ.filter (fun k => tr.par k = some n), pr k = pr n)
    {o : Nd → ℝ} {lb : I → Nd → ℝ} (hlb : LabOK lb tr kap)
    (F : FamNums E tr a0 w0 η m M θ ψ (fun n => ∑ j, a j n) o r y lb)
    (hbest : ∀ j, BestN (houses E x0 tr kap pr) (E.σ j) r y j (a j)) :
    ∀ n, (∃ k, tr.par k = some n) → ψ n ≤ ∑ j, a j n ∧ ∑ j, a j n ≤ M := by
  set S : Nd → ℝ := fun n => ∑ j, a j n with hS
  have hd : 0 < 1 - E.P.δ := by linarith
  have hlo : ∀ n, 0 < floorAt E tr ψ n := fun n => by
    unfold floorAt
    rcases tr.par n with _ | k
    · exact p.reg.K0_pos
    · exact f.pos k
  have hlo' : ∀ n, 0 < floorAt E tr θ n ∧ floorAt E tr θ n ≤ floorAt E tr ψ n := fun n => by
    unfold floorAt
    rcases tr.par n with _ | k
    · exact ⟨p.reg.K0_pos, le_rfl⟩
    · exact ⟨hθ k, hθψ k⟩
  have hrK : ∀ n, 0 < readK E tr θ M S n := fun n => (hlo' n).1.trans_le (le_max_left _ _)
  have ho : ∀ n, 0 < o n := fun n => by
    have h1 : 0 < min (min (floorAt E tr ψ n) (readK E tr θ M S n)) m :=
      lt_min (lt_min (hlo n) (hrK n)) e.m_pos
    exact (mul_pos hη (p.Y_pos h1)).trans_le (F.out n _ h1
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
      (min_le_right _ _))
  have hR0 : ∀ n, 1 - E.P.δ ≤ r n := fun n => by
    have h2 := div_pos (mul_pos ha (ho n)) (hrK n)
    linarith [F.ret n]
  have step : ∀ n, (∃ k, tr.par k = some n) → floorAt E tr ψ n ≤ capAt E tr S n →
      capAt E tr S n ≤ M → ψ n ≤ S n ∧ S n ≤ M := by
    intro n hch h1 h2
    have hK : readK E tr θ M S n = capAt E tr S n := clamp_id ((hlo' n).2.trans h1) h2
    have hK0 : 0 < capAt E tr S n := (hlo n).trans_le h1
    have hret := F.ret n
    have hgoods := F.goods n
    rw [hK] at hret hgoods
    have hrK' : a0 * o n + (1 - E.P.δ) * capAt E tr S n ≤ r n * capAt E tr S n := by
      have := mul_le_mul_of_nonneg_right hret hK0.le
      rwa [add_mul, div_mul_cancel₀ _ hK0.ne'] at this
    have hwag : w0 * o n ≤ ∑ j, y j n := by
      calc w0 * o n = ∑ j, lb j n * (w0 * o n) := by rw [← sum_mul, hlb.sum, one_mul]
        _ ≤ _ := sum_le_sum fun j _ => F.wage j n
    have hk0 := f.pos n
    have hkm := f.le n
    constructor
    · have hYk := p.Y_pos hk0
      -- a child reads a capital between `S n` and the floor `ψ n`
      have hrd : S n < ψ n → ∀ c, tr.par c = some n → floorAt E tr ψ c = ψ n ∧
          S n ≤ readK E tr θ M S c ∧ readK E tr θ M S c ≤ ψ n := fun hlt c hc => by
        have h3 : floorAt E tr ψ c = ψ n := by unfold floorAt; rw [hc]
        have h4 : capAt E tr S c = S n := by unfold capAt floorAt; rw [hc]
        have h5 : floorAt E tr θ c = θ n := by unfold floorAt; rw [hc]
        have h6 : S n ≤ M := hlt.le.trans (hkm.trans e.m_le)
        refine ⟨h3, ?_, ?_⟩ <;> unfold readK <;> rw [h4, h5, min_eq_left h6]
        · exact le_max_right _ _
        · exact max_le (hθψ n) hlt.le
      have hRl : 0 < a0 * (η * E.Y (ψ n)) / ψ n + (1 - E.P.δ) := by
        have : 0 < a0 * (η * E.Y (ψ n)) / ψ n := by positivity
        linarith
      refine node_step (W := fY E (ψ n)) (e := a0 * o n) p.reg hx hx1 p.σ_pos p.σ_ne_one hκ hp (hsum n hch)
        hch hbest hRl (fun hlt c hc => ?_) (fun hlt c hc j => ?_) (fun hlt c hc => ?_)
        (fun hop => ?_) fun hcl => ?_
      · obtain ⟨h3, h4, h5⟩ := hrd hlt c hc
        have h6 := hrK c
        have h7 := F.out c _ h6 (h5.trans h3.ge) le_rfl (h5.trans hkm)
        have h8 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h7 ha.le) h6.le
        have h9 := mul_le_mul_of_nonneg_left (p.Y_anti h6 h5) (mul_pos ha hη).le
        have e1 : ∀ x : ℝ, a0 * (η * E.Y x) / x = a0 * η * (E.Y x / x) := fun x => by ring
        rw [e1] at h8 ⊢
        linarith [F.ret c]
      · exact (mul_nonneg (hlb.nonneg j c) (mul_pos hw (ho c)).le).trans (F.wage j c)
      · obtain ⟨h3, h4, h5⟩ := hrd hlt c hc
        have h6 := F.goods c
        have h7 := mul_le_mul_of_nonneg_left h4 (hd.le.trans (hR0 c))
        have h8 := p.Y_mono (hrK c) h5
        have h9 := mul_le_mul_of_nonneg_left h5 hd.le
        unfold fY at h6 ⊢
        linarith
      · have h3 := e.drift _ hk0 hkm
        have h4 := f.opn n hop
        have h5 := F.out n _ (mul_pos hζ hk0) h4 (hK ▸ h4.trans h1) ((mul_le_of_le_one_left hk0.le hζ1).trans hkm)
        have h6 := mul_le_mul_of_nonneg_left h5 (add_pos ha hw).le
        have h7 := mul_le_mul_of_nonneg_left (h4.trans h1) hd.le
        unfold want at h3
        linarith
      · have h3 := f.cls n hcl
        have h4 : (1 - E.P.δ) * floorAt E tr ψ n ≤ floorAt E tr ψ n := by
          nlinarith [p.δ_nonneg, hlo n]
        have h5 := F.out n _ hk0 (h3.trans h4) (hK ▸ (h3.trans h4).trans h1) hkm
        have hB : ∀ j, 0 < (E.P.β j * (a0 * (η * E.Y (ψ n)) / ψ n + (1 - E.P.δ))) ^ (1 / E.σ j) :=
          fun j => Real.rpow_pos_of_pos (mul_pos (p.reg.β_pos j) hRl) _
        refine ⟨h3.trans (mul_le_mul_of_nonneg_left h1 hd.le), hK0, mul_pos ha (ho n), hrK',
          fun j => ?_, fun hlt j c hc => ?_⟩
        · have h6 := e.hold_own j _ hk0 hkm
          have h7 := mul_le_mul_of_nonneg_left h5 ha.le
          unfold want at h6
          rw [div_le_iff₀ (hB j)] at h6
          have h8 := mul_le_mul_of_nonneg_right h7 (hB j).le
          linarith
        · obtain ⟨-, -, h6⟩ := hrd hlt c hc
          have h7 : fY E (readK E tr θ M S c) ≤ fY E (ψ n) :=
            add_le_add (p.Y_mono (hrK c) h6) (mul_le_mul_of_nonneg_left h6 hd.le)
          have h8 := e.hold_wage j _ hk0 hkm
          unfold want at h8
          rw [div_le_iff₀ (hB j)] at h8
          have h9 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hw.le) (hB j).le
          have h10 := mul_le_mul_of_nonneg_left (h7.trans (h8.trans h9)) (hlb.nonneg j n)
          have h11 := mul_le_mul_of_nonneg_left (F.wage j n) (hB j).le
          have h12 := mul_le_mul_of_nonneg_right (hlb.shut j n c hcl hc)
            (show 0 ≤ fY E (readK E tr θ M S c) from
              (add_pos (p.Y_pos (hrK c)) (mul_pos hd (hrK c))).le)
          linarith [F.pay j c]
    · have h3 : S n ≤ r n * capAt E tr S n + ∑ j, y j n := by
        have h4 := ain_sum (E := E) (a := a) (kap := kap) (pr := pr) (tr := tr) hx1 n
        rw [show capAt E tr S n = _ from h4.symm, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        have := (hbest j).2.1 n
        unfold cN at this
        linarith
      have h4 := p.Y_mono hK0 h2
      have h5 := mul_le_mul_of_nonneg_left h2 hd.le
      have h6 := e.top
      unfold fY at hgoods h6
      linarith
  have band : ∀ n, floorAt E tr ψ n ≤ capAt E tr S n ∧ capAt E tr S n ≤ M := by
    refine Tree.induction tr _ (fun n hn => ?_) fun n i hn ih => ?_
    · unfold capAt floorAt; rw [hn]; exact ⟨le_rfl, e.le_M⟩
    · have h1 := step i ⟨n, hn⟩ ih.1 ih.2
      unfold capAt floorAt; rw [hn]; exact h1
  exact fun n hn => step n hn (band n).1 (band n).2

/-! ## Floors that start again after an open node -/

/-- Closures in a row up to a node, with `k` steps of history read. -/
noncomputable def rowF (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) : ℕ → Nd → ℕ
  | 0, _ => 0
  | k + 1, n =>
    let b := match tr.par n with
      | none => 0
      | some i => rowF tr kap k i
    open Classical in if kap n = 1 then 0 else b + 1

/-- Closures in a row up to and including node `n`. An open node starts the
count again. -/
noncomputable def row (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (n : Nd) : ℕ :=
  rowF tr kap (tr.rank n + 1) n

/-- Closures in a row just before node `n`. -/
noncomputable def rowBefore (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (n : Nd) : ℕ :=
  match tr.par n with
  | none => 0
  | some i => row tr kap i

omit [Fintype Nd] [DecidableEq Nd] in
open Classical in
theorem row_eq (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (n : Nd) :
    row tr kap n = if kap n = 1 then 0 else rowBefore tr kap n + 1 := by
  unfold row rowBefore
  rcases hp : tr.par n with _ | i
  · simp only [rowF, hp]
  · simp only [rowF, hp]
    rw [tr.rank_par n i hp]
    rfl

omit [Fintype Nd] [DecidableEq Nd] in
/-- Closures in a row are at most the run of closures. -/
theorem row_le_run (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (n : Nd) :
    row tr kap n ≤ run tr kap n := by
  classical
  refine Tree.induction tr (fun n => row tr kap n ≤ run tr kap n) (fun n hn => ?_)
    (fun n i hn ih => ?_) n
  · rw [row_eq, run_eq]
    unfold rowBefore runBefore
    rw [hn]
    split_ifs <;> simp
  · rw [row_eq, run_eq]
    unfold rowBefore runBefore
    rw [hn]
    split_ifs
    · exact Nat.zero_le _
    · simpa using ih

omit [Fintype Nd] [DecidableEq Nd] in
/-- Closures in a row are at most the date plus one. -/
theorem row_le_rank (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (n : Nd) :
    row tr kap n ≤ tr.rank n + 1 := by
  classical
  refine Tree.induction tr (fun n => row tr kap n ≤ tr.rank n + 1) (fun n hn => ?_)
    (fun n i hn ih => ?_) n
  · rw [row_eq]
    unfold rowBefore
    rw [hn]
    split_ifs <;> simp
  · rw [row_eq, tr.rank_par n i hn]
    unfold rowBefore
    rw [hn]
    split_ifs
    · exact Nat.zero_le _
    · simpa using ih

omit [Fintype Nd] [DecidableEq Nd] in
/-- **Floors that start again, from a low start (PROVED).** As in `row_floor`, but
the start may be as low as `m (1-δ)^k` when financing is open there. The nodes
after it are back at `m`, so a low start is not passed on. -/
theorem row_floor_from {lbar : ℝ} (p : Prim E lbar) (hδ1 : E.P.δ < 1) (hm : 0 < m) {k : ℕ}
    (h0 : ∀ n, tr.par n = none → m ≤ E.P.K0 ∨ kap n = 1 ∧ (1 - E.P.δ) ^ k * m ≤ E.P.K0)
    (hk : ∀ n, row tr kap n ≤ k) :
    FamFloor E tr kap ((1 - E.P.δ) ^ k) m fun n => m * (1 - E.P.δ) ^ row tr kap n := by
  classical
  have hq0 : 0 < 1 - E.P.δ := by linarith
  have hq1 : 1 - E.P.δ ≤ 1 := by linarith [p.δ_nonneg]
  have hkb : ∀ n, rowBefore tr kap n ≤ k := fun n => by
    unfold rowBefore
    rcases tr.par n with _ | i
    · exact Nat.zero_le _
    · exact hk i
  have hb : ∀ n, m * (1 - E.P.δ) ^ rowBefore tr kap n
        ≤ floorAt E tr (fun n => m * (1 - E.P.δ) ^ row tr kap n) n ∨
      kap n = 1 ∧ (1 - E.P.δ) ^ k * m
        ≤ floorAt E tr (fun n => m * (1 - E.P.δ) ^ row tr kap n) n := fun n => by
    unfold floorAt rowBefore
    rcases hp : tr.par n with _ | i
    · simpa using h0 n hp
    · exact .inl le_rfl
  refine ⟨fun n => by positivity, fun n => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · exact mul_le_of_le_one_right hm.le (pow_le_one₀ hq0.le hq1)
  · rw [row_eq, ite_eq_left hn, pow_zero, mul_one]
    rcases hb n with h | h
    · refine le_trans ?_ h
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 (hkb n)) hm.le
    · exact h.2
  · rcases hb n with h | h
    · rw [row_eq, ite_eq_right (by rw [hn]; exact zero_ne_one), pow_succ]
      have := mul_le_mul_of_nonneg_left h hq0.le
      linarith
    · rw [hn] at h; exact absurd h.1 zero_ne_one

omit [Fintype Nd] [DecidableEq Nd] in
/-- **Floors that start again (PROVED).** With at most `k` closures in a row,
the floor `m (1-δ)^row` is a profile for `ζ = (1-δ)^k`. It is back at `m`
after every open node, so no floor depends on the length of the tree. -/
theorem row_floor {lbar : ℝ} (p : Prim E lbar) (hδ1 : E.P.δ < 1) (hm : 0 < m) (hmK : m ≤ E.P.K0)
    {k : ℕ} (hk : ∀ n, row tr kap n ≤ k) :
    FamFloor E tr kap ((1 - E.P.δ) ^ k) m fun n => m * (1 - E.P.δ) ^ row tr kap n :=
  row_floor_from p hδ1 hm (fun _ _ => .inl hmK) hk

/-- **What a family of numbers has to meet on a tree**: the switch is open or
closed, chances are positive and add up, the numbers meet the bounds, and
each household's claims are best for it at those numbers. -/
structure FamOn (E : Econ I κ J) (x0 : I → ℝ) (tr : CompleteLoopTree.Tree Nd) (kap pr : Nd → ℝ)
    (a0 w0 η m M : ℝ) (θ ψ o r : Nd → ℝ) (y a : I → Nd → ℝ)
    (lb : I → Nd → ℝ := fun j _ => E.ℓ j) : Prop where
  x0_nonneg : ∀ j, 0 ≤ x0 j
  x0_sum : ∑ j, x0 j = 1
  θ_pos : ∀ n, 0 < θ n
  θ_le : ∀ n, θ n ≤ ψ n
  open_or : ∀ n, kap n = 0 ∨ kap n = 1
  p_pos : ∀ n, 0 < pr n
  p_sum : ∀ n, (∃ k, tr.par k = some n) →
    ∑ k ∈ univ.filter (fun k => tr.par k = some n), pr k = pr n
  lab : LabOK lb tr kap
  nums : FamNums E tr a0 w0 η m M θ ψ (fun n => ∑ j, a j n) o r y lb
  best : ∀ j, BestN (houses E x0 tr kap pr) (E.σ j) r y j (a j)

omit [Fintype Nd] [DecidableEq Nd] in
/-- **One range for every family and every tree (PROVED).** Take the least
shares `a0`, `w0`, the least part of output `η`, and a bound `k` on closures
in a row. Then every `m` up to one level `m1`, and one `M`, serve every finite
tree, whatever its length and chances, and every family of numbers that
meets the bounds.
Capital carried out of a node is at least `m (1-δ)^row`, so it is never
below `m (1-δ)^k`, and it is at most `M`. -/
theorem family_range [Nonempty I] {lbar a0 w0 η : ℝ} (p : Prim E lbar) (ha : 0 < a0)
    (hw : 0 < w0) (haw : a0 + w0 < 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1)
    (h0 : Tendsto (fun K => E.Y K / K) (𝓝[>] 0) atTop)
    (hinf : Tendsto (fun K => E.Y K / K) atTop (𝓝 0)) (k : ℕ) :
    ∃ m1 M, 0 < m1 ∧ m1 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ ∀ m, 0 < m → m ≤ m1 →
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (tr : CompleteLoopTree.Tree Nd)
        (x0 : I → ℝ) (kap pr θ o r : Nd → ℝ) (y a lb : I → Nd → ℝ), (∀ n, row tr kap n ≤ k) →
        FamOn E x0 tr kap pr a0 w0 η m M θ (fun n => m * (1 - E.P.δ) ^ row tr kap n) o r y a lb →
        ∀ n, (∃ c, tr.par c = some n) →
          m * (1 - E.P.δ) ^ row tr kap n ≤ ∑ j, a j n ∧ ∑ j, a j n ≤ M := by
  have hd : 0 < 1 - E.P.δ := by linarith
  have hz := pow_pos hd k
  have hz1 : (1 - E.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le (by linarith)
  obtain ⟨m, M, e, hmK⟩ := fam_edges_exist p ha hw haw hη hη1 hz hz1 hδ hδ1 h0 hinf
  refine ⟨m, M, e.m_pos, hmK, e.le_M, fun m' hm' hmm' Nd _ _ tr x0 kap pr θ o r y a lb hk F => ?_⟩
  exact node_range p ha hw hη hz hz1 hδ1 (e.lower hm' hmm')
    (row_floor p hδ1 hm' (hmm'.trans hmK) hk) F.θ_pos F.θ_le
    F.x0_nonneg F.x0_sum F.open_or F.p_pos F.p_sum F.lab F.nums F.best

/-- **The range from any start (PROVED).** Edges found once serve any start of
capital up to `M`. It may be below `m`, down to `m (1-δ)^k`, when financing is
open there. The floors and the top do not change. -/
theorem family_range_from {lbar a0 w0 η m1 M m : ℝ} {k : ℕ} (p : Prim E lbar) (ha : 0 < a0)
    (hw : 0 < w0) (hη : 0 < η) (hδ1 : E.P.δ < 1)
    (e : FamEdges E a0 w0 η ((1 - E.P.δ) ^ k) m1 M) (hm : 0 < m) (hmm : m ≤ m1)
    {tr : CompleteLoopTree.Tree Nd} {x0 : I → ℝ} {kap pr θ o r : Nd → ℝ} {y a lb : I → Nd → ℝ}
    (h0 : ∀ n, tr.par n = none → m ≤ E.P.K0 ∨ kap n = 1 ∧ (1 - E.P.δ) ^ k * m ≤ E.P.K0)
    (hk : ∀ n, row tr kap n ≤ k)
    (F : FamOn E x0 tr kap pr a0 w0 η m M θ (fun n => m * (1 - E.P.δ) ^ row tr kap n) o r y a lb) :
    ∀ n, (∃ c, tr.par c = some n) →
      m * (1 - E.P.δ) ^ row tr kap n ≤ ∑ j, a j n ∧ ∑ j, a j n ≤ M := by
  have hd : 0 < 1 - E.P.δ := by linarith
  exact node_range p ha hw hη (pow_pos hd k) (pow_le_one₀ hd.le (by linarith [p.δ_nonneg])) hδ1
    (e.lower hm hmm) (row_floor_from p hδ1 hm h0 hk) F.θ_pos F.θ_le
    F.x0_nonneg F.x0_sum F.open_or F.p_pos F.p_sum F.lab F.nums F.best

omit [Fintype Nd] [DecidableEq Nd] in
/-- **The same with no bound on closures (PROVED)**, for floors that count
the run of closures. Here the part `η` must be produced at a node whose
floor has fallen, so the floor for capacity has to fall with it. -/
theorem family_range_runs [Nonempty I] {lbar a0 w0 η : ℝ} (p : Prim E lbar) (ha : 0 < a0)
    (hw : 0 < w0) (haw : a0 + w0 < 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1)
    (h0 : Tendsto (fun K => E.Y K / K) (𝓝[>] 0) atTop)
    (hinf : Tendsto (fun K => E.Y K / K) atTop (𝓝 0)) :
    ∃ m1 M, 0 < m1 ∧ m1 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ ∀ m, 0 < m → m ≤ m1 →
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (tr : CompleteLoopTree.Tree Nd)
        (x0 : I → ℝ) (kap pr θ o r : Nd → ℝ) (y a lb : I → Nd → ℝ),
        FamOn E x0 tr kap pr a0 w0 η m M θ (fun n => m * (1 - E.P.δ) ^ run tr kap n) o r y a lb →
        ∀ n, (∃ c, tr.par c = some n) →
          m * (1 - E.P.δ) ^ run tr kap n ≤ ∑ j, a j n ∧ ∑ j, a j n ≤ M := by
  have hd : 0 < 1 - E.P.δ := by linarith
  have hz1 : 1 - E.P.δ ≤ 1 := by linarith
  obtain ⟨m, M, e, hmK⟩ := fam_edges_exist p ha hw haw hη hη1 hd hz1 hδ hδ1 h0 hinf
  refine ⟨m, M, e.m_pos, hmK, e.le_M, fun m' hm' hmm' Nd _ _ tr x0 kap pr θ o r y a lb F => ?_⟩
  exact node_range p ha hw hη hd hz1 hδ1 (e.lower hm' hmm')
    (NodeFloor.fam (run_floor p hδ1 hm' (hmm'.trans hmK)))
    F.θ_pos F.θ_le F.x0_nonneg F.x0_sum F.open_or F.p_pos F.p_sum F.lab F.nums F.best

end Main

/-! ## NEGATIVE: no least output -/

section Negative

/-- Two dates: a root and one child. -/
def two : CompleteLoopTree.Tree (Fin 2) where
  par := fun n => if n = 0 then none else some 0
  rank := fun n => n.val
  rank_par := fun n m h => by
    fin_cases n
    · simp at h
    · simp at h; subst h; rfl
  rank_root := fun n h => by
    fin_cases n
    · rfl
    · simp at h

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] {E : Econ I κ J}

/-- **NEGATIVE: drop only the least output `out`.** Two dates, financing open
at both. Capacity at the second date is gone, so claims there earn only what
is left after depreciation, and all goods made go to labour. Every other
bound holds, for any least shares, and each plan is best. Nobody carries any
claims, so capital is below every floor above zero. -/
theorem no_capacity_NEGATIVE {lbar a0 w0 m M : ℝ} (p : Prim E lbar) (hδ1 : E.P.δ < 1)
    (hx : ∀ j, E.P.x0 j = E.ℓ j) (hK : E.P.K0 = m) (hm : 0 < m) (hmM : m ≤ M) (hY : m ≤ E.Y m) :
    ∃ (o r : Fin 2 → ℝ) (y a : I → Fin 2 → ℝ),
      (∀ n, a0 * o n / readK E two (fun _ => m) M (fun n => ∑ j, a j n) n + (1 - E.P.δ) ≤ r n) ∧
      (∀ j n, E.ℓ j * (w0 * o n) ≤ y j n) ∧
      (∀ j n, y j n ≤ E.ℓ j * fY E (readK E two (fun _ => m) M (fun n => ∑ j, a j n) n)) ∧
      (∀ n, r n * readK E two (fun _ => m) M (fun n => ∑ j, a j n) n + ∑ j, y j n
        ≤ fY E (readK E two (fun _ => m) M (fun n => ∑ j, a j n) n)) ∧
      (∀ j, BestN (houses E E.P.x0 two (fun _ => 1) (fun _ => 1)) (E.σ j) r y j (a j)) ∧
      ∑ j, a j 0 = 0 := by
  have hd : 0 < 1 - E.P.δ := by linarith
  have hℓ : ∀ j, 0 < E.ℓ j := fun j => by rw [← hx j]; exact p.reg.x0_pos j
  have hYm := p.Y_pos hm
  have hr : ∀ n, readK E two (fun _ => m) M (fun n => ∑ j : I, (fun _ _ => (0 : ℝ)) j n) n = m :=
      fun n => by
    unfold readK capAt floorAt
    fin_cases n
    · show max E.P.K0 (min E.P.K0 M) = m
      rw [hK, min_eq_left hmM, max_self]
    · show max m (min (∑ _j : I, (0 : ℝ)) M) = m
      rw [sum_const_zero]
      exact max_eq_left ((min_le_left _ _).trans hm.le)
  have hf : E.Y m ≤ fY E m := by
    have := mul_pos hd hm
    unfold fY; linarith
  refine ⟨fun _ => 0, fun _ => 1 - E.P.δ, fun j n => if n = 0 then 0 else E.ℓ j * E.Y m,
    fun _ _ => 0, fun n => ?_, fun j n => ?_, fun j n => ?_, fun n => ?_, fun j => ?_, by simp⟩
  · simp
  · rw [mul_zero, mul_zero]
    show 0 ≤ if n = 0 then (0 : ℝ) else E.ℓ j * E.Y m
    split_ifs
    · exact le_rfl
    · exact (mul_pos (hℓ j) hYm).le
  · rw [hr]
    show (if n = 0 then (0 : ℝ) else E.ℓ j * E.Y m) ≤ _
    split_ifs
    · exact mul_nonneg (hℓ j).le (hYm.le.trans hf)
    · exact mul_le_mul_of_nonneg_left hf (hℓ j).le
  · rw [hr]
    have hs : ∑ j, (if n = 0 then (0 : ℝ) else E.ℓ j * E.Y m) ≤ E.Y m := by
      by_cases hn : n = 0
      · simp only [ite_eq_left hn, sum_const_zero]; exact hYm.le
      · simp only [ite_eq_right hn]; rw [← sum_mul, p.ℓ_sum, one_mul]
    show (1 - E.P.δ) * m + ∑ j, (if n = 0 then (0 : ℝ) else E.ℓ j * E.Y m) ≤ _
    unfold fY; linarith
  · set T := houses E E.P.x0 two (fun _ => 1) (fun _ => 1) with hT
    set r : Fin 2 → ℝ := fun _ => 1 - E.P.δ
    set y : I → Fin 2 → ℝ := fun j n => if n = 0 then 0 else E.ℓ j * E.Y m with hy
    have c0 : ∀ b : Fin 2 → ℝ, cN T r y j b 0 = (1 - E.P.δ) * (E.ℓ j * m) - b 0 := fun b => by
      show (1 - E.P.δ) * (E.P.x0 j * E.P.K0) + 0 - b 0 = _
      rw [hx, hK]; ring
    have c1 : ∀ b : Fin 2 → ℝ, cN T r y j b 1
        = (1 - E.P.δ) * b 0 + E.ℓ j * E.Y m - b 1 := fun b => rfl
    have hA : 0 < (1 - E.P.δ) * (E.ℓ j * m) := mul_pos hd (mul_pos (hℓ j) hm)
    have hB : 0 < E.ℓ j * E.Y m := mul_pos (hℓ j) hYm
    refine ⟨fun n => ⟨le_rfl, fun h => absurd h one_ne_zero⟩, fun n => ?_, fun b hb hbc => ?_⟩
    · fin_cases n
      · show 0 < cN T r y j (fun _ => 0) 0
        rw [c0]; simpa using hA
      · show 0 < cN T r y j (fun _ => 0) 1
        rw [c1]; simpa using hB
    · unfold uN
      rw [Fin.sum_univ_two, Fin.sum_univ_two, c0, c0, c1, c1]
      have hb0 := (hb 0).1
      have hb1 := (hb 1).1
      have h0 := hbc 0
      have h1 := hbc 1
      rw [c0] at h0
      rw [c1] at h1
      simp only [sub_zero, mul_zero, zero_add]
      have g0 := (crra_supergradient_general (p.σ_pos j) (p.σ_ne_one j) hA).2 _ h0
      have g1 := (crra_supergradient_general (p.σ_pos j) (p.σ_ne_one j) hB).2 _ h1
      have e0 : T.π j 0 = 1 := by
        show E.P.β j ^ 0 * 1 = 1; simp
      have e1 : T.π j 1 = E.P.β j := by
        show E.P.β j ^ 1 * 1 = _; simp
      rw [e0, e1]
      set A := (1 - E.P.δ) * (E.ℓ j * m) with hAd
      set B := E.ℓ j * E.Y m with hBd
      have hAB : A ≤ B := by
        have h2 : E.ℓ j * m ≤ B := mul_le_mul_of_nonneg_left hY (hℓ j).le
        have h3 : A ≤ E.ℓ j * m :=
          mul_le_of_le_one_left (mul_pos (hℓ j) hm).le (by linarith [p.δ_nonneg])
        exact h3.trans h2
      have hmu : B ^ (-E.σ j) ≤ A ^ (-E.σ j) :=
        Real.rpow_le_rpow_of_nonpos hA hAB (by linarith [p.σ_pos j])
      have hB' := Real.rpow_pos_of_pos hB (-E.σ j)
      have hβ := p.reg.β_pos j
      have h2 := mul_le_mul_of_nonneg_left g1 hβ.le
      have hbd : E.P.β j * (1 - E.P.δ) ≤ 1 := by
        have := p.β_lt_one j
        nlinarith [p.δ_nonneg]
      have h4 : E.P.β j * (B ^ (-E.σ j) * ((1 - E.P.δ) * b 0)) ≤ A ^ (-E.σ j) * b 0 := by
        calc E.P.β j * (B ^ (-E.σ j) * ((1 - E.P.δ) * b 0))
            = (E.P.β j * (1 - E.P.δ)) * (B ^ (-E.σ j) * b 0) := by ring
          _ ≤ 1 * (B ^ (-E.σ j) * b 0) :=
              mul_le_mul_of_nonneg_right hbd (mul_nonneg hB'.le hb0)
          _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hmu hb0
      have h5 : 0 ≤ E.P.β j * (B ^ (-E.σ j) * b 1) := by positivity
      linarith

/-- The economy with first capital `m` and first claims in proportion to labour. -/
def startAt (E : Econ I κ J) (m : ℝ) : Econ I κ J :=
  { E with P := { E.P with K0 := m, x0 := E.ℓ } }

/-- **NEGATIVE: the least output is needed.** For every technology, patience,
least shares, `η` and `ζ` there are a floor `m` and a top `M` that meet every
condition of `FamEdges`, and an economy that starts at `m`, in which every
bound but the least output `out` holds, each plan is best, and nobody
carries any claims. So capital falls below the floor. -/
theorem least_output_needed_NEGATIVE [Nonempty I] {lbar a0 w0 η ζ : ℝ} (p : Prim E lbar)
    (ha : 0 < a0) (hw : 0 < w0) (haw : a0 + w0 < 1) (hη : 0 < η) (hη1 : η ≤ 1) (hζ : 0 < ζ)
    (hζ1 : ζ ≤ 1) (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j)
    (h0 : Tendsto (fun K => E.Y K / K) (𝓝[>] 0) atTop)
    (hinf : Tendsto (fun K => E.Y K / K) atTop (𝓝 0)) :
    ∃ m M, 0 < m ∧ FamEdges (startAt E m) a0 w0 η ζ m M ∧
      ∃ (o r : Fin 2 → ℝ) (y a : I → Fin 2 → ℝ),
        (∀ n, a0 * o n / readK (startAt E m) two (fun _ => m) M (fun n => ∑ j, a j n) n
          + (1 - E.P.δ) ≤ r n) ∧
        (∀ j n, E.ℓ j * (w0 * o n) ≤ y j n) ∧
        (∀ j n, y j n
          ≤ E.ℓ j * fY E (readK (startAt E m) two (fun _ => m) M (fun n => ∑ j, a j n) n)) ∧
        (∀ n, r n * readK (startAt E m) two (fun _ => m) M (fun n => ∑ j, a j n) n + ∑ j, y j n
          ≤ fY E (readK (startAt E m) two (fun _ => m) M (fun n => ∑ j, a j n) n)) ∧
        (∀ j, BestN (houses (startAt E m) E.ℓ two (fun _ => 1) (fun _ => 1)) (E.σ j) r y j (a j)) ∧
        ∑ j, a j 0 = 0 := by
  obtain ⟨m1, M, e, -⟩ := fam_edges_exist p ha hw haw hη hη1 hζ hζ1 hδ hδ1 h0 hinf
  obtain ⟨m, hm, hmm, hmY⟩ : ∃ m, 0 < m ∧ m ≤ m1 ∧ 1 ≤ E.Y m / m :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      (((eventually_le_nhds e.m_pos).filter_mono nhdsWithin_le_nhds).and
        (h0.eventually_ge_atTop _))).exists
  rw [le_div_iff₀ hm, one_mul] at hmY
  have e' := e.lower hm hmm
  have p' : Prim (startAt E m) lbar :=
    { p with
      reg := { p.reg with
        K0_pos := hm
        x0_pos := hℓ
        x0_sum := p.ℓ_sum } }
  exact ⟨m, M, hm, ⟨hm, e'.m_le, e'.m_le, e'.top, e'.drift, e'.hold_own, e'.hold_wage⟩,
    no_capacity_NEGATIVE p' hδ1 (fun _ => rfl) rfl hm e'.m_le hmY⟩

end Negative

end CompleteLoopNodeRange

#print axioms CompleteLoopNodeRange.euler_numbers
#print axioms CompleteLoopNodeRange.ain_sum
#print axioms CompleteLoopNodeRange.ain_nonneg'
#print axioms CompleteLoopNodeRange.node_step
#print axioms CompleteLoopNodeRange.sur_prim
#print axioms CompleteLoopNodeRange.want_le_sur
#print axioms CompleteLoopNodeRange.fam_edges_exist
#print axioms CompleteLoopNodeRange.FamEdges.lower
#print axioms CompleteLoopNodeRange.NodeFloor.fam
#print axioms CompleteLoopNodeRange.labOK_const
#print axioms CompleteLoopNodeRange.node_range
#print axioms CompleteLoopNodeRange.row_eq
#print axioms CompleteLoopNodeRange.row_le_run
#print axioms CompleteLoopNodeRange.row_le_rank
#print axioms CompleteLoopNodeRange.row_floor_from
#print axioms CompleteLoopNodeRange.row_floor
#print axioms CompleteLoopNodeRange.family_range
#print axioms CompleteLoopNodeRange.family_range_from
#print axioms CompleteLoopNodeRange.family_range_runs
#print axioms CompleteLoopNodeRange.no_capacity_NEGATIVE
#print axioms CompleteLoopNodeRange.least_output_needed_NEGATIVE
#print axioms CompleteLoopNodeRange.labOK_const
