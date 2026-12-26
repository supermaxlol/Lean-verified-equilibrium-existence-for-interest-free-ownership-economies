/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopNodeRange
import CompleteLoopVoteTreeRange

/-!
# Capital keeps a floor when households may owe a little

In the core all claims are capital, and that keeps capital above a floor. When households may owe, all
claims are capital and debts. This file shows that the floor holds all the same when the limits on
loans are small beside it.

## The argument

- After an open node the goods that others owe are added to what one household can eat. With small
  limits this at most doubles it. An economy with less patience (`half`) has room for that, so the
  core's edges are used and the floor doesn't depend on the limits.
- At a shut node the argument runs on the households that hold claims. Who brings in a debt can't bring
  capital back. The others keep at least what is left of all capital after wear, and all debts are taken off
  that. So the floor has to fall a little faster than capital wears.

## PROVED

- `loan_step`: the floor at one node, for any numbers.
- `loan_range`: the band for capital on every finite tree, for any economy whose numbers meet the bounds
  of `CompleteLoopNodeRange` and limits that meet `SmallLims`.
- `want_half`: with patience cut by `2 ^ σ` a household wants twice as much.

## What is assumed about the limits

- `Lims`: a limit is never negative, and **while financing is shut it wears down as capital does**. This is
  a rule about loans, not a result.
- `SmallLims`: all loans together are at most half the least capital and half of the goods it makes, the
  floor leaves room for them at a shut node, and after a shut node nobody may owe more than its labour can carry.

## Limits

- The tree is finite, but no constant depends on its length.
- That small enough limits meet `SmallLims` is shown in `CompleteLoopBorrowTree`.
-/

namespace CompleteLoopBorrowFloor

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopOneChain
  CompleteLoopCapitalRange CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopTreeRange
  CompleteLoopVoteTreeHouse CompleteLoopNodeRange CrraGeneralSigma

universe w

variable {Nd I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## The limit on loans, node by node -/

/-- The limit that was in force when a node is reached. Nobody owes at the start. -/
def bef (tr : CompleteLoopTree.Tree Nd) (s : I → Nd → ℝ) (j : I) (n : Nd) : ℝ :=
  match tr.par n with
  | none => 0
  | some i => s j i

omit [Fintype I] in
theorem bef_child {tr : CompleteLoopTree.Tree Nd} {s : I → Nd → ℝ} {j : I} {n c : Nd}
    (h : tr.par c = some n) : bef tr s j c = s j n := by unfold bef; rw [h]

/-- **The limits on loans.** `s j n` is the most that household `j` may owe out of node `n`.
Where financing is open it may be any number that is not negative. While financing is shut
it wears down as capital does. This binds where another date can follow. -/
structure Lims (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (δ : ℝ) (s : I → Nd → ℝ) : Prop where
  nonneg : ∀ j n, 0 ≤ s j n
  shut : ∀ j n, kap n = 0 → (∃ c, tr.par c = some n) → s j n = (1 - δ) * bef tr s j n

omit [Fintype I] in
theorem Lims.bef_nonneg {tr : CompleteLoopTree.Tree Nd} {kap : Nd → ℝ} {δ : ℝ} {s : I → Nd → ℝ}
    (l : Lims tr kap δ s) (j : I) (n : Nd) : 0 ≤ bef tr s j n := by
  unfold bef
  rcases tr.par n with _ | i
  · exact le_rfl
  · exact l.nonneg j i

/-- Income when plans are counted from the limit: what is owed at most costs the return,
and the new limit is paid out. -/
noncomputable def lift (tr : CompleteLoopTree.Tree Nd) (s : I → Nd → ℝ) (r : Nd → ℝ)
    (y : I → Nd → ℝ) (j : I) (n : Nd) : ℝ := y j n - r n * bef tr s j n + s j n

variable {E : Econ I κ J} {tr : CompleteLoopTree.Tree Nd} {kap pr : Nd → ℝ} {s : I → Nd → ℝ}
  {r : Nd → ℝ} {y : I → Nd → ℝ} {p : I → Nd → ℝ} {x0 : I → ℝ}

/-- Claims brought into a node, below zero for who owes. -/
noncomputable def xIn (E : Econ I κ J) (x0 : I → ℝ) (tr : CompleteLoopTree.Tree Nd) (kap pr : Nd → ℝ)
    (s p : I → Nd → ℝ) (j : I) (n : Nd) : ℝ := ain (houses E x0 tr kap pr) j (p j) n - bef tr s j n

/-- Claims brought in, debts taken off, add up to capital. -/
theorem xIn_sum (hx1 : ∑ j, x0 j = 1) (n : Nd) :
    ∑ j, xIn E x0 tr kap pr s p j n = capAt E tr (fun n => ∑ j, (p j n - s j n)) n := by
  unfold xIn capAt floorAt bef
  show ∑ j, ((match tr.par n with
      | none => x0 j * E.P.K0
      | some i => p j i) - _) = _
  rcases tr.par n with _ | i
  · show ∑ j, (x0 j * E.P.K0 - 0) = E.P.K0
    simp only [sub_zero]
    rw [← sum_mul, hx1, one_mul]
  · rfl

/-- What a household consumes, in claims and not in the lifted plan. -/
theorem eat_eq (j : I) (n : Nd) : cN (houses E x0 tr kap pr) r (lift tr s r y) j (p j) n
    = r n * xIn E x0 tr kap pr s p j n + y j n - (p j n - s j n) := by
  unfold cN lift xIn; ring

theorem xIn_child {j : I} {n c : Nd} (h : tr.par c = some n) :
    xIn E x0 tr kap pr s p j c = p j n - s j n := by
  unfold xIn
  rw [bef_child h]
  show (match tr.par c with
      | none => x0 j * E.P.K0
      | some i => p j i) - _ = _
  rw [h]

variable [Fintype Nd] [DecidableEq Nd]

/-- **The lower edge at one node when households may owe (PROVED).** As
`CompleteLoopNodeRange.node_step`, with limits on loans. `W` is the most goods at a child
when others owe all they may, and at a shut node the floor leaves room for all loans. -/
theorem loan_step (hP : Regular E.P) (hx1 : ∑ j, x0 j = 1)
    (hσ : ∀ j, 0 < E.σ j) (hσ1 : ∀ j, E.σ j ≠ 1) (l : Lims tr kap E.P.δ s)
    (hκ : ∀ n, kap n = 0 ∨ kap n = 1) (hp : ∀ n, 0 < pr n) {n : Nd}
    (hsum : ∑ k ∈ univ.filter (fun k => tr.par k = some n), pr k = pr n)
    (hch : ∃ k, tr.par k = some n)
    (hbest : ∀ j, BestN (houses E x0 tr kap pr) (E.σ j) r (lift tr s r y) j (p j))
    {k Rl W : ℝ} (hRl : 0 < Rl)
    (hret : ∑ j, (p j n - s j n) < k → ∀ c, tr.par c = some n → Rl ≤ r c)
    (hy0 : ∑ j, (p j n - s j n) < k → ∀ c, tr.par c = some n → 0 ≤ ∑ j, y j c)
    (hgoods : ∑ j, (p j n - s j n) < k → ∀ c, tr.par c = some n →
      r c * (∑ j, (p j n - s j n) + ∑ j, s j n) + ∑ j, y j c + ∑ j, s j c ≤ W)
    (hopen : kap n = 1 → k + ∑ j, W / (E.P.β j * Rl) ^ (1 / E.σ j)
      ≤ r n * capAt E tr (fun n => ∑ j, (p j n - s j n)) n + ∑ j, y j n)
    {e : ℝ} (hclosed : kap n = 0 →
      k + ∑ j, s j n ≤ (1 - E.P.δ) * capAt E tr (fun n => ∑ j, (p j n - s j n)) n ∧
      0 < capAt E tr (fun n => ∑ j, (p j n - s j n)) n ∧ 0 < e ∧
      e + (1 - E.P.δ) * capAt E tr (fun n => ∑ j, (p j n - s j n)) n
        ≤ r n * capAt E tr (fun n => ∑ j, (p j n - s j n)) n ∧
      (∀ j, W ≤ (E.P.β j * Rl) ^ (1 / E.σ j) * e) ∧
      (∑ j, (p j n - s j n) < k → ∀ j c, tr.par c = some n →
        y j c + s j c ≤ (E.P.β j * Rl) ^ (1 / E.σ j) * y j n)) :
    k ≤ ∑ j, (p j n - s j n) := by
  by_contra hlt
  push Not at hlt
  set T := houses E x0 tr kap pr with hT
  set y' := lift tr s r y with hy'
  set K := capAt E tr (fun n => ∑ j, (p j n - s j n)) n with hKdef
  set S := ∑ j, (p j n - s j n) with hS
  set x : I → ℝ := fun j => xIn E x0 tr kap pr s p j n with hxdef
  have hc0 : ∀ j i, 0 < cN T r y' j (p j) i := fun j i => (hbest j).2.1 i
  have hin : ∑ j, x j = K := xIn_sum hx1 n
  have hbal : ∑ j, cN T r y' j (p j) n + S = r n * K + ∑ j, y j n := by
    rw [← hin, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [eat_eq]; ring
  have hs0 : 0 ≤ ∑ j, s j n := sum_nonneg fun j _ => l.nonneg j n
  have hB : ∀ j, 0 < (E.P.β j * Rl) ^ (1 / E.σ j) := fun j =>
    Real.rpow_pos_of_pos (mul_pos (hP.β_pos j) hRl) _
  have hrc : ∀ c, tr.par c = some n → 0 ≤ r c := fun c hc => hRl.le.trans (hret hlt c hc)
  have hchild : ∀ j c, tr.par c = some n → cN T r y' j (p j) c ≤ W := fun j c hc => by
    have h3 := single_le_sum (f := fun i => cN T r y' i (p i) c) (fun i _ => (hc0 i c).le)
      (mem_univ j)
    have h1 : ∑ i, cN T r y' i (p i) c = r c * S + ∑ i, y i c - ∑ i, (p i c - s i c) := by
      rw [hS, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [eat_eq, xIn_child hc]
    have h4 : 0 ≤ ∑ i, p i c := sum_nonneg fun i _ => ((hbest i).1 c).1
    have h5 := hgoods hlt c hc
    have h6 := mul_nonneg (hrc c hc) hs0
    rw [sum_sub_distrib] at h1
    linarith
  -- with room to save, consumption grows at some child
  have hgrow : ∀ j ε, 0 < ε → (kap n = 0 → p j n + ε ≤ (1 - E.P.δ) * ain T j (p j) n) →
      ∃ c, tr.par c = some n ∧
        (E.P.β j * Rl) ^ (1 / E.σ j) * cN T r y' j (p j) n ≤ cN T r y' j (p j) c :=
      fun j ε hε hroom => by
    have he := euler_numbers (T := T) (hσ j) (hσ1 j)
      (fun i => mul_pos (pow_pos (hP.β_pos j) _) (hp i)) hP.δ_le_one (hbest j) hε hroom
    have he' : ∑ c ∈ univ.filter (fun c => tr.par c = some n),
        E.P.β j ^ tr.rank c * pr c * (cN T r y' j (p j) c ^ (-E.σ j) * Rl)
        ≤ E.P.β j ^ tr.rank n * pr n * cN T r y' j (p j) n ^ (-E.σ j) := by
      refine le_trans (sum_le_sum fun c hcf => ?_) he
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hret hlt c (mem_filter.mp hcf).2) (Real.rpow_nonneg (hc0 j c).le _))
        (mul_pos (pow_pos (hP.β_pos j) _) (hp c)).le
    exact child_growth (hσ j) (hP.β_pos j) hRl hp (hc0 j) hch hsum he'
  rcases hκ n with h0 | h1
  · obtain ⟨h2, hK, he, h3, h4, h5⟩ := hclosed h0
    set a : I → ℝ := fun j => p j n - s j n with ha
    set Sp := ∑ j, max 0 (a j) with hSp
    have hd := sub_nonneg.mpr hP.δ_le_one
    have hSp0 : 0 ≤ Sp := sum_nonneg fun j _ => le_max_left _ _
    -- claims without the debts are at most capital and all limits
    have hSpS : Sp ≤ S + ∑ j, s j n := by
      rw [hS, ← sum_add_distrib]
      exact sum_le_sum fun j _ => max_le (by linarith [((hbest j).1 n).1])
        (by linarith [l.nonneg j n])
    have hr0 : 0 < r n := by
      by_contra hn
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hK.le
      have := mul_nonneg hd hK.le
      linarith
    -- a household with claims and room to save keeps a part of them
    have key : ∀ j, 0 < x j → a j < (1 - E.P.δ) * x j → 0 < a j ∧
        (r n * x j - a j) * Sp ≤ a j * e := fun j hx hj => by
      obtain ⟨c, hc, hcg⟩ := hgrow j _ (sub_pos.mpr hj) fun _ => by
        have h6 := l.shut j n h0 hch
        show _ ≤ (1 - E.P.δ) * _
        have h7 : x j = ain T j (p j) n - bef tr s j n := rfl
        rw [h7]; simp only [ha]; linarith
      have e1 : cN T r y' j (p j) c ≤ r c * a j + y j c + s j c := by
        rw [eat_eq, xIn_child hc]; linarith [((hbest j).1 c).1]
      have e2 : cN T r y' j (p j) n = r n * x j + y j n - a j := eat_eq j n
      have e3 := h5 hlt j c hc
      have e4 : (E.P.β j * Rl) ^ (1 / E.σ j) * (r n * x j - a j) ≤ r c * a j := by
        rw [e2] at hcg; linarith
      have hpos : 0 < a j := by
        by_contra hn
        push Not at hn
        have h6 := mul_pos (hB j) (show 0 < r n * x j - a j by linarith [mul_pos hr0 hx])
        have h7 := mul_nonpos_of_nonneg_of_nonpos (hrc c hc) hn
        linarith
      have e5 : r c * Sp ≤ (E.P.β j * Rl) ^ (1 / E.σ j) * e := by
        have h6 := hgoods hlt c hc
        have h7 : 0 ≤ ∑ i, y i c := hy0 hlt c hc
        have h8 : 0 ≤ ∑ i, s i c := sum_nonneg fun i _ => l.nonneg i c
        have h9 := mul_le_mul_of_nonneg_left hSpS (hrc c hc)
        linarith [h4 j]
      have e6 := mul_le_mul_of_nonneg_right e4 hSp0
      have e7 := mul_le_mul_of_nonneg_left e5 hpos.le
      refine ⟨hpos, le_of_mul_le_mul_left ?_ (hB j)⟩
      linarith
    have hmax : ∀ j, 0 ≤ max 0 (a j) := fun j => le_max_left _ _
    have hno : ¬ ∀ j, (1 - E.P.δ) * x j ≤ max 0 (a j) := fun h6 => by
      have h7 := sum_le_sum fun j (_ : j ∈ univ) => h6 j
      rw [← mul_sum, hin] at h7
      linarith
    have heS : 0 < e + Sp := by linarith
    have hall : ∀ j, r n * Sp * x j ≤ max 0 (a j) * (e + Sp) ∨
        (1 - E.P.δ) * x j ≤ max 0 (a j) := fun j => by
      rcases le_or_gt (x j) 0 with hx | hx
      · exact Or.inr ((mul_nonpos_of_nonneg_of_nonpos hd hx).trans (hmax j))
      · rcases lt_or_ge (a j) ((1 - E.P.δ) * x j) with hj | hj
        · obtain ⟨h6, h7⟩ := key j hx hj
          left; rw [max_eq_right h6.le]; linarith
        · exact Or.inr (hj.trans (le_max_right _ _))
    rcases le_total (r n * Sp) ((1 - E.P.δ) * (e + Sp)) with hA | hA
    · have h6 : ∀ j, r n * Sp * x j ≤ max 0 (a j) * (e + Sp) := fun j => by
        rcases hall j with h7 | h7
        · exact h7
        · rcases le_or_gt (x j) 0 with hx | hx
          · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr0.le hSp0) hx).trans
              (mul_nonneg (hmax j) heS.le)
          · have h8 := mul_le_mul_of_nonneg_right hA hx.le
            have h9 := mul_le_mul_of_nonneg_right h7 heS.le
            linarith
      have h7 := sum_le_sum fun j (_ : j ∈ univ) => h6 j
      rw [← mul_sum, hin, ← sum_mul] at h7
      rcases hSp0.eq_or_lt with hz | hz
      · -- nobody carries claims, and yet someone brought some in
        refine hno fun j => ?_
        have hzj : max 0 (a j) = 0 :=
          (sum_eq_zero_iff_of_nonneg fun i _ => hmax i).mp hz.symm j (mem_univ j)
        by_contra hj
        push Not at hj
        rw [hzj] at hj
        have hxp : 0 < x j := pos_of_mul_pos_right hj hd
        have h8 := (key j hxp (((le_max_right 0 (a j)).trans hzj.le).trans_lt hj)).1
        rw [max_eq_right h8.le] at hzj
        linarith
      · have h8 : r n * K ≤ e + Sp := le_of_mul_le_mul_left (by linarith) hz
        linarith
    · refine hno fun j => ?_
      rcases hall j with h7 | h7
      · rcases le_or_gt (x j) 0 with hx | hx
        · exact (mul_nonpos_of_nonneg_of_nonpos hd hx).trans (hmax j)
        · have h8 := mul_le_mul_of_nonneg_right hA hx.le
          exact le_of_mul_le_mul_right (by linarith) heS
      · exact h7
  · have h2 := sum_le_sum fun j (_ : j ∈ univ) => by
      obtain ⟨c, hcp, hcg⟩ := hgrow j 1 one_pos fun h => absurd (h.symm.trans h1) zero_ne_one
      have : cN T r y' j (p j) n ≤ W / (E.P.β j * Rl) ^ (1 / E.σ j) := by
        rw [le_div_iff₀ (hB j), mul_comm]
        exact hcg.trans (hchild j c hcp)
      exact this
    have h4 := hopen h1
    linarith

/-! ## The range for a family of economies -/

/-- The same economy with patience cut so that wanted consumption doubles. It makes room
for goods that others owe. -/
noncomputable def half (E : Econ I κ J) : Econ I κ J :=
  { E with P := { E.P with β := fun j => E.P.β j / 2 ^ E.σ j } }

omit [Fintype Nd] [DecidableEq Nd] in
theorem half_prim {lbar : ℝ} (q : Prim E lbar) : Prim (half E) lbar where
  reg :=
    { q.reg with
      β_pos := fun j => div_pos (q.reg.β_pos j) (Real.rpow_pos_of_pos two_pos _) }
  Y_pos := q.Y_pos
  Y_mono := q.Y_mono
  Y_cont := q.Y_cont
  Y_anti := q.Y_anti
  σ_pos := q.σ_pos
  σ_ne_one := q.σ_ne_one
  β_lt_one := fun j => by
    have h1 : (1 : ℝ) ≤ 2 ^ E.σ j := Real.one_le_rpow one_le_two (q.σ_pos j).le
    exact (div_le_self (q.reg.β_pos j).le h1).trans_lt (q.β_lt_one j)
  δ_nonneg := q.δ_nonneg
  ℓ_nonneg := q.ℓ_nonneg
  ℓ_sum := q.ℓ_sum
  lam_nonneg := q.lam_nonneg
  lam_le := q.lam_le
  levy := q.levy

omit [Fintype Nd] [DecidableEq Nd] in
theorem want_half {lbar a0 η : ℝ} (q : Prim E lbar) (j : I) {k : ℝ}
    (hR : 0 < a0 * (η * E.Y k) / k + (1 - E.P.δ)) :
    want (half E) a0 η j k
      = 2 * fY E k / (E.P.β j * (a0 * (η * E.Y k) / k + (1 - E.P.δ))) ^ (1 / E.σ j) := by
  have h2 : (0 : ℝ) < 2 ^ E.σ j := Real.rpow_pos_of_pos two_pos _
  have h3 := mul_pos (q.reg.β_pos j) hR
  show fY E k / (E.P.β j / 2 ^ E.σ j * (a0 * (η * E.Y k) / k + (1 - E.P.δ))) ^ (1 / E.σ j) = _
  rw [show E.P.β j / 2 ^ E.σ j * (a0 * (η * E.Y k) / k + (1 - E.P.δ))
      = E.P.β j * (a0 * (η * E.Y k) / k + (1 - E.P.δ)) / 2 ^ E.σ j by ring,
    Real.div_rpow h3.le h2.le, ← Real.rpow_mul two_pos.le, mul_one_div_cancel (q.σ_pos j).ne',
    Real.rpow_one]
  have := (Real.rpow_pos_of_pos h3 (1 / E.σ j)).ne'
  field_simp

/-- **Limits that are small beside the floors.** `θ` is where capital is read from below and
`ψ` the floor to be proved. -/
structure SmallLims (E : Econ I κ J) (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ)
    (s lb : I → Nd → ℝ) (θ ψ : Nd → ℝ) : Prop where
  /-- all loans together are at most half the least capital -/
  cap : ∀ n, 2 * ∑ j, s j n ≤ θ n
  /-- and at most half of the goods at that capital -/
  goods : ∀ n c, tr.par c = some n → 2 * ∑ j, s j c ≤ fY E (ψ n)
  /-- at a shut node the floor falls far enough to leave room for them -/
  room : ∀ n, kap n = 0 → ψ n + ∑ j, s j n ≤ (1 - E.P.δ) * floorAt E tr ψ n
  /-- after a shut node nobody may owe more than its part of labour can carry -/
  work : ∀ j n c, kap n = 0 → tr.par c = some n → s j c ≤ lb j n * fY E (ψ n)

/-- **The range of capital when payments pass between households (PROVED).** As `loan_range`, with one
more part `g` in incomes. What one gets another gives, at the same node. At a shut node it takes at most the
part `x` of a household's pay. -/
theorem loan_range_pay {lbar a0 w0 η ζ m M : ℝ} (q : Prim E lbar) (ha : 0 < a0) (hw : 0 < w0)
    (hη : 0 < η) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hδ1 : E.P.δ < 1) (e : FamEdges (half E) a0 w0 η ζ m M) {ψ : Nd → ℝ}
    (f : FamFloor E tr kap ζ m ψ)
    {θ : Nd → ℝ} (hθ : ∀ n, 0 < θ n) (hθψ : ∀ n, θ n ≤ ψ n)
    (hx1 : ∑ j, x0 j = 1)
    (hκ : ∀ n, kap n = 0 ∨ kap n = 1) (hp : ∀ n, 0 < pr n)
    (hsum : ∀ n, (∃ k, tr.par k = some n) →
      ∑ k ∈ univ.filter (fun k => tr.par k = some n), pr k = pr n)
    {o : Nd → ℝ} {lb : I → Nd → ℝ} (hlb : LabOK lb tr kap)
    (l : Lims tr kap E.P.δ s) (sm : SmallLims E tr kap s lb θ ψ)
    {g : I → Nd → ℝ} (hg0 : ∀ n, ∑ j, g j n = 0) {x : ℝ} (hx : x ≤ 1)
    (hg1 : ∀ j n, kap n = 0 → -g j n ≤ x * y j n)
    (hg2 : ∀ j n c, kap n = 0 → tr.par c = some n → s j c + g j c ≤ (1 - 2 * x) * (lb j n * fY E (ψ n)))
    (F : FamNums E tr a0 w0 η m M θ ψ (fun n => ∑ j, (p j n - s j n)) o r y lb)
    (hbest : ∀ j, BestN (houses E x0 tr kap pr) (E.σ j) r (lift tr s r fun j n => y j n + g j n) j (p j)) :
    ∀ n, (∃ k, tr.par k = some n) → ψ n ≤ ∑ j, (p j n - s j n) ∧ ∑ j, (p j n - s j n) ≤ M := by
  set S : Nd → ℝ := fun n => ∑ j, (p j n - s j n) with hS
  have hd : 0 < 1 - E.P.δ := by linarith
  have hyg : ∀ n, ∑ j, (y j n + g j n) = ∑ j, y j n := fun n => by rw [sum_add_distrib, hg0, add_zero]
  have hlo : ∀ n, 0 < floorAt E tr ψ n := fun n => by
    unfold floorAt
    rcases tr.par n with _ | k
    · exact q.reg.K0_pos
    · exact f.pos k
  have hlo' : ∀ n, 0 < floorAt E tr θ n ∧ floorAt E tr θ n ≤ floorAt E tr ψ n := fun n => by
    unfold floorAt
    rcases tr.par n with _ | k
    · exact ⟨q.reg.K0_pos, le_rfl⟩
    · exact ⟨hθ k, hθψ k⟩
  have hrK : ∀ n, 0 < readK E tr θ M S n := fun n => (hlo' n).1.trans_le (le_max_left _ _)
  have ho : ∀ n, 0 < o n := fun n => by
    have h1 : 0 < min (min (floorAt E tr ψ n) (readK E tr θ M S n)) m :=
      lt_min (lt_min (hlo n) (hrK n)) e.m_pos
    exact (mul_pos hη (q.Y_pos h1)).trans_le (F.out n _ h1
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
    · have hYk := q.Y_pos hk0
      -- a child reads a capital between `S n` and the floor `ψ n`
      have hrd : S n < ψ n → ∀ c, tr.par c = some n → floorAt E tr ψ c = ψ n ∧
          S n ≤ readK E tr θ M S c ∧ readK E tr θ M S c ≤ ψ n ∧ θ n ≤ readK E tr θ M S c :=
          fun hlt c hc => by
        have h3 : floorAt E tr ψ c = ψ n := by unfold floorAt; rw [hc]
        have h4 : capAt E tr S c = S n := by unfold capAt floorAt; rw [hc]
        have h5 : floorAt E tr θ c = θ n := by unfold floorAt; rw [hc]
        have h6 : S n ≤ M := hlt.le.trans (hkm.trans e.m_le)
        refine ⟨h3, ?_, ?_, ?_⟩ <;> unfold readK <;> rw [h4, h5, min_eq_left h6]
        · exact le_max_right _ _
        · exact max_le (hθψ n) hlt.le
        · exact le_max_left _ _
      have hRl : 0 < a0 * (η * E.Y (ψ n)) / ψ n + (1 - E.P.δ) := by
        have : 0 < a0 * (η * E.Y (ψ n)) / ψ n := by positivity
        linarith
      have hf0 : 0 < fY E (ψ n) := add_pos hYk (mul_pos hd hk0)
      refine loan_step (W := 2 * fY E (ψ n)) (e := a0 * o n) q.reg hx1 q.σ_pos q.σ_ne_one l hκ hp
        (hsum n hch) hch hbest hRl (fun hlt c hc => ?_) (fun hlt c hc => ?_) (fun hlt c hc => ?_)
        (fun hop => ?_) fun hcl => ?_
      · obtain ⟨h3, h4, h5, -⟩ := hrd hlt c hc
        have h6 := hrK c
        have h7 := F.out c _ h6 (h5.trans h3.ge) le_rfl (h5.trans hkm)
        have h8 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h7 ha.le) h6.le
        have h9 := mul_le_mul_of_nonneg_left (q.Y_anti h6 h5) (mul_pos ha hη).le
        have e1 : ∀ x : ℝ, a0 * (η * E.Y x) / x = a0 * η * (E.Y x / x) := fun x => by ring
        rw [e1] at h8 ⊢
        linarith [F.ret c]
      · rw [hyg]
        exact sum_nonneg fun j _ => (mul_nonneg (hlb.nonneg j c) (mul_pos hw (ho c)).le).trans (F.wage j c)
      · obtain ⟨h3, h4, h5, h10⟩ := hrd hlt c hc
        have h6 := F.goods c
        have hr0 := hd.le.trans (hR0 c)
        have h7 := mul_le_mul_of_nonneg_left h4 hr0
        have h8 := q.Y_mono (hrK c) h5
        have h9 := mul_le_mul_of_nonneg_left h5 hd.le
        have h11 := mul_le_mul_of_nonneg_left ((sm.cap n).trans h10) hr0
        have h12 := sm.goods n c hc
        have h13 : 0 ≤ ∑ j, y j c := sum_nonneg fun j _ =>
          (mul_nonneg (hlb.nonneg j c) (mul_pos hw (ho c)).le).trans (F.wage j c)
        rw [hyg]
        show r c * (S n + _) + _ + _ ≤ _
        unfold fY at h6 h12 ⊢
        linarith
      · have h3 := e.drift _ hk0 hkm
        have h4 := f.opn n hop
        have h5 := F.out n _ (mul_pos hζ hk0) h4 (hK ▸ h4.trans h1) ((mul_le_of_le_one_left hk0.le hζ1).trans hkm)
        have h6 := mul_le_mul_of_nonneg_left h5 (add_pos ha hw).le
        have h7 := mul_le_mul_of_nonneg_left (h4.trans h1) hd.le
        rw [sum_congr rfl fun j _ => want_half q j hRl] at h3
        have h8 : ψ n + ∑ j, 2 * fY E (ψ n) / (E.P.β j * (a0 * (η * E.Y (ψ n)) / ψ n + (1 - E.P.δ)))
          ^ (1 / E.σ j) ≤ (a0 + w0) * (η * E.Y (ζ * ψ n)) + (1 - E.P.δ) * (ζ * ψ n) := h3
        rw [hyg]
        show _ ≤ r n * capAt E tr S n + _
        linarith
      · have h3 := f.cls n hcl
        have h4 : (1 - E.P.δ) * floorAt E tr ψ n ≤ floorAt E tr ψ n := by
          nlinarith [q.δ_nonneg, hlo n]
        have h5 := F.out n _ hk0 (h3.trans h4) (hK ▸ (h3.trans h4).trans h1) hkm
        have hB : ∀ j, 0 < (E.P.β j * (a0 * (η * E.Y (ψ n)) / ψ n + (1 - E.P.δ))) ^ (1 / E.σ j) :=
          fun j => Real.rpow_pos_of_pos (mul_pos (q.reg.β_pos j) hRl) _
        refine ⟨(sm.room n hcl).trans (mul_le_mul_of_nonneg_left h1 hd.le), hK0, mul_pos ha (ho n),
          hrK', fun j => ?_, fun hlt j c hc => ?_⟩
        · have h6 : _ ≤ a0 * (η * E.Y (ψ n)) := e.hold_own j _ hk0 hkm
          have h7 := mul_le_mul_of_nonneg_left h5 ha.le
          rw [want_half q j hRl, div_le_iff₀ (hB j)] at h6
          have h8 := mul_le_mul_of_nonneg_right h7 (hB j).le
          linarith
        · obtain ⟨-, -, h6, -⟩ := hrd hlt c hc
          have h7 : fY E (readK E tr θ M S c) ≤ fY E (ψ n) :=
            add_le_add (q.Y_mono (hrK c) h6) (mul_le_mul_of_nonneg_left h6 hd.le)
          have h8 : _ ≤ w0 * (η * E.Y (ψ n)) := e.hold_wage j _ hk0 hkm
          rw [want_half q j hRl, div_le_iff₀ (hB j)] at h8
          have h9 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hw.le) (hB j).le
          have h10 := mul_le_mul_of_nonneg_left (h8.trans h9) (hlb.nonneg j n)
          have h11 := mul_le_mul_of_nonneg_left (F.wage j n) (hB j).le
          have h12 := mul_le_mul_of_nonneg_right (hlb.shut j n c hcl hc)
            (show 0 ≤ fY E (readK E tr θ M S c) from
              (add_pos (q.Y_pos (hrK c)) (mul_pos hd (hrK c))).le)
          have h13 := mul_le_mul_of_nonneg_left h7 (hlb.nonneg j n)
          have h14 := mul_le_mul_of_nonneg_left (hg1 j n hcl) (hB j).le
          have h15 := mul_le_mul_of_nonneg_left (h10.trans (le_of_eq_of_le (by ring) h11)) (sub_nonneg.mpr hx)
          have h16 := hg2 j n c hcl hc
          linarith [F.pay j c]
    · have h3 : S n ≤ r n * capAt E tr S n + ∑ j, y j n := by
        rw [← hyg]
        have h4 := xIn_sum (E := E) (p := p) (s := s) (kap := kap) (pr := pr) (tr := tr) hx1 n
        rw [show capAt E tr S n = _ from h4.symm, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        have := (hbest j).2.1 n
        rw [eat_eq] at this
        linarith
      have h4 := q.Y_mono hK0 h2
      have h5 := mul_le_mul_of_nonneg_left h2 hd.le
      have h6 : fY E M ≤ M := e.top
      unfold fY at hgoods h6
      linarith
  have band : ∀ n, floorAt E tr ψ n ≤ capAt E tr S n ∧ capAt E tr S n ≤ M := by
    refine Tree.induction tr _ (fun n hn => ?_) fun n i hn ih => ?_
    · unfold capAt floorAt; rw [hn]; exact ⟨le_rfl, e.le_M⟩
    · have h1 := step i ⟨n, hn⟩ ih.1 ih.2
      unfold capAt floorAt; rw [hn]; exact h1
  exact fun n hn => step n hn (band n).1 (band n).2

/-- **The range of capital when households may owe (PROVED).** As
`CompleteLoopNodeRange.node_range`, with limits on loans. The edges are those for the
economy `half E`, and don't mention the limits. -/
theorem loan_range {lbar a0 w0 η ζ m M : ℝ} (q : Prim E lbar) (ha : 0 < a0) (hw : 0 < w0)
    (hη : 0 < η) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hδ1 : E.P.δ < 1) (e : FamEdges (half E) a0 w0 η ζ m M) {ψ : Nd → ℝ}
    (f : FamFloor E tr kap ζ m ψ)
    {θ : Nd → ℝ} (hθ : ∀ n, 0 < θ n) (hθψ : ∀ n, θ n ≤ ψ n)
    (hx1 : ∑ j, x0 j = 1)
    (hκ : ∀ n, kap n = 0 ∨ kap n = 1) (hp : ∀ n, 0 < pr n)
    (hsum : ∀ n, (∃ k, tr.par k = some n) →
      ∑ k ∈ univ.filter (fun k => tr.par k = some n), pr k = pr n)
    {o : Nd → ℝ} {lb : I → Nd → ℝ} (hlb : LabOK lb tr kap)
    (l : Lims tr kap E.P.δ s) (sm : SmallLims E tr kap s lb θ ψ)
    (F : FamNums E tr a0 w0 η m M θ ψ (fun n => ∑ j, (p j n - s j n)) o r y lb)
    (hbest : ∀ j, BestN (houses E x0 tr kap pr) (E.σ j) r (lift tr s r y) j (p j)) :
    ∀ n, (∃ k, tr.par k = some n) → ψ n ≤ ∑ j, (p j n - s j n) ∧ ∑ j, (p j n - s j n) ≤ M :=
  loan_range_pay q ha hw hη hζ hζ1 hδ1 e f hθ hθψ hx1 hκ hp hsum hlb l sm (g := fun _ _ => 0) (x := 0)
    (fun _ => sum_const_zero) zero_le_one (fun _ _ _ => by simp)
    (fun j n c h1 h2 => by simpa using sm.work j n c h1 h2) F (by simpa using hbest)

end CompleteLoopBorrowFloor

#print axioms CompleteLoopBorrowFloor.bef_child
#print axioms CompleteLoopBorrowFloor.Lims.bef_nonneg
#print axioms CompleteLoopBorrowFloor.xIn_sum
#print axioms CompleteLoopBorrowFloor.eat_eq
#print axioms CompleteLoopBorrowFloor.xIn_child
#print axioms CompleteLoopBorrowFloor.loan_step
#print axioms CompleteLoopBorrowFloor.half_prim
#print axioms CompleteLoopBorrowFloor.want_half
#print axioms CompleteLoopBorrowFloor.loan_range_pay
#print axioms CompleteLoopBorrowFloor.loan_range
