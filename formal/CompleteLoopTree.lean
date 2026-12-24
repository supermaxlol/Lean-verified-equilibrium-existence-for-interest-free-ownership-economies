/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import UtilTree
import CrraGeneralSigma
import FixedPointToolkit

/-!
# Saving with no borrowing on a finite event tree

**Status: PROVED.**

Households choose how much to save at every node of a finite event tree,
with no borrowing inside each household's own choice. Who saves and who
sits at zero claims is decided by the model.

## Objects

- `Tree`: nodes, each with at most one parent, and a rank (the date) that
  rises by one from parent to child. The same definitions serve finite
  trees (sums need `Fintype`) and the infinite tree of all histories.
- `Hist S T`: histories of shocks from a set `S`, of length at most `T`,
  with the parent obtained by dropping the last shock (`histTree`).
- `TreeEcon`: the economy on a tree. Capital at a node is the saving
  chosen at its parent (`Kof`). The gross return on claims `R n K` and
  household income `y j n K` are functions of the node and the capital
  there, so a levy split or an investment rule can be plugged in.
- A household's plan is its claims `a n ≥ 0` carried out of each node. Its
  wealth is `VA n = R n (K n) * (claims brought in) + y n (K n)` and it
  consumes `VA n - a n`. Claims carried out are at most `capA n`, the
  smaller of wealth and `κ n * VA n + (1 - κ n) * (1 - dep) * (claims
  brought in)`. Where financing is open `κ n = 1` and the only limit is
  no borrowing. Where a failed repair has closed financing `κ n = 0`: a
  household can carry out at most its undepreciated claims, so no new
  claims are registered. This limit is on each household, so it also stops
  one household selling claims to another at a closed node; the
  institution's rule blocks only new claims, a limit on the total.
- `ProbWeights`: weights `β_j ^ rank n * p n` with one probability `p`
  that adds up over the children of each node (on histories, the law of
  shocks).

The existence argument works with saved fractions `s n ∈ [0, 1]` of the
limit `capA n`, a fixed compact set. Where the limit is zero the fraction
is not pinned down, but the claims are, which is all the fixed point uses.

## Results

- `exists_best`, `best_floor`, `best_unique` (**PROVED**): a household's
  best plan exists, never consumes below the floor `δ`, and its claims are
  unique.
- `argmax_value_continuousAt` (**PROVED**): Berge's theorem when only a
  continuous function of the maximiser (here, the claims) is unique.
  `best_acl_cont`: the best plan's claims move continuously with capital.
- `tree_equilibrium` (**PROVED**): a capital profile in `[0, M]` and, for
  every household, a plan whose claims are the unique best among all
  feasible plans, with capital at every node equal to the claims carried
  into it and goods balanced at every node.
- `tree_witness` (**PROVED**, non-vacuity): on the two-shock tree a worker
  with patience `1/4`, income `1/2` now and `1` after either shock and no
  starting claims, beside an owner with patience `1/2`. The weights are
  patience times the shock probability (`ProbWeights`). In every
  equilibrium the worker holds zero claims at every node: the limit binds.

## NEGATIVE

- `worker_would_borrow_NEGATIVE`: drop no borrowing, and the same worker
  does strictly better by borrowing a quarter at the root than with any
  feasible plan.

## Assumptions (`THyp`) and gaps

- Utility is continuous, increasing and strictly concave on `[δ, ∞)`, and
  either `δ = 0` or utility is bounded above and low enough at `δ`. CRRA
  with curvature above one is covered in flattened form `crraUtility σ
  (max c δ)` (`uW_eq_crra`); below one with `δ = 0`. Log is not covered.
- Income is at least `ybar > 0` at every node and capital level in
  `[0, M]`, for every household, and the return is bounded there. This
  excludes ordinary production: with output `A K^α` the return grows
  without limit and wages go to zero as capital falls to zero. It also
  excludes a pure owner with no labour income. The return and income are
  continuous in capital.
- The capital range is assumed (`top`), not derived on the tree. The lower
  edge argument of `CompleteLoopCapitalRange` (`cut_never_binds`) should
  carry over: a household at the no-borrowing limit has
  `u'(c) ≥ β E[R u'(c')]`, the direction that argument uses. A production
  instance with its range is left to that file's line of work.
- The tree is finite, so there is a last date; the single chain is
  infinite.
- At a closed node with full depreciation (`dep = 1`) no claims are carried
  out, so with production capital, wages and consumption at its children
  would be zero. The theorem assumes positive income everywhere, so for a
  production economy with closing nodes the depreciation must be below
  one.
- The witness has a constant return and incomes that do not depend on
  capital. A production instance on the tree is not built.
-/

namespace CompleteLoopTree

open Finset Filter Topology

/-- **An event tree**, finite or not: each node has at most one parent and
a rank (the date) that rises by one from parent to child. -/
structure Tree (Nd : Type*) where
  par : Nd → Option Nd
  rank : Nd → ℕ
  rank_par : ∀ n m, par n = some m → rank n = rank m + 1
  rank_root : ∀ n, par n = none → rank n = 0

/-- Histories of shocks of length at most `T`. -/
abbrev Hist (S : Type*) (T : ℕ) := Σ t : Fin (T + 1), Fin t.val → S

/-- Drop the last shock. -/
def histPar {S : Type*} {T : ℕ} (n : Hist S T) : Option (Hist S T) :=
  if h : n.1.val = 0 then none
  else some ⟨⟨n.1.val - 1, by omega⟩, fun i => n.2 (Fin.castLE (Nat.sub_le _ _) i)⟩

/-- **The tree of shock histories.** -/
def histTree (S : Type*) (T : ℕ) : Tree (Hist S T) where
  par := histPar
  rank := fun n => n.1.val
  rank_par := fun n m h => by
    unfold histPar at h
    split_ifs at h with h0
    cases h
    simp only
    omega
  rank_root := fun n h => by
    unfold histPar at h
    split_ifs at h with h0
    exact h0

/-- **The economy on a tree.** -/
structure TreeEcon (Nd I : Type*) where
  tr : Tree Nd
  K0 : ℝ
  /-- Gross return on claims at a node, given the capital there. -/
  R : Nd → ℝ → ℝ
  /-- Household income at a node, given the capital there. -/
  y : I → Nd → ℝ → ℝ
  /-- Claims each household brings into the root. -/
  F0 : I → ℝ
  /-- Discount and probability weights. -/
  π : I → Nd → ℝ
  /-- Period utility. -/
  u : I → ℝ → ℝ
  /-- `1` where financing is open, `0` where it is closed. -/
  κ : Nd → ℝ
  /-- Depreciation of claims at a closed node. -/
  dep : ℝ

variable {Nd I : Type*}

section Defs

variable (E : TreeEcon Nd I)

/-- Capital at a node: the saving `S` chosen at its parent, `K0` at the root. -/
def Kof (S : Nd → ℝ) (n : Nd) : ℝ :=
  match E.tr.par n with
  | none => E.K0
  | some m => S m

/-- Claims brought into a node under a plan in claims `a`. -/
def ain (j : I) (a : Nd → ℝ) (n : Nd) : ℝ :=
  match E.tr.par n with
  | none => E.F0 j
  | some m => a m

/-- Wealth at a node from incoming claims `x`. -/
noncomputable def Vof (S : Nd → ℝ) (j : I) (n : Nd) (x : ℝ) : ℝ :=
  E.R n (Kof E S n) * x + E.y j n (Kof E S n)

/-- The most a household can carry out of a node, from incoming claims `x`. -/
noncomputable def capOf (S : Nd → ℝ) (j : I) (n : Nd) (x : ℝ) : ℝ :=
  min (E.κ n * Vof E S j n x + (1 - E.κ n) * (1 - E.dep) * x) (Vof E S j n x)

/-- Wealth under a plan in claims. -/
noncomputable def VA (S : Nd → ℝ) (j : I) (a : Nd → ℝ) (n : Nd) : ℝ := Vof E S j n (ain E j a n)

/-- The limit on claims carried out under a plan in claims. -/
noncomputable def capA (S : Nd → ℝ) (j : I) (a : Nd → ℝ) (n : Nd) : ℝ :=
  capOf E S j n (ain E j a n)

/-- Consumption under a plan in claims. -/
noncomputable def cnsA (S : Nd → ℝ) (j : I) (a : Nd → ℝ) (n : Nd) : ℝ := VA E S j a n - a n

/-- **A feasible plan in claims**: no borrowing, and at most the limit. -/
def Feasible (S : Nd → ℝ) (j : I) (a : Nd → ℝ) : Prop :=
  ∀ n, 0 ≤ a n ∧ a n ≤ capA E S j a n

/-- Discounted expected utility of a plan in claims. -/
noncomputable def valA [Fintype Nd] (S : Nd → ℝ) (j : I) (a : Nd → ℝ) : ℝ :=
  ∑ n, E.π j n * E.u j (cnsA E S j a n)

/-- Claims under saved fractions `s`, with `k` steps of history computed. -/
noncomputable def aF (S : Nd → ℝ) (j : I) (s : Nd → ℝ) : ℕ → Nd → ℝ
  | 0, _ => 0
  | k + 1, n => s n * capOf E S j n
      (match E.tr.par n with
        | none => E.F0 j
        | some m => aF S j s k m)

/-- Claims carried out under saved fractions `s` of the limit. -/
noncomputable def acl (S : Nd → ℝ) (j : I) (s : Nd → ℝ) (n : Nd) : ℝ :=
  aF E S j s (E.tr.rank n + 1) n

/-- Consumption under saved fractions. -/
noncomputable def cns (S : Nd → ℝ) (j : I) (s : Nd → ℝ) (n : Nd) : ℝ :=
  cnsA E S j (acl E S j s) n

/-- Value under saved fractions. -/
noncomputable def val [Fintype Nd] (S : Nd → ℝ) (j : I) (s : Nd → ℝ) : ℝ :=
  valA E S j (acl E S j s)

/-- Saved fractions in `[0, 1]` at every node. -/
def Frac : Set (Nd → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 1

/-- Capital is in `[0, M]` at every node. -/
def CBox (M : ℝ) : Set (Nd → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 M

end Defs

/-! ## Induction down the tree -/

/-- Induction from the root: a property of the root that passes from a
parent to its children holds at every node. -/
theorem Tree.induction (tr : Tree Nd) (P : Nd → Prop) (hroot : ∀ n, tr.par n = none → P n)
    (hstep : ∀ n m, tr.par n = some m → P m → P n) (n : Nd) : P n := by
  suffices h : ∀ r, ∀ n, tr.rank n = r → P n from h _ n rfl
  intro r
  induction r with
  | zero =>
    intro n hn
    rcases hp : tr.par n with _ | m
    · exact hroot n hp
    · have := tr.rank_par n m hp; omega
  | succ r ih =>
    intro n hn
    rcases hp : tr.par n with _ | m
    · exact hroot n hp
    · have := tr.rank_par n m hp
      exact hstep n m hp (ih m (by omega))

section Wealth

variable (E : TreeEcon Nd I) (S : Nd → ℝ) (j : I) (s : Nd → ℝ)

theorem aF_stable (n : Nd) : ∀ k k', E.tr.rank n < k → E.tr.rank n < k' →
    aF E S j s k n = aF E S j s k' n := by
  refine Tree.induction E.tr (fun n => ∀ k k', E.tr.rank n < k → E.tr.rank n < k' →
    aF E S j s k n = aF E S j s k' n) (fun n hn k k' hk hk' => ?_)
    (fun n m hnm ih k k' hk hk' => ?_) n
  · obtain ⟨k, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k0, k' = k0 + 1 := ⟨k' - 1, by omega⟩
    simp only [aF, hn]
  · have hr := E.tr.rank_par n m hnm
    obtain ⟨k, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k0, k' = k0 + 1 := ⟨k' - 1, by omega⟩
    simp only [aF, hnm]
    rw [ih k k' (by omega) (by omega)]

/-- **Claims under fractions** are the saved fraction of the limit. -/
theorem acl_eq (n : Nd) : acl E S j s n = s n * capA E S j (acl E S j s) n := by
  unfold acl capA ain
  rcases hp : E.tr.par n with _ | m
  · simp only [aF, hp]
  · have hr := E.tr.rank_par n m hp
    simp only
    rw [aF_stable E S j s m (E.tr.rank m + 1) (E.tr.rank n) (by omega) (by omega)]
    simp only [aF, hp]

end Wealth

/-! ## Continuity -/

section Cont

variable (E : TreeEcon Nd I)

theorem Kof_cont (n : Nd) : Continuous fun S : Nd → ℝ => Kof E S n := by
  unfold Kof
  rcases E.tr.par n with _ | m
  · exact continuous_const
  · exact continuous_apply m

theorem Vof_cont (hR : ∀ n, Continuous (E.R n)) (hy : ∀ j n, Continuous (E.y j n)) (j : I)
    (n : Nd) {X : Type*} [TopologicalSpace X] {g : X → (Nd → ℝ)} {x : X → ℝ} (hg : Continuous g)
    (hx : Continuous x) : Continuous fun q => Vof E (g q) j n (x q) := by
  have hK : Continuous fun q => Kof E (g q) n := (Kof_cont E n).comp hg
  exact ((hR n).comp hK).mul hx |>.add ((hy j n).comp hK)

theorem capOf_cont (hR : ∀ n, Continuous (E.R n)) (hy : ∀ j n, Continuous (E.y j n)) (j : I)
    (n : Nd) {X : Type*} [TopologicalSpace X] {g : X → (Nd → ℝ)} {x : X → ℝ} (hg : Continuous g)
    (hx : Continuous x) : Continuous fun q => capOf E (g q) j n (x q) := by
  have hV := Vof_cont E hR hy j n hg hx
  exact ((continuous_const.mul hV).add (continuous_const.mul hx)).min hV

theorem aF_cont (hR : ∀ n, Continuous (E.R n)) (hy : ∀ j n, Continuous (E.y j n)) (j : I) :
    ∀ k n, Continuous fun p : (Nd → ℝ) × (Nd → ℝ) => aF E p.1 j p.2 k n
  | 0, n => continuous_const
  | k + 1, n => by
      simp only [aF]
      refine ((continuous_apply n).comp continuous_snd).mul
        (capOf_cont E hR hy j n continuous_fst ?_)
      rcases E.tr.par n with _ | m
      · exact continuous_const
      · exact aF_cont hR hy j k m

theorem acl_cont (hR : ∀ n, Continuous (E.R n)) (hy : ∀ j n, Continuous (E.y j n)) (j : I)
    (n : Nd) : Continuous fun p : (Nd → ℝ) × (Nd → ℝ) => acl E p.1 j p.2 n :=
  aF_cont E hR hy j _ n

theorem ain_acl_cont (hR : ∀ n, Continuous (E.R n)) (hy : ∀ j n, Continuous (E.y j n)) (j : I)
    (n : Nd) : Continuous fun p : (Nd → ℝ) × (Nd → ℝ) => ain E j (acl E p.1 j p.2) n := by
  unfold ain
  rcases E.tr.par n with _ | m
  · exact continuous_const
  · exact acl_cont E hR hy j m

theorem cns_cont (hR : ∀ n, Continuous (E.R n)) (hy : ∀ j n, Continuous (E.y j n)) (j : I)
    (n : Nd) : Continuous fun p : (Nd → ℝ) × (Nd → ℝ) => cns E p.1 j p.2 n :=
  (Vof_cont E hR hy j n continuous_fst (ain_acl_cont E hR hy j n)).sub (acl_cont E hR hy j n)

theorem val_cont [Fintype Nd] (hR : ∀ n, Continuous (E.R n)) (hy : ∀ j n, Continuous (E.y j n))
    (hu : ∀ j, Continuous (E.u j)) (j : I) :
    Continuous fun p : (Nd → ℝ) × (Nd → ℝ) => val E p.1 j p.2 :=
  continuous_finsetSum _ fun n _ => continuous_const.mul ((hu j).comp (cns_cont E hR hy j n))

end Cont

/-! ## Weights from patience and one probability -/

/-- **Weights from patience and a common probability.** `π j n` is
`β_j ^ rank n` times the probability `p n` of reaching node `n`, with
`p` the same for every household, one at the root, and adding up over
the children of each node. On histories `p` is meant to be the law of
shocks. -/
structure ProbWeights [Fintype Nd] [DecidableEq Nd] (E : TreeEcon Nd I) (β : I → ℝ)
    (p : Nd → ℝ) : Prop where
  β_pos : ∀ j, 0 < β j
  p_pos : ∀ n, 0 < p n
  p_root : ∀ n, E.tr.par n = none → p n = 1
  p_children : ∀ m, (∃ n, E.tr.par n = some m) →
    ∑ n ∈ Finset.univ.filter (fun n => E.tr.par n = some m), p n = p m
  π_eq : ∀ j n, E.π j n = β j ^ E.tr.rank n * p n

theorem ProbWeights.π_pos [Fintype Nd] [DecidableEq Nd] {E : TreeEcon Nd I} {β : I → ℝ}
    {p : Nd → ℝ} (H : ProbWeights E β p) (j : I) (n : Nd) : 0 < E.π j n := by
  rw [H.π_eq]; exact mul_pos (pow_pos (H.β_pos j) _) (H.p_pos n)

/-- The bound on total wealth `k` dates down the tree. -/
def Btop (Rb Yb K0 : ℝ) : ℕ → ℝ
  | 0 => Rb * K0 + Yb
  | k + 1 => Rb * Btop Rb Yb K0 k + Yb

/-- **The conditions on the tree economy.** Utility need only be strictly
concave on `[δ, ∞)`; below `δ` it may be flattened, as in
`crraUtility σ (max c δ)`. Either `δ = 0`, or utility is bounded above by
`Λ` and so low at `δ` that a plan consuming less than `δ` anywhere does
worse than saving nothing (`floor`). This covers CRRA with curvature above
one (with `δ > 0`) and below one (with `δ = 0`). Log utility is not
covered, since it is not bounded above. Income is at least `ybar > 0` at
every node and capital level in the range. -/
structure THyp [Fintype Nd] [Fintype I] (E : TreeEcon Nd I) (M δ Λ ybar Rb Yb : ℝ) : Prop where
  π_pos : ∀ j n, 0 < E.π j n
  R_cont : ∀ n, Continuous (E.R n)
  y_cont : ∀ j n, Continuous (E.y j n)
  u_cont : ∀ j, Continuous (E.u j)
  u_mono : ∀ j, Monotone (E.u j)
  u_sconc : ∀ j, StrictConcaveOn ℝ (Set.Ici δ) (E.u j)
  δ_nonneg : 0 ≤ δ
  δ_le : δ ≤ ybar
  ybar_pos : 0 < ybar
  floor : δ = 0 ∨ ((∀ j c, E.u j c ≤ Λ) ∧
    ∀ j n, E.π j n * E.u j δ + ((∑ m, E.π j m) - E.π j n) * Λ < (∑ m, E.π j m) * E.u j ybar)
  K0_nonneg : 0 ≤ E.K0
  K0_le : E.K0 ≤ M
  R_nonneg : ∀ n K, 0 ≤ K → K ≤ M → 0 ≤ E.R n K
  R_le : ∀ n K, 0 ≤ K → K ≤ M → E.R n K ≤ Rb
  y_ge : ∀ j n K, 0 ≤ K → K ≤ M → ybar ≤ E.y j n K
  y_le : ∀ n K, 0 ≤ K → K ≤ M → ∑ j, E.y j n K ≤ Yb
  F0_nonneg : ∀ j, 0 ≤ E.F0 j
  F0_sum : ∑ j, E.F0 j = E.K0
  κ_nonneg : ∀ n, 0 ≤ E.κ n
  κ_le : ∀ n, E.κ n ≤ 1
  dep_nonneg : 0 ≤ E.dep
  dep_le : E.dep ≤ 1
  top : ∀ n, Btop Rb Yb E.K0 (E.tr.rank n) ≤ M

section Props

variable [Fintype Nd] [Fintype I] {E : TreeEcon Nd I} {M δ Λ ybar Rb Yb : ℝ}
  (H : THyp E M δ Λ ybar Rb Yb)
include H

theorem M_nonneg : 0 ≤ M := le_trans H.K0_nonneg H.K0_le

theorem Kof_mem {S : Nd → ℝ} (hS : S ∈ CBox M) (n : Nd) : 0 ≤ Kof E S n ∧ Kof E S n ≤ M := by
  unfold Kof
  rcases E.tr.par n with _ | m
  · exact ⟨H.K0_nonneg, H.K0_le⟩
  · exact hS m (Set.mem_univ m)

theorem Vof_ge {S : Nd → ℝ} (hS : S ∈ CBox M) (j : I) (n : Nd) {x : ℝ} (hx : 0 ≤ x) :
    ybar ≤ Vof E S j n x := by
  have hK := Kof_mem H hS n
  unfold Vof
  have := mul_nonneg (H.R_nonneg n _ hK.1 hK.2) hx
  linarith [H.y_ge j n _ hK.1 hK.2]

theorem capOf_nonneg {S : Nd → ℝ} (hS : S ∈ CBox M) (j : I) (n : Nd) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ capOf E S j n x := by
  have hV := le_trans H.ybar_pos.le (Vof_ge H hS j n hx)
  unfold capOf
  refine le_min ?_ hV
  have h1 := mul_nonneg (H.κ_nonneg n) hV
  have h2 := mul_nonneg (mul_nonneg (by linarith [H.κ_le n] : 0 ≤ 1 - E.κ n)
    (by linarith [H.dep_le] : 0 ≤ 1 - E.dep)) hx
  linarith

theorem acl_nonneg {S : Nd → ℝ} (hS : S ∈ CBox M) (j : I) {s : Nd → ℝ} (hs : s ∈ Frac)
    (n : Nd) : 0 ≤ acl E S j s n := by
  refine Tree.induction E.tr (fun n => 0 ≤ acl E S j s n) (fun n hn => ?_)
    (fun n m hnm ih => ?_) n
  · rw [acl_eq]
    refine mul_nonneg (hs n (Set.mem_univ n)).1 (capOf_nonneg H hS j n ?_)
    unfold ain; rw [hn]; exact H.F0_nonneg j
  · rw [acl_eq]
    refine mul_nonneg (hs n (Set.mem_univ n)).1 (capOf_nonneg H hS j n ?_)
    unfold ain; simp only [hnm]; exact ih

theorem ain_nonneg (j : I) {a : Nd → ℝ} (ha : ∀ n, 0 ≤ a n) (n : Nd) :
    0 ≤ ain E j a n := by
  unfold ain
  rcases E.tr.par n with _ | m
  · exact H.F0_nonneg j
  · exact ha m

/-- Fractions give a feasible plan in claims. -/
theorem feasible_acl {S : Nd → ℝ} (hS : S ∈ CBox M) (j : I) {s : Nd → ℝ} (hs : s ∈ Frac) :
    Feasible E S j (acl E S j s) := fun n => by
  refine ⟨acl_nonneg H hS j hs n, ?_⟩
  have hc := capOf_nonneg H hS j n (ain_nonneg H j (acl_nonneg H hS j hs) n)
  rw [acl_eq]
  unfold capA at hc ⊢
  calc s n * capOf E S j n (ain E j (acl E S j s) n) ≤ 1 * capOf E S j n (ain E j (acl E S j s) n) :=
        mul_le_mul_of_nonneg_right (hs n (Set.mem_univ n)).2 hc
    _ = _ := one_mul _

/-- The fractions a feasible plan in claims carries. -/
noncomputable def sOf (E : TreeEcon Nd I) (S : Nd → ℝ) (j : I) (a : Nd → ℝ) (n : Nd) : ℝ :=
  if capA E S j a n = 0 then 0 else a n / capA E S j a n

omit H [Fintype Nd] [Fintype I] in
theorem sOf_mem {S : Nd → ℝ} (j : I) {a : Nd → ℝ} (ha : Feasible E S j a) :
    sOf E S j a ∈ Frac := fun n _ => by
  unfold sOf
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hc : 0 < capA E S j a n := lt_of_le_of_ne (le_trans (ha n).1 (ha n).2) (Ne.symm h0)
    exact ⟨div_nonneg (ha n).1 hc.le, by rw [div_le_one hc]; exact (ha n).2⟩

omit H [Fintype Nd] [Fintype I] in
/-- The fractions of a feasible plan give the plan back. -/
theorem acl_sOf {S : Nd → ℝ} (j : I) {a : Nd → ℝ} (ha : Feasible E S j a) :
    acl E S j (sOf E S j a) = a := by
  funext n
  refine Tree.induction E.tr (fun n => acl E S j (sOf E S j a) n = a n) (fun n hn => ?_)
    (fun n m hnm ih => ?_) n
  · rw [acl_eq]
    have e : capA E S j (acl E S j (sOf E S j a)) n = capA E S j a n := by
      unfold capA ain; rw [hn]
    rw [e]
    unfold sOf
    split_ifs with h0
    · have := (ha n).2; rw [h0] at this; linarith [(ha n).1]
    · exact div_mul_cancel₀ _ h0
  · rw [acl_eq]
    have e : capA E S j (acl E S j (sOf E S j a)) n = capA E S j a n := by
      unfold capA ain; simp only [hnm]; rw [ih]
    rw [e]
    unfold sOf
    split_ifs with h0
    · have := (ha n).2; rw [h0] at this; linarith [(ha n).1]
    · exact div_mul_cancel₀ _ h0

omit H [Fintype I] in
theorem valA_sOf {S : Nd → ℝ} (j : I) {a : Nd → ℝ} (ha : Feasible E S j a) :
    valA E S j a = val E S j (sOf E S j a) := by
  unfold val; rw [acl_sOf j ha]

omit H [Fintype Nd] [Fintype I] in
theorem cnsA_nonneg {S : Nd → ℝ} (j : I) {a : Nd → ℝ} (ha : Feasible E S j a) (n : Nd) :
    0 ≤ cnsA E S j a n := by
  have h := (ha n).2
  unfold capA capOf at h
  unfold cnsA VA
  linarith [min_le_right (E.κ n * Vof E S j n (ain E j a n) + (1 - E.κ n) * (1 - E.dep) * ain E j a n)
    (Vof E S j n (ain E j a n))]

/-! ## The household's best plan -/

omit H [Fintype Nd] [Fintype I] in
theorem Frac_compact : IsCompact (Frac : Set (Nd → ℝ)) := isCompact_univ_pi fun _ => isCompact_Icc

omit H [Fintype Nd] [Fintype I] in
theorem zero_mem_Frac : (0 : Nd → ℝ) ∈ Frac := fun _ _ => ⟨le_rfl, zero_le_one⟩

/-- A best plan exists at every capital profile. -/
theorem exists_best (S : Nd → ℝ) (j : I) :
    ∃ s ∈ Frac, ∀ s' ∈ Frac, val E S j s' ≤ val E S j s := by
  have hc : Continuous fun s : Nd → ℝ => val E S j s :=
    (val_cont E H.R_cont H.y_cont H.u_cont j).comp (Continuous.prodMk continuous_const continuous_id)
  obtain ⟨s, hs, hmax⟩ := (Frac_compact (Nd := Nd)).exists_isMaxOn ⟨0, zero_mem_Frac⟩ hc.continuousOn
  exact ⟨s, hs, fun s' hs' => hmax hs'⟩

/-- **A best plan never consumes below `δ`.** -/
theorem best_floor {S : Nd → ℝ} (hS : S ∈ CBox M) (j : I) {s : Nd → ℝ} (hs : s ∈ Frac)
    (hmax : ∀ s' ∈ Frac, val E S j s' ≤ val E S j s) (n : Nd) : δ ≤ cns E S j s n := by
  classical
  rcases H.floor with h0 | ⟨hΛ, hfl⟩
  · rw [h0]; exact cnsA_nonneg j (feasible_acl H hS j hs) n
  by_contra hlt
  push Not at hlt
  have h0 := hmax 0 zero_mem_Frac
  have hacl0 : acl E S j 0 = 0 := funext fun m => by rw [acl_eq]; simp
  have hv0 : (∑ m, E.π j m) * E.u j ybar ≤ val E S j 0 := by
    unfold val valA
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (H.u_mono j ?_) (H.π_pos j m).le
    rw [hacl0]
    unfold cnsA VA
    simp only [Pi.zero_apply, sub_zero]
    exact Vof_ge H hS j m (ain_nonneg H j (fun _ => le_rfl) m)
  have hvs : val E S j s ≤ E.π j n * E.u j δ + ((∑ m, E.π j m) - E.π j n) * Λ := by
    unfold val valA
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), ← Finset.add_sum_erase _ _ (Finset.mem_univ n),
      add_sub_cancel_left]
    refine add_le_add (mul_le_mul_of_nonneg_left (H.u_mono j hlt.le) (H.π_pos j n).le) ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hΛ j _) (H.π_pos j m).le
  linarith [hfl j n]

omit [Fintype Nd] [Fintype I] H in
theorem ain_avg (j : I) (a1 a2 : Nd → ℝ) (n : Nd) :
    ain E j (fun m => (a1 m + a2 m) / 2) n = (ain E j a1 n + ain E j a2 n) / 2 := by
  unfold ain; rcases E.tr.par n with _ | m <;> simp

omit [Fintype Nd] [Fintype I] H in
theorem Vof_avg (S : Nd → ℝ) (j : I) (n : Nd) (x1 x2 : ℝ) :
    Vof E S j n ((x1 + x2) / 2) = (Vof E S j n x1 + Vof E S j n x2) / 2 := by
  unfold Vof; ring

omit [Fintype Nd] [Fintype I] H in
theorem cnsA_avg (S : Nd → ℝ) (j : I) (a1 a2 : Nd → ℝ) (n : Nd) :
    cnsA E S j (fun m => (a1 m + a2 m) / 2) n = (cnsA E S j a1 n + cnsA E S j a2 n) / 2 := by
  unfold cnsA VA; rw [ain_avg, Vof_avg]; ring

omit [Fintype Nd] [Fintype I] H in
theorem feasible_avg {S : Nd → ℝ} (j : I) {a1 a2 : Nd → ℝ} (h1 : Feasible E S j a1)
    (h2 : Feasible E S j a2) : Feasible E S j (fun m => (a1 m + a2 m) / 2) := fun n => by
  refine ⟨by linarith [(h1 n).1, (h2 n).1], ?_⟩
  have g1 := (h1 n).2
  have g2 := (h2 n).2
  unfold capA capOf at g1 g2 ⊢
  rw [ain_avg, Vof_avg]
  refine le_min ?_ ?_
  · have := le_trans g1 (min_le_left _ _)
    have := le_trans g2 (min_le_left _ _)
    linarith
  · have := le_trans g1 (min_le_right _ _)
    have := le_trans g2 (min_le_right _ _)
    linarith

/-- **The best plan's claims are unique.** -/
theorem best_unique {S : Nd → ℝ} (hS : S ∈ CBox M) (j : I) {s1 s2 : Nd → ℝ}
    (hs1 : s1 ∈ Frac) (hs2 : s2 ∈ Frac)
    (hm1 : ∀ s' ∈ Frac, val E S j s' ≤ val E S j s1)
    (hm2 : ∀ s' ∈ Frac, val E S j s' ≤ val E S j s2) : acl E S j s1 = acl E S j s2 := by
  set a1 := acl E S j s1
  set a2 := acl E S j s2
  have hf1 := feasible_acl H hS j hs1
  have hf2 := feasible_acl H hS j hs2
  set a : Nd → ℝ := fun m => (a1 m + a2 m) / 2 with ha
  have hf := feasible_avg j hf1 hf2
  have hv12 : val E S j s1 = val E S j s2 := le_antisymm (hm2 s1 hs1) (hm1 s2 hs2)
  have hc1 : ∀ n, δ ≤ cnsA E S j a1 n := fun n => best_floor H hS j hs1 hm1 n
  have hc2 : ∀ n, δ ≤ cnsA E S j a2 n := fun n => best_floor H hS j hs2 hm2 n
  have hle : valA E S j a ≤ val E S j s1 := by
    rw [valA_sOf j hf]; exact hm1 _ (sOf_mem j hf)
  have hceq : ∀ n, cnsA E S j a1 n = cnsA E S j a2 n := by
    by_contra hne
    push Not at hne
    obtain ⟨n0, hn0⟩ := hne
    have hpt : ∀ n, E.π j n * ((E.u j (cnsA E S j a1 n) + E.u j (cnsA E S j a2 n)) / 2)
        ≤ E.π j n * E.u j (cnsA E S j a n) := fun n => by
      refine mul_le_mul_of_nonneg_left ?_ (H.π_pos j n).le
      rw [ha, cnsA_avg]
      have := (H.u_sconc j).concaveOn.2 (Set.mem_Ici.mpr (hc1 n)) (Set.mem_Ici.mpr (hc2 n))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      convert this using 2 <;> ring
    have hstrict : E.π j n0 * ((E.u j (cnsA E S j a1 n0) + E.u j (cnsA E S j a2 n0)) / 2)
        < E.π j n0 * E.u j (cnsA E S j a n0) := by
      refine mul_lt_mul_of_pos_left ?_ (H.π_pos j n0)
      rw [ha, cnsA_avg]
      have := (H.u_sconc j).2 (Set.mem_Ici.mpr (hc1 n0)) (Set.mem_Ici.mpr (hc2 n0)) hn0
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      convert this using 2 <;> ring
    have hsum := Finset.sum_lt_sum (fun n _ => hpt n) ⟨n0, Finset.mem_univ n0, hstrict⟩
    have e : ∑ n, E.π j n * ((E.u j (cnsA E S j a1 n) + E.u j (cnsA E S j a2 n)) / 2)
        = (valA E S j a1 + valA E S j a2) / 2 := by
      unfold valA; rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e] at hsum
    have h1 : valA E S j a1 = val E S j s1 := rfl
    have h2 : valA E S j a2 = val E S j s2 := rfl
    unfold valA at hle
    linarith
  funext n
  refine Tree.induction E.tr (fun n => a1 n = a2 n) (fun n hn => ?_) (fun n m hnm ih => ?_) n
  · have h := hceq n
    unfold cnsA VA ain at h; rw [hn] at h; linarith
  · have h := hceq n
    unfold cnsA VA ain at h; simp only [hnm] at h; rw [ih] at h; linarith

end Props


/-! ## Continuity of the best plan's claims -/

/-- **Berge, when only a function of the maximiser is unique.** If every
maximiser gives the same value of a continuous `h`, then `h` at any
chosen maximiser is continuous in the parameter. -/
theorem argmax_value_continuousAt {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Y] (K : Set X) (hK : IsCompact K) (f : P × X → ℝ) (hf : Continuous f)
    (h : P × X → Y) (hh : Continuous h) (g : P → X) (hgK : ∀ p, g p ∈ K)
    (hg : ∀ p, ∀ x ∈ K, f (p, x) ≤ f (p, g p))
    (huniq : ∀ p, ∀ x ∈ K, (∀ y ∈ K, f (p, y) ≤ f (p, x)) → h (p, x) = h (p, g p)) (p0 : P) :
    ContinuousAt (fun p => h (p, g p)) p0 := by
  intro U hU
  by_contra hne
  rw [Filter.mem_map] at hne
  have hfreq : ∃ᶠ p in 𝓝 p0, h (p, g p) ∉ U := by
    refine fun hev => hne ?_
    filter_upwards [hev] with p hp
    simpa using hp
  set F := 𝓝 p0 ⊓ 𝓟 {p | h (p, g p) ∉ U}
  have : F.NeBot := Filter.frequently_iff_neBot.mp hfreq
  have hFK : Filter.map g F ≤ 𝓟 K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall fun p => hgK p
  obtain ⟨x, hxK, hcl⟩ := hK.exists_clusterPt hFK
  have hcl' : MapClusterPt x F g := hcl
  have hFle : F ≤ 𝓝 p0 := inf_le_left
  -- `x` is a maximiser at `p0`
  have hmax : ∀ y ∈ K, f (p0, y) ≤ f (p0, x) := by
    intro y hy
    by_contra hlt
    rw [not_le] at hlt
    have hc : Continuous fun q : P × X => f q - f (q.1, y) :=
      hf.sub (hf.comp (by fun_prop))
    have hev : ∀ᶠ q in 𝓝 (p0, x), f q - f (q.1, y) < 0 :=
      hc.continuousAt.eventually (gt_mem_nhds (show f (p0, x) - f (p0, y) < 0 by linarith))
    rw [nhds_prod_eq] at hev
    obtain ⟨pa, hpa, pb, hpb, hprod⟩ := Filter.eventually_prod_iff.1 hev
    have hpaF : ∀ᶠ p in F, pa p := hFle hpa
    obtain ⟨p, hpb', hpa'⟩ := ((hcl'.frequently hpb).and_eventually hpaF).exists
    have h1 := hprod hpa' hpb'
    have h2 := hg p y hy
    simp only at h1
    linarith
  have hx := huniq p0 x hxK hmax
  -- so `h` at nearby maximisers is near `h (p0, x) ∈ U`
  have hU' : h (p0, x) ∈ U := hx ▸ mem_of_mem_nhds hU
  have hev : ∀ᶠ q in 𝓝 (p0, x), h q ∈ U := hh.continuousAt (hx ▸ hU)
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hprod⟩ := Filter.eventually_prod_iff.1 hev
  have hnot : ∀ᶠ p in F, h (p, g p) ∉ U := Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hpaF : ∀ᶠ p in F, pa p := hFle hpa
  obtain ⟨p, hpb', hpa', hn⟩ :=
    ((hcl'.frequently hpb).and_eventually (hpaF.and hnot)).exists
  exact hn (hprod hpa' hpb')

section Fix

variable [Fintype Nd] [Fintype I] {E : TreeEcon Nd I} {M δ Λ ybar Rb Yb : ℝ}
  (H : THyp E M δ Λ ybar Rb Yb)
include H

/-- A chosen best plan at each capital profile. -/
noncomputable def best (S : Nd → ℝ) (j : I) : Nd → ℝ := Classical.choose (exists_best H S j)

theorem best_mem (S : Nd → ℝ) (j : I) : best H S j ∈ Frac :=
  (Classical.choose_spec (exists_best H S j)).1

theorem best_max (S : Nd → ℝ) (j : I) : ∀ s' ∈ Frac, val E S j s' ≤ val E S j (best H S j) :=
  (Classical.choose_spec (exists_best H S j)).2

/-- **The best plan's claims move continuously with capital.** -/
theorem best_acl_cont (j : I) (n : Nd) :
    Continuous fun S : CBox (Nd := Nd) M => acl E S.1 j (best H S.1 j) n := by
  refine continuous_iff_continuousAt.mpr fun S0 => ?_
  have hf : Continuous fun q : CBox (Nd := Nd) M × (Nd → ℝ) => val E q.1.1 j q.2 :=
    (val_cont E H.R_cont H.y_cont H.u_cont j).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hh : Continuous fun q : CBox (Nd := Nd) M × (Nd → ℝ) => acl E q.1.1 j q.2 n :=
    (acl_cont E H.R_cont H.y_cont j n).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exact argmax_value_continuousAt (P := CBox (Nd := Nd) M) Frac Frac_compact
    (fun q => val E q.1.1 j q.2) hf (fun q => acl E q.1.1 j q.2 n) hh (fun S => best H S.1 j)
    (fun S => best_mem H S.1 j) (fun S x hx => best_max H S.1 j x hx)
    (fun S x hx hmx => congrFun (best_unique H S.2 j hx (best_mem H S.1 j) hmx
      (best_max H S.1 j)) n) S0

/-- **Total wealth stays within the bound.** -/
theorem tot_bound {S : Nd → ℝ} (hS : S ∈ CBox M) {a : I → Nd → ℝ}
    (ha : ∀ j, Feasible E S j (a j)) (n : Nd) :
    ∑ j, VA E S j (a j) n ≤ Btop Rb Yb E.K0 (E.tr.rank n) := by
  refine Tree.induction E.tr (fun n => ∑ j, VA E S j (a j) n ≤ Btop Rb Yb E.K0 (E.tr.rank n))
    (fun n hn => ?_) (fun n m hnm ih => ?_) n
  · have hK := Kof_mem H hS n
    rw [E.tr.rank_root n hn]
    unfold VA Vof ain
    simp only [hn]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, H.F0_sum]
    have hKn : Kof E S n = E.K0 := by unfold Kof; rw [hn]
    have hR := H.R_le n _ hK.1 hK.2
    have hR0 := H.R_nonneg n _ hK.1 hK.2
    have hy := H.y_le n _ hK.1 hK.2
    show _ ≤ Rb * E.K0 + Yb
    nlinarith [H.K0_nonneg]
  · have hK := Kof_mem H hS n
    rw [E.tr.rank_par n m hnm]
    unfold VA Vof ain
    simp only [hnm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hR := H.R_le n _ hK.1 hK.2
    have hR0 := H.R_nonneg n _ hK.1 hK.2
    have hy := H.y_le n _ hK.1 hK.2
    have hle : ∑ j, a j m ≤ ∑ j, VA E S j (a j) m := Finset.sum_le_sum fun j _ => by
      have := (ha j m).2
      unfold capA capOf at this
      exact le_trans this (min_le_right _ _)
    have h0 : 0 ≤ ∑ j, a j m := Finset.sum_nonneg fun j _ => (ha j m).1
    show _ ≤ Rb * Btop Rb Yb E.K0 (E.tr.rank m) + Yb
    nlinarith [mul_le_mul_of_nonneg_left (le_trans hle ih) hR0]

theorem acl_sum_le {S : Nd → ℝ} (hS : S ∈ CBox M) (n : Nd) :
    ∑ j, acl E S j (best H S j) n ≤ M := by
  have hf : ∀ j, Feasible E S j (acl E S j (best H S j)) :=
    fun j => feasible_acl H hS j (best_mem H S j)
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (le_trans (tot_bound H hS hf n)
    (H.top n))
  have := (hf j n).2
  unfold capA capOf at this
  exact le_trans this (min_le_right _ _)

/-- **An equilibrium on the tree (PROVED).** There is a capital profile in
`[0, M]` and, for every household, a plan whose claims are the unique best
among all feasible plans (no borrowing, and the closed-financing limit),
such that capital at every node equals the claims carried into it, and
goods balance at every node: consumption plus claims carried out equal
the return on capital plus income. Every household consumes at least `δ`
everywhere. -/
theorem tree_equilibrium : ∃ S ∈ CBox M, ∃ s : I → Nd → ℝ,
    (∀ j, s j ∈ Frac ∧ (∀ a, Feasible E S j a → valA E S j a ≤ val E S j (s j)) ∧
      (∀ a, Feasible E S j a → valA E S j a = val E S j (s j) → a = acl E S j (s j)) ∧
      ∀ n, δ ≤ cns E S j (s j) n) ∧
    (∀ n, S n = ∑ j, acl E S j (s j) n) ∧
    ∀ n, ∑ j, (cns E S j (s j) n + acl E S j (s j) n)
      = E.R n (Kof E S n) * Kof E S n + ∑ j, E.y j n (Kof E S n) := by
  have hM := M_nonneg H
  set B := CBox (Nd := Nd) M
  have hcvx : Convex ℝ B := convex_pi fun _ _ => convex_Icc 0 M
  have hcpt : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : B.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, hM⟩⟩
  have hmem : ∀ S : B, (fun n => min M (∑ j, acl E S.1 j (best H S.1 j) n)) ∈ B :=
    fun S n _ => ⟨le_min hM (Finset.sum_nonneg fun j _ =>
      acl_nonneg H S.2 j (best_mem H S.1 j) n), min_le_left _ _⟩
  let G : C(B, B) := ⟨fun S => ⟨_, hmem S⟩, by
    apply Continuous.subtype_mk
    refine continuous_pi fun n => continuous_const.min ?_
    exact continuous_finsetSum _ fun j _ => best_acl_cont H j n⟩
  obtain ⟨S, hS⟩ := FixedPointToolkit.brouwer_interface B hcvx hcpt hne G
  have hfix : ∀ n, S.1 n = ∑ j, acl E S.1 j (best H S.1 j) n := fun n => by
    have h := congrArg (fun T : B => T.1 n) hS
    simp only [G, ContinuousMap.coe_mk] at h
    rw [← h, min_eq_right (acl_sum_le H S.2 n)]
  refine ⟨S.1, S.2, fun j => best H S.1 j, fun j => ⟨best_mem H S.1 j, fun a ha => ?_,
    fun a ha hv => ?_, fun n => best_floor H S.2 j (best_mem H S.1 j) (best_max H S.1 j) n⟩,
    hfix, fun n => ?_⟩
  · rw [valA_sOf j ha]; exact best_max H S.1 j _ (sOf_mem j ha)
  · have hmx : ∀ s' ∈ Frac, val E S.1 j s' ≤ val E S.1 j (sOf E S.1 j a) := fun s' hs' => by
      rw [← valA_sOf j ha, hv]; exact best_max H S.1 j s' hs'
    have := best_unique H S.2 j (sOf_mem j ha) (best_mem H S.1 j) hmx (best_max H S.1 j)
    rw [acl_sOf j ha] at this
    exact this
  · simp only [cns, cnsA, sub_add_cancel]
    unfold VA Vof
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    unfold ain Kof
    rcases hp : E.tr.par n with _ | m
    · simp only; exact H.F0_sum
    · simp only; exact (hfix m).symm

end Fix


/-! ## Witness: a worker the model keeps at zero claims -/

section Witness

/-- The root of the two-shock tree of length one. -/
def wRoot : Hist (Fin 2) 1 := ⟨0, Fin.elim0⟩

/-- The child after shock `i`. -/
def wCh (i : Fin 2) : Hist (Fin 2) 1 := ⟨1, fun _ => i⟩

theorem w_sum (f : Hist (Fin 2) 1 → ℝ) : ∑ n, f n = f wRoot + (f (wCh 0) + f (wCh 1)) := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two]
  congr 1
  · have : IsEmpty (Fin ((0 : Fin 2) : ℕ)) := (inferInstance : IsEmpty (Fin 0))
    have : Unique (Fin ((0 : Fin 2) : ℕ) → Fin 2) := Pi.uniqueOfIsEmpty _
    rw [Fintype.sum_unique]
    exact congrArg f (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))
  · have : Unique (Fin ((1 : Fin 2) : ℕ)) := (inferInstance : Unique (Fin 1))
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin ((1 : Fin 2) : ℕ)) (Fin 2)) (fun y => f ⟨1, y⟩)
      (fun i => f (wCh i)) (fun h => ?_), Fin.sum_univ_two]
    exact congrArg f (Sigma.ext rfl (heq_of_eq (funext fun x => by
      rw [Subsingleton.elim x default]; rfl)))

theorem w_par_root : histPar wRoot = none := by simp [histPar, wRoot]

theorem w_par_ch (i : Fin 2) : histPar (wCh i) = some wRoot := by
  simp only [histPar, wCh, wRoot]
  simp only [Fin.val_one, one_ne_zero, ↓reduceDIte, Option.some.injEq]
  exact Sigma.ext rfl (heq_of_eq (funext fun x => absurd x.2 (by simp)))

theorem w_rank_root : wRoot.1.val = 0 := rfl
theorem w_rank_ch (i : Fin 2) : (wCh i).1.val = 1 := rfl

/-- Flattened CRRA utility with curvature 2: `1 - 1/max c (1/40)`. It equals
`crraUtility 2 c` for `c ≥ 1/40`. -/
noncomputable def uW (c : ℝ) : ℝ := 1 - (max c (1 / 40))⁻¹

theorem uW_eq_crra {c : ℝ} (hc : 1 / 40 ≤ c) : uW c = CrraGeneralSigma.crraUtility 2 c := by
  unfold uW CrraGeneralSigma.crraUtility
  rw [max_eq_left hc, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  ring

theorem uW_cont : Continuous uW :=
  continuous_const.sub ((continuous_id.max continuous_const).inv₀ fun c =>
    (lt_of_lt_of_le (by norm_num) (le_max_right c (1 / 40))).ne')

theorem uW_mono : Monotone uW := fun x y hxy => by
  unfold uW
  have h1 : (0 : ℝ) < max x (1 / 40) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have := inv_anti₀ h1 (max_le_max hxy le_rfl)
  linarith

theorem uW_le_one (c : ℝ) : uW c ≤ 1 := by
  unfold uW
  have : (0 : ℝ) < (max c (1 / 40))⁻¹ := inv_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  linarith

theorem uW_sconc : StrictConcaveOn ℝ (Set.Ici (1 / 40)) uW := by
  refine ⟨convex_Ici _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hx' : (1 / 40 : ℝ) ≤ x := hx
  have hy' : (1 / 40 : ℝ) ≤ y := hy
  have hz : (1 / 40 : ℝ) ≤ a * x + b * y := by nlinarith
  have hc := (strictConvexOn_zpow (m := -1) (by norm_num) (by norm_num)).2
    (show x ∈ Set.Ioi (0 : ℝ) from lt_of_lt_of_le (by norm_num) hx')
    (show y ∈ Set.Ioi (0 : ℝ) from lt_of_lt_of_le (by norm_num) hy') hxy ha hb hab
  simp only [smul_eq_mul, zpow_neg_one] at hc
  simp only [smul_eq_mul]
  unfold uW
  rw [max_eq_left hx', max_eq_left hy', max_eq_left hz]
  nlinarith

/-- Patience: the worker `1/4`, the owner `1/2`. -/
noncomputable def βW : Fin 2 → ℝ := ![1 / 4, 1 / 2]

/-- Probability of a node: `1` at the root, `1/2` for each shock. -/
noncomputable def pW (n : Hist (Fin 2) 1) : ℝ := if n.1.val = 0 then 1 else 1 / 2

/-- Income: the worker earns `1/2` now and `1` after either shock; the
owner earns `1/2` everywhere. -/
noncomputable def yW (j : Fin 2) (n : Hist (Fin 2) 1) (_K : ℝ) : ℝ :=
  if j = 0 then (if n.1.val = 0 then 1 / 2 else 1) else 1 / 2

/-- **The witness tree economy.** Return one on claims, financing open
everywhere, the worker starting with no claims and the owner with all of
them. -/
noncomputable def wE : TreeEcon (Hist (Fin 2) 1) (Fin 2) where
  tr := histTree (Fin 2) 1
  K0 := 1
  R := fun _ _ => 1
  y := yW
  F0 := ![0, 1]
  π := fun j n => βW j ^ n.1.val * pW n
  u := fun _ => uW
  κ := fun _ => 1
  dep := 0

theorem wE_weights : ProbWeights wE βW pW where
  β_pos := fun j => by fin_cases j <;> norm_num [βW]
  p_pos := fun n => by unfold pW; split_ifs <;> norm_num
  p_root := fun n hn => by
    have := (histTree (Fin 2) 1).rank_root n hn
    simp only [histTree] at this
    simp [pW, this]
  p_children := fun m ⟨n, hn⟩ => by
    have hr := (histTree (Fin 2) 1).rank_par n m hn
    simp only [histTree] at hr
    have hm0 : m.1.val = 0 := by have := n.1.isLt; omega
    have hm : m = wRoot := Sigma.ext (Fin.ext hm0) (by
      rw [Fin.heq_fun_iff (by rw [hm0]; rfl)]; intro i; exact absurd i.isLt (by simp [hm0]))
    subst hm
    rw [Finset.sum_filter, w_sum]
    simp only [wE, histTree, w_par_root, w_par_ch, reduceCtorEq, ite_false, ite_true, pW,
      w_rank_root, w_rank_ch]
    norm_num
  π_eq := fun j n => rfl

theorem wE_sumπ (j : Fin 2) : ∑ m, wE.π j m = 1 + βW j := by
  rw [w_sum]; simp only [wE, pW, w_rank_root, w_rank_ch]; norm_num; ring

theorem wE_hyp : THyp wE 4 (1 / 40) 1 (1 / 2) 1 (3 / 2) where
  π_pos := fun j n => wE_weights.π_pos j n
  R_cont := fun _ => continuous_const
  y_cont := fun _ _ => continuous_const
  u_cont := fun _ => uW_cont
  u_mono := fun _ => uW_mono
  u_sconc := fun _ => uW_sconc
  δ_nonneg := by norm_num
  δ_le := by norm_num
  ybar_pos := by norm_num
  floor := Or.inr ⟨fun _ c => uW_le_one c, fun j n => by
    rw [wE_sumπ]
    have hu1 : uW (1 / 40) = -39 := by unfold uW; norm_num
    have hu2 : uW (1 / 2) = -1 := by unfold uW; norm_num
    show wE.π j n * uW (1 / 40) + (1 + βW j - wE.π j n) * 1 < (1 + βW j) * uW (1 / 2)
    rw [hu1, hu2]
    simp only [wE, pW]
    have hn := n.1.isLt
    fin_cases j <;> (rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | h <;>
      simp_all [βW] <;> norm_num)⟩
  K0_nonneg := by norm_num [wE]
  K0_le := by norm_num [wE]
  R_nonneg := fun _ _ _ _ => by norm_num [wE]
  R_le := fun _ _ _ _ => by norm_num [wE]
  y_ge := fun j n _ _ _ => by
    fin_cases j <;> simp only [wE, yW] <;> split_ifs <;> norm_num
  y_le := fun n _ _ _ => by
    simp only [wE, yW, Fin.sum_univ_two, Fin.isValue, one_ne_zero, ite_false, ite_true]
    split_ifs <;> norm_num
  F0_nonneg := fun j => by fin_cases j <;> norm_num [wE]
  F0_sum := by simp [wE, Fin.sum_univ_two]
  κ_nonneg := fun _ => by norm_num [wE]
  κ_le := fun _ => by norm_num [wE]
  dep_nonneg := by norm_num [wE]
  dep_le := by norm_num [wE]
  top := fun n => by
    simp only [wE, histTree]
    have := n.1.isLt
    interval_cases h : n.1.val <;> norm_num [Btop]

/-- The worker's consumption under a plan in claims. -/
theorem w_cns (S : Hist (Fin 2) 1 → ℝ) (a : Hist (Fin 2) 1 → ℝ) :
    cnsA wE S 0 a wRoot = 1 / 2 - a wRoot ∧
      ∀ i, cnsA wE S 0 a (wCh i) = a wRoot + 1 - a (wCh i) := by
  refine ⟨?_, fun i => ?_⟩
  · simp only [cnsA, VA, Vof, ain, wE, histTree, w_par_root]
    simp [yW, wRoot]
  · simp only [cnsA, VA, Vof, ain, wE, histTree, w_par_ch]
    simp [yW, wCh]

theorem uW_low {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : uW (1 / 2 - x) ≤ -1 - 4 * x := by
  unfold uW
  rcases le_total (1 / 40) (1 / 2 - x) with h | h
  · rw [max_eq_left h]
    have hp : 0 < 1 / 2 - x := lt_of_lt_of_le (by norm_num) h
    have : 2 + 4 * x ≤ (1 / 2 - x)⁻¹ := by
      rw [le_inv_comm₀ (by linarith) hp]
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  · rw [max_eq_right h]; norm_num; linarith

theorem uW_high {x : ℝ} (hx0 : 0 ≤ x) : uW (1 + x) ≤ x := by
  unfold uW
  rw [max_eq_left (by linarith)]
  have : 1 - x ≤ (1 + x)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- **The worker's best plan carries no claims.** Against every feasible
plan, holding no claims is at least as good. -/
theorem worker_zero_best (S : Hist (Fin 2) 1 → ℝ) (a : Hist (Fin 2) 1 → ℝ)
    (ha : Feasible wE S 0 a) : valA wE S 0 a ≤ valA wE S 0 0 := by
  obtain ⟨hr, hc⟩ := w_cns S a
  obtain ⟨hr0, hc0⟩ := w_cns S 0
  have har := (ha wRoot).1
  have har2 : a wRoot ≤ 1 / 2 := by
    have := cnsA_nonneg (E := wE) 0 ha wRoot; rw [hr] at this; linarith
  unfold valA
  rw [w_sum, w_sum]
  simp only [hr, hc, hr0, hc0, Pi.zero_apply, sub_zero]
  simp only [wE, pW, w_rank_root, w_rank_ch, βW]
  have h1 := uW_low har har2
  have h2 : ∀ i, uW (a wRoot + 1 - a (wCh i)) ≤ a wRoot := fun i => by
    have := uW_mono (show a wRoot + 1 - a (wCh i) ≤ 1 + a wRoot by linarith [(ha (wCh i)).1])
    linarith [uW_high har]
  have e1 : uW (1 / 2) = -1 := by unfold uW; norm_num
  have e2 : uW (0 + 1) = 0 := by unfold uW; norm_num
  rw [e1, e2]
  norm_num
  nlinarith [h2 0, h2 1]

/-- **Witness (PROVED).** On the two-shock tree, a worker with patience
`1/4`, income `1/2` now and `1` after either shock, and no starting claims,
next to an owner with patience `1/2`: `tree_equilibrium` applies, and in
every such equilibrium the model keeps the worker at zero claims at every
node. -/
theorem tree_witness :
    ProbWeights wE βW pW ∧
    ∃ S ∈ CBox 4, ∃ s : Fin 2 → Hist (Fin 2) 1 → ℝ,
      (∀ j, s j ∈ Frac ∧ (∀ a, Feasible wE S j a → valA wE S j a ≤ val wE S j (s j)) ∧
        (∀ a, Feasible wE S j a → valA wE S j a = val wE S j (s j) → a = acl wE S j (s j)) ∧
        ∀ n, 1 / 40 ≤ cns wE S j (s j) n) ∧
      (∀ n, S n = ∑ j, acl wE S j (s j) n) ∧
      (∀ n, ∑ j, (cns wE S j (s j) n + acl wE S j (s j) n)
        = wE.R n (Kof wE S n) * Kof wE S n + ∑ j, wE.y j n (Kof wE S n)) ∧
      acl wE S 0 (s 0) = 0 := by
  obtain ⟨S, hS, s, hj, hfix, hgoods⟩ := tree_equilibrium wE_hyp
  refine ⟨wE_weights, S, hS, s, hj, hfix, hgoods, ?_⟩
  obtain ⟨hs, hopt, huniq, -⟩ := hj 0
  have hf0 : Feasible wE S 0 0 := fun n => by
    refine ⟨le_rfl, ?_⟩
    have := capOf_nonneg wE_hyp hS 0 n (ain_nonneg wE_hyp 0 (fun _ => le_rfl) n)
    exact this
  have hle := hopt 0 hf0
  have hge : val wE S 0 (s 0) ≤ valA wE S 0 0 :=
    worker_zero_best S _ (feasible_acl wE_hyp hS 0 hs)
  exact (huniq 0 hf0 (le_antisymm hle hge)).symm

/-- **NEGATIVE: drop no borrowing.** The same worker, allowed to borrow a
quarter at the root and repay it after the shock, does strictly better
than every plan without borrowing. So the limit binds: unconstrained, the
worker borrows. -/
theorem worker_would_borrow_NEGATIVE (S : Hist (Fin 2) 1 → ℝ) :
    ∃ b : Hist (Fin 2) 1 → ℝ, b wRoot < 0 ∧
      ∀ a, Feasible wE S 0 a → valA wE S 0 a < valA wE S 0 b := by
  refine ⟨fun n => if n.1.val = 0 then -1 / 4 else 0, by simp [wRoot]; norm_num, fun a ha => ?_⟩
  refine lt_of_le_of_lt (worker_zero_best S a ha) ?_
  obtain ⟨hr0, hc0⟩ := w_cns S 0
  obtain ⟨hr, hc⟩ := w_cns S (fun n => if n.1.val = 0 then -1 / 4 else 0)
  unfold valA
  rw [w_sum, w_sum]
  simp only [hr, hc, hr0, hc0, Pi.zero_apply, sub_zero, w_rank_root, w_rank_ch,
    ite_true, one_ne_zero, ite_false]
  simp only [wE, pW, w_rank_root, w_rank_ch, βW]
  have e1 : uW (1 / 2) = -1 := by unfold uW; norm_num
  have e2 : uW (0 + 1) = 0 := by unfold uW; norm_num
  have e3 : uW (1 / 2 - -1 / 4) = -1 / 3 := by unfold uW; norm_num
  have e4 : uW (-1 / 4 + 1) = -1 / 3 := by unfold uW; norm_num
  rw [e1, e2, e3, e4]
  norm_num

end Witness

end CompleteLoopTree

#print axioms CompleteLoopTree.Tree.induction
#print axioms CompleteLoopTree.aF_stable
#print axioms CompleteLoopTree.acl_eq
#print axioms CompleteLoopTree.Kof_cont
#print axioms CompleteLoopTree.Vof_cont
#print axioms CompleteLoopTree.capOf_cont
#print axioms CompleteLoopTree.aF_cont
#print axioms CompleteLoopTree.acl_cont
#print axioms CompleteLoopTree.ain_acl_cont
#print axioms CompleteLoopTree.cns_cont
#print axioms CompleteLoopTree.val_cont
#print axioms CompleteLoopTree.ProbWeights.π_pos
#print axioms CompleteLoopTree.M_nonneg
#print axioms CompleteLoopTree.Kof_mem
#print axioms CompleteLoopTree.Vof_ge
#print axioms CompleteLoopTree.capOf_nonneg
#print axioms CompleteLoopTree.acl_nonneg
#print axioms CompleteLoopTree.ain_nonneg
#print axioms CompleteLoopTree.feasible_acl
#print axioms CompleteLoopTree.sOf_mem
#print axioms CompleteLoopTree.acl_sOf
#print axioms CompleteLoopTree.valA_sOf
#print axioms CompleteLoopTree.cnsA_nonneg
#print axioms CompleteLoopTree.Frac_compact
#print axioms CompleteLoopTree.zero_mem_Frac
#print axioms CompleteLoopTree.exists_best
#print axioms CompleteLoopTree.best_floor
#print axioms CompleteLoopTree.ain_avg
#print axioms CompleteLoopTree.Vof_avg
#print axioms CompleteLoopTree.cnsA_avg
#print axioms CompleteLoopTree.feasible_avg
#print axioms CompleteLoopTree.best_unique
#print axioms CompleteLoopTree.argmax_value_continuousAt
#print axioms CompleteLoopTree.best_mem
#print axioms CompleteLoopTree.best_max
#print axioms CompleteLoopTree.best_acl_cont
#print axioms CompleteLoopTree.tot_bound
#print axioms CompleteLoopTree.acl_sum_le
#print axioms CompleteLoopTree.tree_equilibrium
#print axioms CompleteLoopTree.w_sum
#print axioms CompleteLoopTree.w_par_root
#print axioms CompleteLoopTree.w_par_ch
#print axioms CompleteLoopTree.w_rank_root
#print axioms CompleteLoopTree.w_rank_ch
#print axioms CompleteLoopTree.uW_eq_crra
#print axioms CompleteLoopTree.uW_cont
#print axioms CompleteLoopTree.uW_mono
#print axioms CompleteLoopTree.uW_le_one
#print axioms CompleteLoopTree.uW_sconc
#print axioms CompleteLoopTree.wE_weights
#print axioms CompleteLoopTree.wE_sumπ
#print axioms CompleteLoopTree.wE_hyp
#print axioms CompleteLoopTree.w_cns
#print axioms CompleteLoopTree.uW_low
#print axioms CompleteLoopTree.uW_high
#print axioms CompleteLoopTree.worker_zero_best
#print axioms CompleteLoopTree.tree_witness
#print axioms CompleteLoopTree.worker_would_borrow_NEGATIVE
