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

Work in progress.

## Objects

- `Tree`: a finite set of nodes, each with at most one parent, and a rank
  (the date) that rises by one from parent to child and stays below `T`.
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
-/

namespace CompleteLoopTree

open Finset Filter Topology

/-- **A finite event tree.** -/
structure Tree (Nd : Type*) where
  par : Nd → Option Nd
  rank : Nd → ℕ
  T : ℕ
  rank_lt : ∀ n, rank n < T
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
  T := T + 1
  rank_lt := fun n => n.1.isLt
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
noncomputable def acl (S : Nd → ℝ) (j : I) (s : Nd → ℝ) (n : Nd) : ℝ := aF E S j s E.tr.T n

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
  have hT := E.tr.rank_lt n
  unfold acl capA ain
  obtain ⟨T0, hT0⟩ : ∃ T0, E.tr.T = T0 + 1 := ⟨E.tr.T - 1, by omega⟩
  rw [hT0]
  rcases hp : E.tr.par n with _ | m
  · simp only [aF, hp]
  · have hr := E.tr.rank_par n m hp
    simp only [hp]
    rw [aF_stable E S j s m (T0 + 1) T0 (by omega) (by omega)]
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

end CompleteLoopTree
