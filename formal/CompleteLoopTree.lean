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

Work in progress. This part fixes the objects, so that other files can
build on the same types.

## Objects

- `Tree`: a finite set of nodes, each with at most one parent, and a rank
  (the date) that rises by one from parent to child and stays below `T`.
- `Hist S T`: histories of shocks from a set `S`, of length at most `T`,
  with the parent obtained by dropping the last shock (`histTree`).
- `TreeEcon`: the economy on a tree. Capital at a node is the saving
  chosen at its parent (`Kof`). The gross return on claims `R n K` and
  household income `y j n K` are functions of the node and the capital
  there, so a levy split or an investment rule can be plugged in.
- A household's plan is a saved fraction `s n ∈ [0, smax n]` of its
  wealth at every node, where `smax n ∈ [0, 1]` is `1` where financing is
  open and `0` where a failed repair has closed it. Wealth is `W n = R n (K n) * (claims entering n) + y n (K n)`,
  claims carried out are `s n * W n ≥ 0` (no borrowing) and consumption is
  `(1 - s n) * W n ≥ 0`.
-/

namespace CompleteLoopTree

open Finset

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
  /-- The largest fraction of wealth that can be carried out of a node:
  `1` where financing is open, `0` where it is closed. -/
  smax : Nd → ℝ

variable {Nd I : Type*}

section Defs

variable (E : TreeEcon Nd I)

/-- Capital at a node: the saving `S` chosen at its parent, `K0` at the root. -/
def Kof (S : Nd → ℝ) (n : Nd) : ℝ :=
  match E.tr.par n with
  | none => E.K0
  | some m => S m

/-- Wealth with `k` steps of history computed. -/
noncomputable def Wf (S : Nd → ℝ) (j : I) (s : Nd → ℝ) : ℕ → Nd → ℝ
  | 0, _ => 0
  | k + 1, n => E.R n (Kof E S n) *
      (match E.tr.par n with
        | none => E.F0 j
        | some m => s m * Wf S j s k m) + E.y j n (Kof E S n)

/-- Household `j`'s wealth at a node under saved fractions `s`. -/
noncomputable def W (S : Nd → ℝ) (j : I) (s : Nd → ℝ) (n : Nd) : ℝ := Wf E S j s E.tr.T n

/-- Claims carried out of a node. -/
noncomputable def acl (S : Nd → ℝ) (j : I) (s : Nd → ℝ) (n : Nd) : ℝ := s n * W E S j s n

/-- Consumption at a node. -/
noncomputable def cns (S : Nd → ℝ) (j : I) (s : Nd → ℝ) (n : Nd) : ℝ := (1 - s n) * W E S j s n

/-- Discounted expected utility of a plan. -/
noncomputable def val [Fintype Nd] (S : Nd → ℝ) (j : I) (s : Nd → ℝ) : ℝ :=
  ∑ n, E.π j n * E.u j (cns E S j s n)

/-- Saved fractions in `[0, smax n]` at every node. -/
def Frac : Set (Nd → ℝ) := Set.pi Set.univ fun n => Set.Icc 0 (E.smax n)

/-- Claims entering a node under a plan in claims `a`. -/
def ain (j : I) (a : Nd → ℝ) (n : Nd) : ℝ :=
  match E.tr.par n with
  | none => E.F0 j
  | some m => a m

/-- Consumption under a plan in claims `a`. -/
noncomputable def cnsA (S : Nd → ℝ) (j : I) (a : Nd → ℝ) (n : Nd) : ℝ :=
  E.R n (Kof E S n) * ain E j a n + E.y j n (Kof E S n) - a n

/-- Wealth under a plan in claims. -/
noncomputable def VA (S : Nd → ℝ) (j : I) (a : Nd → ℝ) (n : Nd) : ℝ :=
  E.R n (Kof E S n) * ain E j a n + E.y j n (Kof E S n)

/-- **A no-borrowing plan in claims**: claims carried out are never
negative and at most the fraction `smax` of wealth, so consumption is
never negative either. -/
def Feasible (S : Nd → ℝ) (j : I) (a : Nd → ℝ) : Prop :=
  ∀ n, 0 ≤ a n ∧ a n ≤ E.smax n * VA E S j a n

/-- Discounted expected utility of a plan in claims. -/
noncomputable def valA [Fintype Nd] (S : Nd → ℝ) (j : I) (a : Nd → ℝ) : ℝ :=
  ∑ n, E.π j n * E.u j (cnsA E S j a n)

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

/-- Computing more history does not change wealth once the node's rank is covered. -/
theorem Wf_stable (n : Nd) : ∀ k k', E.tr.rank n < k → E.tr.rank n < k' →
    Wf E S j s k n = Wf E S j s k' n := by
  refine Tree.induction E.tr (fun n => ∀ k k', E.tr.rank n < k → E.tr.rank n < k' →
    Wf E S j s k n = Wf E S j s k' n) (fun n hn k k' hk hk' => ?_) (fun n m hnm ih k k' hk hk' => ?_) n
  · obtain ⟨k, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k0, k' = k0 + 1 := ⟨k' - 1, by omega⟩
    simp only [Wf, hn]
  · have hr := E.tr.rank_par n m hnm
    obtain ⟨k, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k0, k' = k0 + 1 := ⟨k' - 1, by omega⟩
    simp only [Wf, hnm]
    rw [ih k k' (by omega) (by omega)]

/-- The incoming claims at a node under saved fractions `s`. -/
noncomputable def inflow (n : Nd) : ℝ :=
  match E.tr.par n with
  | none => E.F0 j
  | some m => s m * W E S j s m

/-- **The wealth equation.** -/
theorem W_eq (n : Nd) :
    W E S j s n = E.R n (Kof E S n) * inflow E S j s n + E.y j n (Kof E S n) := by
  have hT := E.tr.rank_lt n
  unfold W
  obtain ⟨T0, hT0⟩ : ∃ T0, E.tr.T = T0 + 1 := ⟨E.tr.T - 1, by omega⟩
  rw [hT0]
  unfold inflow
  rcases hp : E.tr.par n with _ | m
  · simp only [Wf, hp]
  · have hr := E.tr.rank_par n m hp
    simp only [Wf, hp]
    unfold W
    rw [Wf_stable E S j s m T0 E.tr.T (by omega) (by omega)]

theorem inflow_eq_ain (n : Nd) : inflow E S j s n = ain E j (acl E S j s) n := by
  unfold inflow ain acl
  rcases E.tr.par n with _ | m <;> rfl

/-- Consumption under fractions is consumption under the claims they carry. -/
theorem cns_eq (n : Nd) : cns E S j s n = cnsA E S j (acl E S j s) n := by
  unfold cns cnsA
  rw [← inflow_eq_ain, ← W_eq]
  unfold acl
  ring

end Wealth

/-! ## Continuity -/

section Cont

variable (E : TreeEcon Nd I)

theorem Kof_cont (n : Nd) : Continuous fun S : Nd → ℝ => Kof E S n := by
  unfold Kof
  rcases E.tr.par n with _ | m
  · exact continuous_const
  · exact continuous_apply m

theorem Wf_cont (hR : ∀ n, Continuous (E.R n)) (hy : ∀ j n, Continuous (E.y j n)) (j : I) :
    ∀ k n, Continuous fun p : (Nd → ℝ) × (Nd → ℝ) => Wf E p.1 j p.2 k n
  | 0, n => continuous_const
  | k + 1, n => by
      have hK : Continuous fun p : (Nd → ℝ) × (Nd → ℝ) => Kof E p.1 n :=
        (Kof_cont E n).comp continuous_fst
      simp only [Wf]
      refine ((hR n).comp hK).mul ?_ |>.add ((hy j n).comp hK)
      rcases E.tr.par n with _ | m
      · exact continuous_const
      · exact ((continuous_apply m).comp continuous_snd).mul (Wf_cont hR hy j k m)

theorem cns_cont (hR : ∀ n, Continuous (E.R n)) (hy : ∀ j n, Continuous (E.y j n)) (j : I)
    (n : Nd) : Continuous fun p : (Nd → ℝ) × (Nd → ℝ) => cns E p.1 j p.2 n :=
  (continuous_const.sub ((continuous_apply n).comp continuous_snd)).mul (Wf_cont E hR hy j _ n)

theorem acl_cont (hR : ∀ n, Continuous (E.R n)) (hy : ∀ j n, Continuous (E.y j n)) (j : I)
    (n : Nd) : Continuous fun p : (Nd → ℝ) × (Nd → ℝ) => acl E p.1 j p.2 n :=
  ((continuous_apply n).comp continuous_snd).mul (Wf_cont E hR hy j _ n)

theorem val_cont [Fintype Nd] (hR : ∀ n, Continuous (E.R n)) (hy : ∀ j n, Continuous (E.y j n))
    (hu : ∀ j, Continuous (E.u j)) (j : I) :
    Continuous fun p : (Nd → ℝ) × (Nd → ℝ) => val E p.1 j p.2 :=
  continuous_finsetSum _ fun n _ => continuous_const.mul ((hu j).comp (cns_cont E hR hy j n))

end Cont

end CompleteLoopTree


