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
- A household's plan is a saved fraction `s n ∈ [0, 1]` of its wealth at
  every node. Wealth is `W n = R n (K n) * (claims entering n) + y n (K n)`,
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

/-- Saved fractions in `[0, 1]` at every node. -/
def Frac : Set (Nd → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 1

/-- Claims entering a node under a plan in claims `a`. -/
def ain (j : I) (a : Nd → ℝ) (n : Nd) : ℝ :=
  match E.tr.par n with
  | none => E.F0 j
  | some m => a m

/-- Consumption under a plan in claims `a`. -/
noncomputable def cnsA (S : Nd → ℝ) (j : I) (a : Nd → ℝ) (n : Nd) : ℝ :=
  E.R n (Kof E S n) * ain E j a n + E.y j n (Kof E S n) - a n

/-- **A no-borrowing plan in claims**: claims carried out and consumption
are never negative. -/
def Feasible (S : Nd → ℝ) (j : I) (a : Nd → ℝ) : Prop :=
  ∀ n, 0 ≤ a n ∧ 0 ≤ cnsA E S j a n

/-- Discounted expected utility of a plan in claims. -/
noncomputable def valA [Fintype Nd] (S : Nd → ℝ) (j : I) (a : Nd → ℝ) : ℝ :=
  ∑ n, E.π j n * E.u j (cnsA E S j a n)

/-- Capital is in `[0, M]` at every node. -/
def CBox (M : ℝ) : Set (Nd → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 M

end Defs

end CompleteLoopTree


