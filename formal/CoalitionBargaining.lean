/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import NashBargaining
import OwnershipFundCore
import EquilibriumCore

/-!
# Coalitions and bargaining (Stage 1082)

Two parties share a surplus `S` with disagreement payoffs `d1, d2`. The Nash product of a split
`x` (party 1 gets `x`, party 2 gets `S - x`) is `(x - d1) (S - x - d2)`.

* `nash_split_best`: the split `x* = d1 + (S - d1 - d2) / 2` gives the largest Nash product.
* `nash_split_unique`: no other split gives as much.
* `nash_split_ir`: if `d1 + d2 ≤ S`, each party gets at least its disagreement payoff.
* `outside_option_helps`: a better outside option raises a party's share by half the improvement.

**Built on earlier stages.** Stage 247 (`nash_247`) is a generic strictly-concave
unique-maximiser lemma on a compact convex set; it does not model a disagreement point or the
Nash product, so it is not itself a Nash bargaining solution. Core allocations are efficient and
coalitionally rational (Stage 863, `core_efficient_863`, `core_rational_863`); competitive
equilibria are not blocked (Stage 265, `not_blocked_265`).

**Not claimed here.** Two parties only; coalitions of more than two are covered by the core results
cited, not by new bargaining results.
-/

noncomputable section

namespace CoalitionBargaining

def nash (S d1 d2 x : ℝ) : ℝ := (x - d1) * (S - x - d2)

def split (S d1 d2 : ℝ) : ℝ := d1 + (S - d1 - d2) / 2

theorem nash_split_best (S d1 d2 x : ℝ) : nash S d1 d2 x ≤ nash S d1 d2 (split S d1 d2) := by
  unfold nash split; nlinarith [sq_nonneg (x - d1 - (S - d1 - d2) / 2)]

theorem nash_split_unique {S d1 d2 x : ℝ} (h : nash S d1 d2 (split S d1 d2) ≤ nash S d1 d2 x) :
    x = split S d1 d2 := by
  unfold nash split at *
  have : (x - d1 - (S - d1 - d2) / 2) ^ 2 ≤ 0 := by nlinarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
  linarith

theorem nash_split_ir {S d1 d2 : ℝ} (h : d1 + d2 ≤ S) :
    d1 ≤ split S d1 d2 ∧ d2 ≤ S - split S d1 d2 := by
  unfold split; constructor <;> linarith

theorem outside_option_helps (S d2 d1 d1' : ℝ) :
    split S d1' d2 - split S d1 d2 = (d1' - d1) / 2 := by
  unfold split; ring

alias nash_247 := NashBargaining.nash_bargaining_solution
alias core_efficient_863 := OwnershipFundCore.IsInCore.isEfficient
alias core_rational_863 := OwnershipFundCore.IsInCore.isCoalitionallyRational
alias not_blocked_265 := EquilibriumCore.not_blocked

/-- Composition (fix-brief alias round, PARTIAL integration):
`nash_split_best` and `nash_split_ir` composed with Stage 863's core
projections (`core_efficient_863`, `core_rational_863`), applied in the
proof, not merely cited: the two-party split maximises the Nash product and
is individually rational, and a supplied core allocation is efficient and
coalitionally rational. `nash_247` and `not_blocked_265` remain aliases not
used in proofs, and no bargaining result for more than two parties, or
derivation of the core allocation from the split, is claimed. -/
theorem nash_core_composition {ι : Type*} [Fintype ι] {S d1 d2 : ℝ}
    (h : d1 + d2 ≤ S) {v : Finset ι → ℝ} {x : ι → ℝ}
    (hx : OwnershipFundCore.IsInCore v x) :
    (∀ z : ℝ, nash S d1 d2 z ≤ nash S d1 d2 (split S d1 d2)) ∧
    (d1 ≤ split S d1 d2 ∧ d2 ≤ S - split S d1 d2) ∧
    OwnershipFundCore.IsEfficient v x ∧
    OwnershipFundCore.IsCoalitionallyRational v x :=
  ⟨fun z => nash_split_best S d1 d2 z, nash_split_ir h,
    core_efficient_863 hx, core_rational_863 hx⟩

/-- Witness for `nash_core_composition`: surplus `4` with disagreement
payoffs `1` and `1` (split `2`), and a two-player core allocation paying
`1` to each player in a game worth the size of each coalition; hypotheses
checked and the composition applied. -/
theorem nash_core_composition_witness :
    (1 : ℝ) + 1 ≤ 4 ∧
    OwnershipFundCore.IsInCore (fun S : Finset (Fin 2) => ∑ _i ∈ S, (1 : ℝ))
      (fun _ => (1 : ℝ)) ∧
    ((∀ z : ℝ, nash 4 1 1 z ≤ nash 4 1 1 (split 4 1 1)) ∧
    ((1 : ℝ) ≤ split 4 1 1 ∧ (1 : ℝ) ≤ 4 - split 4 1 1) ∧
    OwnershipFundCore.IsEfficient (fun S : Finset (Fin 2) => ∑ _i ∈ S, (1 : ℝ))
      (fun _ => (1 : ℝ)) ∧
    OwnershipFundCore.IsCoalitionallyRational
      (fun S : Finset (Fin 2) => ∑ _i ∈ S, (1 : ℝ)) (fun _ => (1 : ℝ))) := by
  have hx : OwnershipFundCore.IsInCore
      (fun S : Finset (Fin 2) => ∑ _i ∈ S, (1 : ℝ)) (fun _ => (1 : ℝ)) :=
    OwnershipFundCore.isInCore_iff_forall_finset.mpr
      ⟨by simp, fun S => le_refl _⟩
  exact ⟨by norm_num, hx, nash_core_composition (S := 4) (d1 := 1) (d2 := 1) (by norm_num) hx⟩

/-- NEGATIVE for `nash_core_composition`: dropping the named hypothesis `h`
(`d1 + d2 ≤ S`) breaks individual rationality: with surplus `1` and
disagreement payoffs `1` and `1` the split is `1 / 2`, below party 1's
disagreement payoff. The core-allocation hypothesis is retained, taken from
the witness. -/
theorem nash_core_composition_NEGATIVE :
    ¬ (1 : ℝ) + 1 ≤ 1 ∧
    OwnershipFundCore.IsInCore (fun S : Finset (Fin 2) => ∑ _i ∈ S, (1 : ℝ))
      (fun _ => (1 : ℝ)) ∧
    ¬ ((1 : ℝ) ≤ split 1 1 1 ∧ (1 : ℝ) ≤ 1 - split 1 1 1) :=
  ⟨by norm_num, nash_core_composition_witness.2.1, by norm_num [split]⟩

end CoalitionBargaining

#print axioms CoalitionBargaining.nash_split_best
#print axioms CoalitionBargaining.nash_split_unique
#print axioms CoalitionBargaining.nash_split_ir
#print axioms CoalitionBargaining.outside_option_helps
#print axioms CoalitionBargaining.nash_247
#print axioms CoalitionBargaining.core_efficient_863
#print axioms CoalitionBargaining.core_rational_863
#print axioms CoalitionBargaining.not_blocked_265
#print axioms CoalitionBargaining.nash_core_composition
#print axioms CoalitionBargaining.nash_core_composition_witness
#print axioms CoalitionBargaining.nash_core_composition_NEGATIVE
