/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import NetworkResilience
import EnterpriseOwnership
import BalancedGrowth
import GrowingFundedEquilibrium
import EnergyFundEquilibrium

/-!
# Integrated network equilibrium (Stage 1079)

A productive input-output network `A` with labour coefficients `l`, a wage `w ≥ 0` and a residual
return `π ≥ 0` to owners of the inputs advanced.

* `network_equilibrium`: if `A` is productive and `(1 + π) A` is productive by rows, then for
  every non-negative final demand `c` there is exactly one gross output `x` serving it, and there
  are non-negative ownership prices `p` with `p j = (1 + π) (p A) j + w l j`.
* `income_identity`: at those prices and that output, the value of final demand equals owners'
  residual income `π ∑ (p A) j x j` plus wages `w ∑ l j x j`. There is no third claimant: no
  interest is paid to anyone.
* `owners_get_residual`: owners of process `j` receive exactly `(1 + π)` times what they advance.

**Built on earlier stages.** Uniqueness and the value-added identity are Stage 1070; resilience is
Stage 1078; cross-holdings add nothing to outside ownership (Stage 1075, `no_double_count_1075`).
The households' side of this network, with log tastes and patience `β (1 + π) = 1`, is the
stationary ownership equilibrium of Stage 878 (`stationary_878`). Balanced growth at a positive
rate is Stage 879 (`balanced_growth_879`), and a growing economy with a fund that owns enterprises
is Stage 880 (`growing_funded_880`). The energy fund is Stage 817 (`energy_fund_817`).

**Status: PARTIAL for the roadmap goal.** This stage composes the network side with the earlier
household results by reference. It does not prove a single theorem in which many enterprises,
cross-holdings, factor choice and household saving are all chosen at once.

**Not claimed here.** Fixed coefficients; the return `π` and the wage `w` are given here, as in
Stage 876.
-/

noncomputable section
open scoped BigOperators

namespace IntegratedNetwork

open SelfReproduction

variable {G : Type*} [Fintype G]

theorem network_equilibrium {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {π : ℝ} (hπ : 0 ≤ π) (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j) {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) :
    (∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
    ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j :=
  ⟨ProductiveNetwork.network_output hA hP hc, ownership_prices hA hπ hPπ hw hl⟩

theorem income_identity {A : G → G → ℝ} {π w : ℝ} {l p c x : G → ℝ}
    (hp : ∀ j, p j = (1 + π) * vecMul p A j + w * l j)
    (hx : ∀ g, x g = mulVec A x g + c g) :
    ∑ g, p g * c g = π * ∑ j, vecMul p A j * x j + w * ∑ j, l j * x j := by
  rw [← ProductiveNetwork.value_added_identity p hx, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ProductiveNetwork.valueAdded
  rw [hp j]; ring

theorem owners_get_residual {A : G → G → ℝ} {π w : ℝ} {l p : G → ℝ}
    (hp : ∀ j, p j = (1 + π) * vecMul p A j + w * l j) (j : G) :
    p j - w * l j = (1 + π) * vecMul p A j :=
  owner_receipt hp j

alias no_double_count_1075 := EnterpriseOwnership.no_double_count
alias resilience_1078 := NetworkResilience.output_mono_demand
alias stationary_878 := StationaryOwnershipEquilibrium.stationary_ownership_equilibrium
alias balanced_growth_879 := BalancedGrowth.positive_balanced_growth
alias growing_funded_880 := GrowingFundedEquilibrium.growing_funded_equilibrium
alias energy_fund_817 := EnergyFundEquilibrium.fund_equilibrium

/-- Composition (fix-brief alias round, PARTIAL integration):
`network_equilibrium` composed with Stage 1075's `no_double_count`
(`no_double_count_1075`), applied in the proof, not merely cited: alongside
the unique gross output and ownership prices, outside owners' share of
cross-held enterprise values equals total operating income. `resilience_1078`,
`stationary_878`, `balanced_growth_879`, `growing_funded_880` and
`energy_fund_817` remain aliases not used in proofs, so this does not join
household saving, factor choice or cross-holdings into one choice theorem;
the stage remains PARTIAL and `π` and `w` remain given. -/
theorem network_equilibrium_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {π : ℝ} (hπ : 0 ≤ π)
    (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j)
    {c : G → ℝ} (hc : ∀ g, 0 ≤ c g)
    {C : G → G → ℝ} {y V : G → ℝ} (hV : ∀ g, V g = mulVec C V g + y g) :
    ((∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
      ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j) ∧
    ∑ j, EnterpriseOwnership.outside C j * V j = ∑ g, y g :=
  ⟨network_equilibrium hA hP hπ hPπ hw hl hc, no_double_count_1075 hV⟩

/-- Witness for `network_equilibrium_composition`: one good with input
coefficient `1 / 2`, `π = 0`, `w = 1`, labour coefficient `1` and final
demand `1`; the cross-holding matrix is also `1 / 2` with gross value `2`
and operating income `1`. Hypotheses checked and the composition applied. -/
theorem network_equilibrium_composition_witness :
    (∀ g j : Fin 1, 0 ≤ (fun _ _ => (1 / 2 : ℝ)) g j) ∧
    Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) ∧
    (0 : ℝ) ≤ 0 ∧
    Productive (fun j g : Fin 1 => (1 + (0 : ℝ)) * (fun _ _ => (1 / 2 : ℝ)) g j) ∧
    (0 : ℝ) ≤ 1 ∧
    (∀ j : Fin 1, 0 ≤ (fun _ => (1 : ℝ)) j) ∧
    (∀ g : Fin 1, 0 ≤ (fun _ => (1 : ℝ)) g) ∧
    (∀ g : Fin 1, (fun _ => (2 : ℝ)) g =
      mulVec (fun _ _ => (1 / 2 : ℝ)) (fun _ => (2 : ℝ)) g + (fun _ => (1 : ℝ)) g) ∧
    (((∃! x : Fin 1 → ℝ, (∀ g, 0 ≤ x g) ∧
        ∀ g, x g = mulVec (fun _ _ => (1 / 2 : ℝ)) x g + (fun _ => (1 : ℝ)) g) ∧
      ∃ p : Fin 1 → ℝ, (∀ j, 0 ≤ p j) ∧
        ∀ j, p j = (1 + (0 : ℝ)) * vecMul p (fun _ _ => (1 / 2 : ℝ)) j +
          1 * (fun _ => (1 : ℝ)) j) ∧
    ∑ j : Fin 1, EnterpriseOwnership.outside (fun _ _ => (1 / 2 : ℝ)) j *
        (fun _ => (2 : ℝ)) j = ∑ g : Fin 1, (fun _ => (1 : ℝ)) g) := by
  have hP : Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) :=
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp only [mulVec, Fin.sum_univ_one]
      norm_num⟩
  have hPπ : Productive
      (fun j g : Fin 1 => (1 + (0 : ℝ)) * (fun _ _ => (1 / 2 : ℝ)) g j) :=
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp only [mulVec, Fin.sum_univ_one]
      norm_num⟩
  refine ⟨fun _ _ => by norm_num, hP, by norm_num, hPπ, by norm_num,
    fun _ => by norm_num, fun _ => by norm_num,
    fun g => by norm_num [mulVec, Fin.sum_univ_one], ?_⟩
  exact network_equilibrium_composition (A := fun _ _ => (1 / 2 : ℝ)) (π := 0)
    (w := 1) (l := fun _ => (1 : ℝ)) (c := fun _ => (1 : ℝ))
    (C := fun _ _ => (1 / 2 : ℝ)) (y := fun _ => (1 : ℝ)) (V := fun _ => (2 : ℝ))
    (fun _ _ => by norm_num) hP (by norm_num)
    hPπ (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun g => by norm_num [mulVec, Fin.sum_univ_one])

/-- NEGATIVE for `network_equilibrium_composition`: dropping the named
hypothesis `hPπ` (`Productive (fun j g => (1 + π) * A g j)`) breaks the
ownership-price conclusion in the same one-good model: with coefficient
`1 / 2` and `π = 1` the marked-up matrix has coefficient `1` and is not
productive, and with `w = 1`, `l = 1` a price would have to equal itself
plus one. The remaining hypotheses, including the cross-holding identity
hypothesis, are retained. -/
theorem network_equilibrium_composition_NEGATIVE :
    (∀ g j : Fin 1, 0 ≤ (fun _ _ => (1 / 2 : ℝ)) g j) ∧
    Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) ∧
    (0 : ℝ) ≤ 1 ∧
    ¬ Productive (fun j g : Fin 1 => (1 + (1 : ℝ)) * (fun _ _ => (1 / 2 : ℝ)) g j) ∧
    (0 : ℝ) ≤ 1 ∧
    (∀ j : Fin 1, 0 ≤ (fun _ => (1 : ℝ)) j) ∧
    (∀ g : Fin 1, 0 ≤ (fun _ => (1 : ℝ)) g) ∧
    (∀ g : Fin 1, (fun _ => (2 : ℝ)) g =
      mulVec (fun _ _ => (1 / 2 : ℝ)) (fun _ => (2 : ℝ)) g + (fun _ => (1 : ℝ)) g) ∧
    ¬ ∃ p : Fin 1 → ℝ, (∀ j, 0 ≤ p j) ∧
      ∀ j, p j = (1 + (1 : ℝ)) * vecMul p (fun _ _ => (1 / 2 : ℝ)) j +
        1 * (fun _ => (1 : ℝ)) j := by
  refine ⟨fun _ _ => by norm_num,
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp only [mulVec, Fin.sum_univ_one]
      norm_num⟩,
    by norm_num, ?_, by norm_num, fun _ => by norm_num,
    fun _ => by norm_num, fun g => by norm_num [mulVec, Fin.sum_univ_one], ?_⟩
  · rintro ⟨xb, -, hlt⟩
    have h : xb 0 < xb 0 := by
      simpa [mulVec, Fin.sum_univ_one] using hlt 0
    exact lt_irrefl _ h
  · rintro ⟨p, -, hp⟩
    have h := hp 0
    simp [vecMul, Fin.sum_univ_one] at h
    linarith

end IntegratedNetwork

#print axioms IntegratedNetwork.network_equilibrium
#print axioms IntegratedNetwork.income_identity
#print axioms IntegratedNetwork.owners_get_residual
#print axioms IntegratedNetwork.no_double_count_1075
#print axioms IntegratedNetwork.resilience_1078
#print axioms IntegratedNetwork.stationary_878
#print axioms IntegratedNetwork.balanced_growth_879
#print axioms IntegratedNetwork.growing_funded_880
#print axioms IntegratedNetwork.energy_fund_817
#print axioms IntegratedNetwork.network_equilibrium_composition
#print axioms IntegratedNetwork.network_equilibrium_composition_witness
#print axioms IntegratedNetwork.network_equilibrium_composition_NEGATIVE
