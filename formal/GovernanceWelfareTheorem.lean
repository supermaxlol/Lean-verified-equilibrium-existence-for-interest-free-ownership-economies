/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ControlRights
import UnilateralControl
import Inheritance
import GovernanceComparison
import TaxRedistribution
import CaptureConcentration

/-!
# Ownership, control, governance and welfare (Stage 1089)

One statement that joins the governance results of Stages 1080-1088.

* `governance_welfare`: under its stated rules,
  1. a controller with a positive cash-flow share and no private benefit acts exactly when value
     rises (Stage 1080);
  2. with a vote cap below the quota, no member controls alone (Stage 1084);
  3. an estate levy `τ > 0` shared equally moves every share toward `1 / N` (Stage 1086);
  4. a mixed payout rule pays exactly `T` and gives every holder at least `μ T / N` (Stage 1088);
  5. a flat levy with equal transfer keeps total income and shrinks every gap (Stage 1087).
* `capture_without_rules` (NEGATIVE): a holder above the quota controls alone, and a controller
  whose private benefit exceeds its share of the loss destroys value (Stages 1080, 1084).

**Status: PARTIAL for the roadmap goal.** The parts are proved; they are joined by conjunction.
No theorem here derives these rules as the choice of the households who live under them, or
ranks whole governance systems by welfare.

**Built on.** Stages 1080-1088 and, through them, 359, 362, 432, 481, 496, 755, 781, 806, 863,
903, 904, 956.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace GovernanceWelfareTheorem

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem governance_welfare {s dV : ℝ} (hs : 0 < s)
    {w : ι → ℝ} {q κ : ℝ} (hκ : κ ≤ q * VotingPower.weight (UnilateralControl.capped w κ) Finset.univ)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (N x0 : ℝ)
    {μ T : ℝ} (hμ : μ ≤ 1) (hT : 0 ≤ T) {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx : ∑ i, x i = 1)
    (τ' : ℝ) (y : ι → ℝ) :
    (0 < ControlRights.gain s dV 0 ↔ 0 < dV) ∧
    (∀ i, ¬ VotingPower.Decisive (UnilateralControl.capped w κ) q {i}) ∧
    Tendsto (Inheritance.levy τ N x0) atTop (𝓝 (1 / N)) ∧
    (∑ i, GovernanceComparison.mix μ T x i = T ∧
      ∀ i, μ * T / Fintype.card ι ≤ GovernanceComparison.mix μ T x i) ∧
    (∑ i, TaxRedistribution.post τ' y i = ∑ i, y i ∧
      ∀ i j, TaxRedistribution.post τ' y i - TaxRedistribution.post τ' y j = (1 - τ') * (y i - y j)) :=
  ⟨ControlRights.aligned_iff hs, UnilateralControl.cap_blocks hκ,
    Inheritance.levy_converges hτ0 hτ1 N x0,
    ⟨GovernanceComparison.mix_total hx μ T, GovernanceComparison.mix_floor hμ hT hx0⟩,
    ⟨TaxRedistribution.post_total τ' y, TaxRedistribution.post_gap τ' y⟩⟩

omit [Nonempty ι] in
/-- **NEGATIVE.** -/
theorem capture_without_rules {w : ι → ℝ} {q : ℝ} {i : ι}
    (h : q * VotingPower.weight w Finset.univ < w i) {s dV b : ℝ} (hb : s * (-dV) < b) :
    VotingPower.Decisive w q {i} ∧ 0 < ControlRights.gain s dV b :=
  ⟨UnilateralControl.cap_dictator_contrast h, ControlRights.wedge_destroys hb⟩

/-- Witness (Stage 1089): `governance_welfare` applied by name at `s = dV = 1`,
weights constantly `1` on `Fin 2`, quota `q = 0`, cap `κ = 0`, estate levy
`τ = 1 / 2` with `N = 2`, `x0 = 0`, mixed payout `μ = 1 / 2`, `T = 10`, shares
constantly `1 / 2`, flat levy `τ' = 1 / 2` and incomes `![0, 10]`; every
hypothesis is checked at these parameters. -/
theorem witness_governance_welfare :
    (0 < ControlRights.gain 1 1 0 ↔ 0 < (1 : ℝ)) ∧
    (∀ i : Fin 2, ¬ VotingPower.Decisive
      (UnilateralControl.capped (fun _ : Fin 2 => (1 : ℝ)) 0) 0 {i}) ∧
    Tendsto (Inheritance.levy (1 / 2) 2 0) atTop (𝓝 (1 / 2)) ∧
    ((∑ i, GovernanceComparison.mix (1 / 2) 10 (fun _ : Fin 2 => (1 / 2 : ℝ)) i) = 10 ∧
      ∀ i : Fin 2, (1 / 2) * 10 / Fintype.card (Fin 2) ≤
        GovernanceComparison.mix (1 / 2) 10 (fun _ : Fin 2 => (1 / 2 : ℝ)) i) ∧
    ((∑ i, TaxRedistribution.post (1 / 2) ![(0 : ℝ), 10] i) =
        ∑ i, ![(0 : ℝ), 10] i ∧
      ∀ i j : Fin 2, TaxRedistribution.post (1 / 2) ![(0 : ℝ), 10] i -
          TaxRedistribution.post (1 / 2) ![(0 : ℝ), 10] j =
        (1 - 1 / 2) * (![(0 : ℝ), 10] i - ![(0 : ℝ), 10] j)) :=
  @governance_welfare (Fin 2) _ _ 1 1 (by norm_num) (fun _ : Fin 2 => (1 : ℝ)) 0 0
    (by simp) (1 / 2) (by norm_num) (by norm_num) 2 0 (1 / 2) 10 (by norm_num)
    (by norm_num) (fun _ : Fin 2 => (1 / 2 : ℝ)) (by intro i; norm_num)
    (by norm_num [Fin.sum_univ_two]) (1 / 2) ![(0 : ℝ), 10]

/-- NEGATIVE (Stage 1089): dropping the single named hypothesis `hx`
(shares sum to one) in the same model breaks the mixed-payout conjunct of
`governance_welfare`: with shares constantly `1` (still non-negative, so
`hx0` holds) and the same `μ = 1 / 2`, `T = 10`, the mix pays `15`, not `10`. -/
theorem governance_welfare_NEGATIVE :
    (∀ i : Fin 2, 0 ≤ (fun _ : Fin 2 => (1 : ℝ)) i) ∧
      ¬ (∑ i, GovernanceComparison.mix (1 / 2) 10 (fun _ : Fin 2 => (1 : ℝ)) i) = 10 :=
  ⟨fun _ => by norm_num, by
    norm_num [GovernanceComparison.mix, Fin.sum_univ_two]⟩

end GovernanceWelfareTheorem

#print axioms GovernanceWelfareTheorem.governance_welfare
#print axioms GovernanceWelfareTheorem.capture_without_rules
#print axioms GovernanceWelfareTheorem.witness_governance_welfare
#print axioms GovernanceWelfareTheorem.governance_welfare_NEGATIVE
