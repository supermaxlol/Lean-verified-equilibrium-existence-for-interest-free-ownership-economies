/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution

/-!
# ProductiveIncomeEntitlement (Stage 1540)

TEER roadmap 1517--1616, Stage 1540: `ProductiveIncomeEntitlement`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `OwnershipDistribution.capital_income_share` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `OwnershipDistribution.capital_income_share`)
* `hle_drop_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace ProductiveIncomeEntitlement

noncomputable section

theorem headline {H : Type*} [Fintype H] (θ : H → ℝ) (π : ℝ)
    (hπ : π ≠ 0) (hθ : ∑ h, θ h = 1) (h : H) (hle : θ h ≤ 1) :
    θ h * π / ∑ k, θ k * π ≤ 1 := by
  rw [OwnershipDistribution.capital_income_share θ π hπ hθ h]
  exact hle

/-- NEGATIVE: same form with `hpi` and `htheta` retained, with
`hle` dropped. Shares `(2, -1)` sum to `1`, the first share is
`2`, and its income share is `2`, not at most `1`. -/
theorem hle_drop_NEGATIVE :
    (1 : ℝ) ≠ 0 ∧ ∑ h : Fin 2, (![2, -1] : Fin 2 → ℝ) h = 1 ∧
      ¬ (![2, -1] : Fin 2 → ℝ) 0 ≤ 1 ∧
      ¬ (![2, -1] : Fin 2 → ℝ) 0 * 1 /
        ∑ k : Fin 2, (![2, -1] : Fin 2 → ℝ) k * 1 ≤ 1 := by
  refine ⟨by norm_num, by norm_num [Fin.sum_univ_two],
    by norm_num [Matrix.cons_val_zero], ?_⟩
  have hsum : ∑ k : Fin 2, (![2, -1] : Fin 2 → ℝ) k * 1 = 1 := by
    norm_num [Fin.sum_univ_two]
  rw [hsum]
  norm_num [Matrix.cons_val_zero]

theorem witness_concrete :
    (3 : ℝ) ≠ 0 ∧ ∑ h : Fin 1, (fun _ => (1 : ℝ)) h = 1 ∧
      (fun _ => (1 : ℝ)) (0 : Fin 1) ≤ 1 ∧
      (fun _ => (1 : ℝ)) (0 : Fin 1) * 3 /
        ∑ k : Fin 1, (fun _ => (1 : ℝ)) k * 3 ≤ 1 := by
  have hπ : (3 : ℝ) ≠ 0 := by norm_num
  have hθ : ∑ h : Fin 1, (fun _ => (1 : ℝ)) h = 1 := by
    norm_num [Fin.sum_univ_one]
  have hle : (fun _ => (1 : ℝ)) (0 : Fin 1) ≤ 1 := by norm_num
  exact ⟨hπ, hθ, hle, headline (fun _ => 1) 3 hπ hθ 0 hle⟩

#print axioms ProductiveIncomeEntitlement.headline
#print axioms ProductiveIncomeEntitlement.hle_drop_NEGATIVE
#print axioms ProductiveIncomeEntitlement.witness_concrete

end

end ProductiveIncomeEntitlement
