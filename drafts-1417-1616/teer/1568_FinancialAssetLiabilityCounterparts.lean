/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EnterpriseOwnership

/-!
# FinancialAssetLiabilityCounterparts (Stage 1568)

TEER roadmap 1517--1616, Stage 1568: `FinancialAssetLiabilityCounterparts`. Separate draft mirror, not integrated into the formal library. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `EnterpriseOwnership.no_double_count` (imported from `EnterpriseOwnership`): it reads the no-double-counting equality from operating income to outside holdings. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: one enterprise, share `1 / 2`, income `3`, gross value `6`.

**NEGATIVE.** `value_equation_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: dropping the value equation (gross value `0`) leaves income `3` against outside holdings `0`.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `value_equation_dropped_NEGATIVE` above. Composition: the `headline` proof applies `EnterpriseOwnership.no_double_count`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `value_equation_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `CounterpartSheet`, `netWorth`; replaced `liabilities_exceed_assets_NEGATIVE` with `value_equation_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `EnterpriseOwnership.no_double_count` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `EnterpriseOwnership`: `EnterpriseOwnership.no_double_count`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving cross-holdings and values from the canonical economy; this remains a duplicate bridge.

**Not claimed.** No new proof of `EnterpriseOwnership.no_double_count`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace FinancialAssetLiabilityCounterparts

/-- Headline bridge/interface corollary: applies
`EnterpriseOwnership.no_double_count` to the same objects. -/
theorem headline {G : Type*} [inst : Fintype G] {C : G → G → ℝ} {y V : G → ℝ} (h1 : (∀ (g : G), V g = SelfReproduction.mulVec C V g + y g)) :
    ∑ g, y g = ∑ j, EnterpriseOwnership.outside C j * V j :=
  ((@EnterpriseOwnership.no_double_count G inst C y V h1)).symm
/-- NEGATIVE (hypothesis drop): with one enterprise, cross-holding
share `1 / 2` and operating income `3`, dropping the value equation
by taking gross value `0` makes total operating income `3` while
outside owners hold `0`; the headline equality fails. -/
theorem value_equation_dropped_NEGATIVE :
    (¬ ∀ g : Fin 1, (fun _ : Fin 1 => (0 : ℝ)) g =
        SelfReproduction.mulVec (fun _ _ : Fin 1 => (1 : ℝ) / 2)
          (fun _ : Fin 1 => (0 : ℝ)) g + (fun _ : Fin 1 => (3 : ℝ)) g) ∧
      ¬ (∑ g : Fin 1, (fun _ : Fin 1 => (3 : ℝ)) g =
        ∑ j : Fin 1,
          EnterpriseOwnership.outside (fun _ _ : Fin 1 => (1 : ℝ) / 2) j
            * (fun _ : Fin 1 => (0 : ℝ)) j) := by
  constructor
  · intro h
    have h0 := h 0
    simp [SelfReproduction.mulVec] at h0
  · simp [EnterpriseOwnership.outside]

/-- Non-vacuity witness: one enterprise with cross-holding share
`1 / 2`, operating income `3` and gross value `6` satisfies the
value equation; `headline` gives outside holdings equal to total
operating income, both `3`. -/
theorem witness_concrete :
    (∑ g : Fin 1, (fun _ : Fin 1 => (3 : ℝ)) g =
        ∑ j : Fin 1,
          EnterpriseOwnership.outside (fun _ _ : Fin 1 => (1 : ℝ) / 2) j
            * (fun _ : Fin 1 => (6 : ℝ)) j) ∧
      (∑ g : Fin 1, (fun _ : Fin 1 => (3 : ℝ)) g) = 3 := by
  have h := headline (G := Fin 1)
    (C := fun _ _ : Fin 1 => (1 : ℝ) / 2)
    (y := fun _ : Fin 1 => (3 : ℝ)) (V := fun _ : Fin 1 => (6 : ℝ))
    (fun g => by norm_num [SelfReproduction.mulVec])
  exact ⟨h, by simp⟩

end FinancialAssetLiabilityCounterparts

#print axioms FinancialAssetLiabilityCounterparts.headline
#print axioms FinancialAssetLiabilityCounterparts.value_equation_dropped_NEGATIVE
#print axioms FinancialAssetLiabilityCounterparts.witness_concrete
