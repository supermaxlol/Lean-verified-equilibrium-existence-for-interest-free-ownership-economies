/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ParameterRobustness

/-!
# TEERSensitivityAndRobustness (Stage 1612)

TEER roadmap 1517--1616, Stage 1612: `TEERSensitivityAndRobustness`. Integrated stage. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `teer_sensitivity_and_robustness` is wired directly to the audit-named existing
theorem `ParameterRobustness.output_robust` (imported from `ParameterRobustness`): it applies that theorem to
the same objects and derives the quantified statement, instantiated whole. There is no token cited leg
and no unrelated scalar conjunction.

**Witness and NEGATIVE.** `witness_concrete` is a real same-model headline witness: a one-good zero-input economy where demand moves from one to two inside the robustness bound; the NEGATIVE moves demand to three, outside the bound, so output robustness fails.

**Results.** `teer_sensitivity_and_robustness`, `witness_concrete`, `perturbation_too_large_NEGATIVE`.

**Supplied:** the hypotheses of `ParameterRobustness.output_robust` and the concrete objects in
the witness and NEGATIVE. **Derived:** the headline corollary above.

**Built on.** `ParameterRobustness`: `ParameterRobustness.output_robust`, applied in `teer_sensitivity_and_robustness`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the stage quantities from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `ParameterRobustness.output_robust`, no measured-economy claim,
and no claim that the witness objects are measurements.
-/

namespace TEERSensitivityAndRobustness

/-- Headline bridge/interface corollary: applies `ParameterRobustness.output_robust` to the
same objects and derives the quantified statement, instantiated whole. -/
theorem teer_sensitivity_and_robustness {G : Type*} [inst : Fintype G] {A : G → G → ℝ} (h1 : (∀ (g j : G), 0 ≤ A g j)) (h2 : SelfReproduction.Productive A) :
    ∀ {xb c c' x x' : G → ℝ} {e : ℝ}, (∀ (g : G), |c' g - c g| ≤ e * (xb g - SelfReproduction.mulVec A xb g)) → (∀ (g : G), x g = SelfReproduction.mulVec A x g + c g) → (∀ (g : G), x' g = SelfReproduction.mulVec A x' g + c' g) → ∀ (g : G), |x' g - x g| ≤ e * xb g :=
  (@ParameterRobustness.output_robust G inst A h1 h2)
theorem witness_concrete :
    ∀ g : Unit, |(fun _ => (2 : ℝ)) g - (fun _ => (1 : ℝ)) g| ≤
      1 * (fun _ => (1 : ℝ)) g := by
  exact teer_sensitivity_and_robustness (G := Unit)
    (A := fun _ _ => 0) (fun _ _ => le_rfl)
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp [SelfReproduction.mulVec]⟩
    (xb := fun _ => 1) (c := fun _ => 1) (c' := fun _ => 2)
    (x := fun _ => 1) (x' := fun _ => 2) (e := 1)
    (fun g => by norm_num [SelfReproduction.mulVec])
    (fun g => by simp [SelfReproduction.mulVec])
    (fun g => by simp [SelfReproduction.mulVec])
/-- NEGATIVE: demand moving from one to three exceeds the
robustness bound at the same zero-input economy, so the
output bound fails. -/
theorem perturbation_too_large_NEGATIVE :
    (∀ g : Unit, (fun _ => (1 : ℝ)) g =
        SelfReproduction.mulVec (fun _ _ => 0) (fun _ => 1) g +
          (fun _ => (1 : ℝ)) g) ∧
      (∀ g : Unit, (fun _ => (3 : ℝ)) g =
        SelfReproduction.mulVec (fun _ _ => 0) (fun _ => 3) g +
          (fun _ => (3 : ℝ)) g) ∧
      ¬ ∀ g : Unit, |(fun _ => (3 : ℝ)) g - (fun _ => (1 : ℝ)) g| ≤
        1 * (fun _ => (1 : ℝ)) g := by
  refine ⟨fun g => by simp [SelfReproduction.mulVec],
    fun g => by simp [SelfReproduction.mulVec], fun h => ?_⟩
  have h' := h ()
  norm_num at h'

end TEERSensitivityAndRobustness

#print axioms TEERSensitivityAndRobustness.teer_sensitivity_and_robustness
#print axioms TEERSensitivityAndRobustness.witness_concrete
#print axioms TEERSensitivityAndRobustness.perturbation_too_large_NEGATIVE
