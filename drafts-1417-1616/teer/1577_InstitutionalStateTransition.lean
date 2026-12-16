/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MarkovGovernance

/-!
# InstitutionalStateTransition (Stage 1577)

TEER roadmap 1517--1616, Stage 1577: `InstitutionalStateTransition`. Separate draft mirror, not integrated into the formal library. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `MarkovGovernance.stationary_value_exists_unique` (imported from `MarkovGovernance`): it is existence and uniqueness of the stationary governance value at discount below one. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: constant payoff `2`, discount `1 / 2`, value `4`.

**NEGATIVE.** `unit_discount_NEGATIVE` is a same-model hypothesis-drop counterexample: discount `1` gives `V = 2 + V`, with no fixed point.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `unit_discount_NEGATIVE` above. Composition: the `headline` proof applies `MarkovGovernance.stationary_value_exists_unique`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `unit_discount_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `InstitutionalMargins`, `weakestInstitutionalMargin`, `weakest_le_rule`, `weakest_le_legitimacy`, `weakest_pos_of_all_pos`; replaced `zero_legitimacy_NEGATIVE` with `unit_discount_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `MarkovGovernance.stationary_value_exists_unique` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `MarkovGovernance`: `MarkovGovernance.stationary_value_exists_unique`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving the institutional transition and adoption probabilities from primitives.

**Not claimed.** No new proof of `MarkovGovernance.stationary_value_exists_unique`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace InstitutionalStateTransition

/-- Headline bridge/interface corollary: applies
`MarkovGovernance.stationary_value_exists_unique` to the same objects. -/
theorem headline {G : Type*} {I : Type*} [inst : Fintype G] [inst2 : Fintype I] (prop : G → G) (pay : G → I → ℝ) {β : ℝ} {p : G → ℝ} (h1 : 0 ≤ β) (h2 : β < 1) (h3 : (∀ (c : G), p c ∈ Set.Icc 0 1)) :
    ∃ V, V = MarkovGovernance.valueOp prop pay β p V ∧ ∀ (W : G → I → ℝ), W = MarkovGovernance.valueOp prop pay β p W → W = V := by
  obtain ⟨V, hV, huniq, _htend⟩ := @MarkovGovernance.stationary_value_exists_unique G I inst inst2 prop pay β h1 h2 p h3
  exact ⟨V, hV, huniq⟩
/-- NEGATIVE (hypothesis drop): at discount factor `1`, with
constant payoff `2`, the value equation reads `V = 2 + V` and has
no solution, so existence of a unique fixed point fails. The
adoption probability `1 / 2` still lies in the unit interval. -/
theorem unit_discount_NEGATIVE :
    ¬ (1 : ℝ) < 1 ∧
      ¬ ∃ V : Fin 1 → Fin 1 → ℝ,
          V = MarkovGovernance.valueOp id (fun _ _ => (2 : ℝ)) 1
              (fun _ => (1 : ℝ) / 2) V ∧
            ∀ W : Fin 1 → Fin 1 → ℝ,
              W = MarkovGovernance.valueOp id (fun _ _ => (2 : ℝ)) 1
                  (fun _ => (1 : ℝ) / 2) W → W = V := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨V, hV, -⟩
  have h00 := congrFun (congrFun hV 0) 0
  simp only [MarkovGovernance.valueOp, id_eq] at h00
  linarith

/-- Non-vacuity witness: one constitution, one holder, identity
proposal, constant payoff `2`, discount `1 / 2`, adoption
probability `1 / 2`. `headline` gives the unique fixed point and
its value is `4`. -/
theorem witness_concrete :
    ∃ V : Fin 1 → Fin 1 → ℝ,
      V = MarkovGovernance.valueOp id (fun _ _ => (2 : ℝ)) (1 / 2)
          (fun _ => (1 : ℝ) / 2) V ∧
        (∀ W : Fin 1 → Fin 1 → ℝ,
          W = MarkovGovernance.valueOp id (fun _ _ => (2 : ℝ)) (1 / 2)
              (fun _ => (1 : ℝ) / 2) W → W = V) ∧
        V 0 0 = 4 := by
  obtain ⟨V, hV, huniq⟩ := headline (G := Fin 1) (I := Fin 1)
    id (fun _ _ => (2 : ℝ)) (β := 1 / 2) (p := fun _ => (1 : ℝ) / 2)
    (by norm_num) (by norm_num)
    (fun c => ⟨by norm_num, by norm_num⟩)
  have h00 := congrFun (congrFun hV 0) 0
  simp only [MarkovGovernance.valueOp, id_eq] at h00
  exact ⟨V, hV, huniq, by linarith⟩

end InstitutionalStateTransition

#print axioms InstitutionalStateTransition.headline
#print axioms InstitutionalStateTransition.unit_discount_NEGATIVE
#print axioms InstitutionalStateTransition.witness_concrete
