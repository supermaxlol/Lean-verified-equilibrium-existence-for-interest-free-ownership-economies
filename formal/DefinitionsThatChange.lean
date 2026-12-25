/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ThresholdRevision1858

/-!
# Definitions that change: relabelling is not a material change

Reconciliation against main `49bf9c62`: definitions changing is
already on main in classifier and rule-version form. Stage 1856
separates genuine change, standards change, prior-decision effects
and measurement change; Stage 1857 models classifier drift; Stage
1858 models dated threshold revision with immediate and grandfathered
transition policies; Stage 1848 preserves rule versions append-only;
Stage 1849 gives an authorised amendment procedure with normative
legitimacy OPEN. Item 40 was also reported in progress elsewhere, so
this module does not restate those results.

The missing remainder stated here is the ROIE join in one place: a
definition change can flip the institutional classification of
unchanged material data, grandfathering and immediate application
separate exactly there, and the four validities -- material,
epistemic, institutional, normative -- are separate coordinates, so
an institutional flip determines neither the material facts nor
normative legitimacy. Definitions are neither mirrors nor commands:
changing the definition does not change the data, and the data alone
does not fix which definition governs.

Exact reuse, applied in proofs:
`InstitutionalAccessControl.revision_after_effective`,
`witness_1858` and `four_sources_separated`.

**Status: PARTIAL.** One threshold definition over supplied data.
Who may revise a definition, whether a revision is legitimate, and
how material consequences feed back into later definitions beyond
Stages 1854-1855 remain OPEN.
-/

namespace DefinitionsThatChange

open InstitutionalAccessControl

/-- The four ROIE validities as separate coordinates. No field is
defined from another; institutional recognition is one coordinate
among four, not a verdict on the other three. -/
structure ValidityVector where
  material : Bool
  epistemic : Bool
  institutional : Bool
  normative : Bool

/-- Institutional validity moves alone: same material, epistemic and
normative coordinates, different institutional coordinate. -/
theorem institutional_moves_alone (v : ValidityVector) :
    ∃ v' : ValidityVector,
      v'.material = v.material ∧ v'.epistemic = v.epistemic ∧
      v'.normative = v.normative ∧
      v'.institutional ≠ v.institutional :=
  ⟨{ v with institutional := !v.institutional }, rfl, rfl, rfl, by
    cases h : v.institutional <;> simp [h]⟩

/-- A definition change flips classification without touching the
material data: the same capable data, repayment eight throughout, is
eligible under criteria version 1 and ineligible under the tightened
version 2. The standards moved; the actor did not. -/
theorem definition_change_not_material_change :
    classifyBy repaymentCriteriaV1 capableData =
        Classification.eligible ∧
      classifyBy repaymentCriteriaV2 capableData =
        Classification.ineligible ∧
      capableData.repayment = 8 ∧
      repaymentCriteriaV1 ≠ repaymentCriteriaV2 :=
  ⟨four_sources_separated.2.1, four_sources_separated.2.2.1,
    rfl, by decide⟩

/-- Transition policy decides what a definition change does to
eligibility already earned: grandfathering preserves old-version
eligibility for every revision, value and later date, while
immediate application is exactly the new definition. -/
theorem transition_policy_decides (rev : ThresholdRevision)
    (value : Nat) (t : Time) (h : ¬ t < rev.effectiveAt) :
    (thresholdClassify rev.fromCriteria value =
        Classification.eligible →
      revisedClassify rev TransitionPolicy.grandfathered value t =
        Classification.eligible) ∧
    revisedClassify rev TransitionPolicy.immediate value t =
      thresholdClassify rev.toCriteria value :=
  revision_after_effective rev value t h

/-- Witness: qualification eight under the canonical revision is
eligible before the effective date under either policy, ineligible
after it under immediate application, and eligible after it under
grandfathering. Same value throughout. -/
theorem witness_definition_change :
    revisedClassify canonicalRevision TransitionPolicy.immediate
        farmerData.qualification 10 = Classification.eligible ∧
      revisedClassify canonicalRevision TransitionPolicy.immediate
        farmerData.qualification 20 = Classification.ineligible ∧
      revisedClassify canonicalRevision TransitionPolicy.grandfathered
        farmerData.qualification 20 = Classification.eligible :=
  ⟨witness_1858.1, witness_1858.2.2.1, witness_1858.2.2.2⟩

/-- NEGATIVE: institutional classification does not determine
normative validity. Two validity vectors agree on material,
epistemic and institutional coordinates and differ on the normative
one, so no function of the institutional coordinate alone recovers
legitimacy. Collapsing the four validities destroys exactly the
distinction ROIE requires keeping. -/
theorem institutional_not_determine_normative_NEGATIVE :
    ¬ ∀ v w : ValidityVector,
      v.material = w.material → v.epistemic = w.epistemic →
      v.institutional = w.institutional →
      v.normative = w.normative := by
  intro h
  have h1 := h ⟨true, true, true, true⟩ ⟨true, true, true, false⟩
    rfl rfl rfl
  simp at h1

end DefinitionsThatChange

#print axioms DefinitionsThatChange.definition_change_not_material_change
#print axioms DefinitionsThatChange.witness_definition_change
#print axioms DefinitionsThatChange.institutional_not_determine_normative_NEGATIVE
