/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ContestabilityKernel
import RecognitionErrorAndContestation
import LedgerContestability

/-!
# Duplicate identification: contestability / appeal error

Status: PARTIAL (identification bridge only; no stage, no label
upgrade, residual counts unchanged 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL).

Registry: `CON-2` (appeal error-shrinkage) appears twice with the
same name and the same body (now a single
definition: Stage 1550 is an alias re-export of Stage 1477, see
below): `ContestabilityKernel.contestedError`
/ `.contestGain` (Stage 1477) and
`RecognitionErrorAndContestation.contestedError` / `.contestGain`
(Stage 1550). This file proves they are the *same function*, so
one copy has been deprecated in favour of the other:
`RecognitionErrorAndContestation` (Stage 1550) now re-exports
the Stage 1477 definitions by abbreviation and proves its
theorems from them, both modules having had zero importers in
`formal/` before this bridge. `CON-3`
(`LedgerContestability.doorTotal`, six-door score) is a
*different* object sharing the word "contest": the NEGATIVE
below shows the contest door is not recoverable from the total,
so no identification `CON-3 = CON-2` is available.

Four tests: (1) witness `witness_concrete` applies the headline
identification at stated numbers; (2) NEGATIVE
`factor_gt_one_NEGATIVE` drops `factor ≤ 1` and the shrinkage
conclusion fails; `door_total_not_contest_NEGATIVE` drops the
other five doors and identification fails; (3) composition:
`contested_le_error_transport` reuses
`ContestabilityKernel.contested_le_error` (which itself composes
`AppealsCorrection.appeal_helps`, Stage 1056) to obtain the
Stage 1550 statement, and vice versa; (4) hollow test: the
headline is an equality between the canonical Stage 1477
function and the Stage 1550 alias, not a supplied field; it is
the regression test that the deprecation alias did not drift.

Not claimed: that the appeal-effect factor is derived from an
appeal process (it is supplied in both copies), that
contestability of the rule itself is modelled, or any
measurement claim for door scores.

**Composition correction.** `AppealsCorrection.appeal_helps` is related and NOT used in the proof in this file. Wording above saying this file composes or joins it should be read that way.
-/

namespace ConnectDuplicates.Contestability

/-- **Identification (CON-2 duplicate pair).** The two
`contestedError` definitions are the same function. -/
theorem contestedError_eq :
    ContestabilityKernel.contestedError
      = RecognitionErrorAndContestation.contestedError := rfl

/-- **Identification.** The two `contestGain` definitions are
the same function. -/
theorem contestGain_eq :
    ContestabilityKernel.contestGain
      = RecognitionErrorAndContestation.contestGain := rfl

/-- Pointwise form, for rewriting at a use site. -/
theorem contestedError_apply (errorValue factor : ℝ) :
    ContestabilityKernel.contestedError errorValue factor
      = RecognitionErrorAndContestation.contestedError
          errorValue factor := rfl

theorem contestGain_apply (errorValue factor : ℝ) :
    ContestabilityKernel.contestGain errorValue factor
      = RecognitionErrorAndContestation.contestGain
          errorValue factor := rfl

/-- Composition / transport: Stage 1477's shrinkage theorem
*is* Stage 1550's, under the identification. Reuses
`ContestabilityKernel.contested_le_error`. -/
theorem contested_le_error_transport (errorValue factor : ℝ)
    (h1 : 0 ≤ errorValue) (h2 : factor ≤ 1) :
    RecognitionErrorAndContestation.contestedError
        errorValue factor ≤ errorValue :=
  ContestabilityKernel.contested_le_error errorValue factor h1 h2

/-- Transport in the other direction, reusing Stage 1550's
`headline`. Deprecating either copy loses no theorem. -/
theorem contest_gain_nonneg_transport (errorValue factor : ℝ)
    (h1 : 0 ≤ errorValue) (h2 : factor ≤ 1) :
    0 ≤ ContestabilityKernel.contestGain errorValue factor :=
  RecognitionErrorAndContestation.headline errorValue factor h1 h2

/-- The ineffective-appeal NEGATIVEs of the two copies also
coincide: factor `1` repairs nothing in both. -/
theorem ineffective_both_NEGATIVE :
    ContestabilityKernel.contestedError 5 1 = 5 ∧
    RecognitionErrorAndContestation.contestedError 5 1 = 5 ∧
    ContestabilityKernel.contestGain 5 1 = 0 ∧
    RecognitionErrorAndContestation.contestGain 5 1 = 0 :=
  ⟨ContestabilityKernel.ineffective_appeal_NEGATIVE.1,
   RecognitionErrorAndContestation.ineffective_contestation_NEGATIVE.1,
   ContestabilityKernel.ineffective_appeal_NEGATIVE.2,
   RecognitionErrorAndContestation.ineffective_contestation_NEGATIVE.2.1⟩

/-- **NEGATIVE (dropped hypothesis).** Without `factor ≤ 1` the
shrinkage conclusion fails in both copies: factor `2` doubles
the recorded error. Identification does not repair this; the
hypothesis is load-bearing in the single identified object. -/
theorem factor_gt_one_NEGATIVE :
    ¬ ContestabilityKernel.contestedError 5 2 ≤ 5 ∧
    ¬ RecognitionErrorAndContestation.contestedError 5 2 ≤ 5 := by
  constructor <;> norm_num [ContestabilityKernel.contestedError,
    RecognitionErrorAndContestation.contestedError]

/-- **NEGATIVE (different same-name object, CON-3 ≠ CON-2).**
The six-door total does not determine its contest door: two
door vectors with the same total have different contest
components. Hence `doorTotal` cannot be identified with, or
used to recover, a contestability quantity, and a fortiori not
with the appeal factor of `CON-2`. -/
theorem door_total_not_contest_NEGATIVE :
    LedgerContestability.doorTotal 1 0 0 0 0 0
      = LedgerContestability.doorTotal 0 0 0 0 0 1 ∧
    (0 : ℝ) ≠ 1 := by
  refine ⟨by norm_num [LedgerContestability.doorTotal], by norm_num⟩

/-- Witness: the identification applied at stated numbers,
composing both modules' concrete witnesses. -/
theorem witness_concrete :
    ContestabilityKernel.contestedError 8 (1 / 2) = 4 ∧
    RecognitionErrorAndContestation.contestedError 8 (1 / 2) = 4 ∧
    ContestabilityKernel.contestGain 8 (1 / 2)
      = RecognitionErrorAndContestation.contestGain 8 (1 / 2) :=
  ⟨ContestabilityKernel.witness_concrete.1,
   RecognitionErrorAndContestation.witness_concrete.2.1,
   contestGain_apply 8 (1 / 2)⟩

#print axioms ConnectDuplicates.Contestability.contestedError_eq
#print axioms ConnectDuplicates.Contestability.contestGain_eq
#print axioms ConnectDuplicates.Contestability.contestedError_apply
#print axioms ConnectDuplicates.Contestability.contestGain_apply
#print axioms ConnectDuplicates.Contestability.contested_le_error_transport
#print axioms ConnectDuplicates.Contestability.contest_gain_nonneg_transport
#print axioms ConnectDuplicates.Contestability.ineffective_both_NEGATIVE
#print axioms ConnectDuplicates.Contestability.factor_gt_one_NEGATIVE
#print axioms ConnectDuplicates.Contestability.door_total_not_contest_NEGATIVE
#print axioms ConnectDuplicates.Contestability.witness_concrete

end ConnectDuplicates.Contestability
