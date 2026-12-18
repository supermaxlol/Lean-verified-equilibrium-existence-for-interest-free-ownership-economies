/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ContestabilityKernel

/-!
# Recognition error and contestation (Stage 1550, alias re-export)

TEER roadmap 1517--1616, Milestone 34 (1547--1556), events,
recognition and contractual claims, Stage 1550:
`RecognitionErrorAndContestation`.

Deprecation (connect round): this module formerly restated the
Stage 1477 `ContestabilityKernel` definitions `contestedError`
and `contestGain` verbatim under a second namespace (registry
`CON-2` twice, same function proved by
`ConnectDuplicates.Contestability.contestedError_eq`). Both
modules had zero importers in `formal/`, so the duplicate copy
is deleted: the definitions below are abbreviations of the
Stage 1477 canonical definitions and every theorem is proved
from, or is, the Stage 1477 theorem. No statement changed: the
names, signatures and conclusions are exactly as before, and
`ContestabilityIdentification` is the regression test that the
alias has not drifted.

**Results** (unchanged names and statements).

* `contestedError` (alias of `ContestabilityKernel.contestedError`)
* `contestGain` (alias of `ContestabilityKernel.contestGain`)
* `contested_le_error`
* `contest_gain_nonneg`
* `ineffective_contestation_NEGATIVE`
* `headline` (proof uses `AppealsCorrection.appeal_helps`
  through Stage 1477)
* `witness_concrete`

**Supplied:** the initial recognition error, the contestation
factor, and the appeal quantities in the headline.
**Derived:** contested error, contest gain, the shrinkage
bound, and the NEGATIVE.

**Status: PARTIAL.** The stated layer above is complete as
stated. Not yet joined: the full canonical TEER state and
transition, derivation of the supplied quantities from earlier
TEER stages, empirical measurement, and integration with
neighbouring stages. Counts unchanged 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL; no label upgraded.

**Not claimed.** No claim that contestation is costless,
available to all parties, or always reduces error. Witness
numbers are stated numbers, not measurements.
-/

namespace RecognitionErrorAndContestation

noncomputable section

/-- Alias of the canonical Stage 1477 definition; the former
duplicate copy is deleted. -/
abbrev contestedError (errorValue factor : ℝ) : ℝ :=
  ContestabilityKernel.contestedError errorValue factor

/-- Alias of the canonical Stage 1477 definition. -/
abbrev contestGain (errorValue factor : ℝ) : ℝ :=
  ContestabilityKernel.contestGain errorValue factor

theorem contested_le_error (errorValue factor : ℝ)
    (h1 : 0 ≤ errorValue) (h2 : factor ≤ 1) :
    contestedError errorValue factor ≤ errorValue :=
  ContestabilityKernel.contested_le_error errorValue factor h1 h2

theorem contest_gain_nonneg (errorValue factor : ℝ)
    (h1 : 0 ≤ errorValue) (h2 : factor ≤ 1) :
    0 ≤ contestGain errorValue factor :=
  ContestabilityKernel.contest_gain_nonneg errorValue factor h1 h2

/-- NEGATIVE: a contestation factor of one repairs nothing, and a factor
above one makes the recorded error worse. -/
theorem ineffective_contestation_NEGATIVE :
    contestedError 5 1 = 5 ∧ contestGain 5 1 = 0 ∧
    contestedError 5 2 = 10 ∧ 5 < contestedError 5 2 := by
  show (5 : ℝ) * 1 = 5 ∧ 5 - 5 * 1 = 0 ∧
    (5 : ℝ) * 2 = 10 ∧ 5 < (5 : ℝ) * 2
  norm_num

theorem headline (errorValue factor : ℝ)
    (h1 : 0 ≤ errorValue) (h2 : factor ≤ 1) :
    0 ≤ contestGain errorValue factor :=
  ContestabilityKernel.contest_gain_nonneg errorValue factor h1 h2

theorem witness_concrete :
    0 ≤ contestGain 8 (1 / 2) ∧
    contestedError 8 (1 / 2) = 4 ∧ contestGain 8 (1 / 2) = 4 := by
  refine ⟨headline 8 (1 / 2) (by norm_num) (by norm_num), ?_, ?_⟩
  · show (8 : ℝ) * (1 / 2) = 4; norm_num
  · show (8 : ℝ) - 8 * (1 / 2) = 4; norm_num

#print axioms RecognitionErrorAndContestation.contestedError
#print axioms RecognitionErrorAndContestation.contestGain
#print axioms RecognitionErrorAndContestation.contested_le_error
#print axioms RecognitionErrorAndContestation.contest_gain_nonneg
#print axioms RecognitionErrorAndContestation.ineffective_contestation_NEGATIVE
#print axioms RecognitionErrorAndContestation.headline
#print axioms RecognitionErrorAndContestation.witness_concrete

end

end RecognitionErrorAndContestation
