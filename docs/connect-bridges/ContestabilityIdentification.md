# Connect bridge ContestabilityIdentification

Author: Shehzad Ahmed
Status: PARTIAL (identification bridge only). Counts
unchanged 0 / 2 / 10. Not a numbered stage.

## Semantic specification

Registry `CON-2` (appeal error-shrinkage) appeared twice
with the same name and body: `ContestabilityKernel`
(Stage 1477) and `RecognitionErrorAndContestation`
(Stage 1550). The identification theorems prove the same
function, and the connect round executes the deprecation:
Stage 1550 is now an alias re-export of Stage 1477 (see
`DEPRECATION.md`), so these equalities are the regression
test that the alias has not drifted. `CON-3`
(`LedgerContestability.doorTotal`, six-door score) is a
different object: `door_total_not_contest_NEGATIVE` shows
the contest door is not recoverable from the total.

## Supplied vs derived

Supplied: initial error and appeal/contestation factor in
both copies; the factor is not derived from an appeal
process. Derived: the identification and theorem transport
both ways, composing Stage 1477 `contested_le_error` (which
composes `AppealsCorrection.appeal_helps`).

## Witness and NEGATIVE

Witness `witness_concrete` applies the identification at
error 8, factor 1/2. NEGATIVEs: `factor_gt_one_NEGATIVE`
(dropping factor <= 1, shrinkage fails in the single
identified object), `ineffective_both_NEGATIVE`,
`door_total_not_contest_NEGATIVE`.

## Not claimed

That `CON-1` earned floor, `CON-3` door score, `CON-4`
quota or `CON-5` signature are this object; they are five
quantities under one word and remain registry debt.
