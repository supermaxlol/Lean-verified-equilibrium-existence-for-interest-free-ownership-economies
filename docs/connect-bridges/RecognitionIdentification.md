# Connect bridge RecognitionIdentification

Author: Shehzad Ahmed
Status: PARTIAL (identification/separation bridge only).
Counts unchanged 0 / 2 / 10. Not a numbered stage.

## Semantic specification

Registry `ELI-2` / `ESC-1`. Recognition existed as three
uncomposed objects: `EvidenceAdmission.Admits` (Stage 1062,
authorised quorum plus filing window),
`RecognitionTransitions.Step`/`Reach` (Stage 1063,
append-only record parameterised by an abstract admission
predicate) and `EscPrimitives.Fires` (Stage 1060,
recognised id plus trigger kind). Instantiating the
abstract predicate with Stage 1062 admission composes them
into one system at three layers: an admitted event is
recognisable in one step, every recorded id was admitted
under the Stage 1062 rule (Stage 1063 `reach_admitted`
composed), and a recorded id of trigger kind fires its
contract. Recognition is institutional validity only; it
does not establish material truth.

## Supplied vs derived

Supplied: attester set, quorum, filing window, trigger
kinds. Derived: the composition and provenance statements.

## Witness and NEGATIVE

Witness `witness_concrete`. NEGATIVEs:
`admits_not_truth_NEGATIVE` (admission does not establish
truth), `step_not_admits_NEGATIVE`,
`admits_not_recorded_NEGATIVE` (no liveness: admission
alone does not record).

## Not claimed

That `ForwardFormation.FormationAdmits` is this predicate (different
object, same name; rename proposed, not executed), or any
liveness, truth or material-validity claim.
