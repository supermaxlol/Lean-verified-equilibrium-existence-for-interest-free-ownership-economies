# Stage 1064: RightsObligations (Rights and obligations)

File: [`formal/RightsObligations.lean`](../../formal/RightsObligations.lean) (11 audited declarations; imports Mathlib, `CanonicalState`, `EscPrimitives`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

The obligation book of a set of contracts. What one party owes is what the other is owed.

**Results.**

* `triggered_mono`: more recognition never removes an obligation.
* `book_source`: every entry of the book comes from a contract and a recognised event.
* `total_fiber`, `duty_eq_right`: duties and rights match, party by party.
* `duty_contract`: a contract's total duty is its amount times the number of firings.
* `no_recognition_no_duty`: without recognition no one owes anything.

**Built on.** Stage 409 (`canonical_accounting`).

Status: the formal header states no PROVED/PARTIAL label (that the contracts
were validly formed, or that obligations are paid, not claimed; the composition
is labelled PARTIAL integration in-file and netting across parties and priority
among duties remain OPEN). Label mismatch flagged: this note previously said
**PROVED**, which has no counterpart in the formal header; no label is upgraded
or asserted beyond the header. Witness and NEGATIVE were already in-file
(`witness_duty_eq_right`, applying `duty_eq_right` by name, and
`triggered_mono_NEGATIVE`, dropping the named hypothesis `hR`, plus
`duty_accounting_composition_witness`), so this round changed only this note
(label alignment; count verified 11).

## Not claimed

Netting across parties, or any priority among duties.

Alias composition (fix-brief round): `duty_accounting_composition` applies Stage 409's `canonical_accounting` and `duty_eq_right` in one proof, with `duty_accounting_composition_witness` (Stage 409 witness state/inputs, two-obligation book); the stage witness and NEGATIVE are the pre-existing `witness_duty_eq_right` and `triggered_mono_NEGATIVE` (dropping `hR`). No alias remains unused. Netting and priority among duties remain OPEN. Declaration count now includes those two earlier declarations.
