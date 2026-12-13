# Stage 1064: RightsObligations (Rights and obligations)

File: [`formal/RightsObligations.lean`](../../formal/RightsObligations.lean) (7 audited declarations; imports Mathlib, `CanonicalState`, `EscPrimitives`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

The obligation book of a set of contracts. What one party owes is what the other is owed.

**Results.**

* `triggered_mono`: more recognition never removes an obligation.
* `book_source`: every entry of the book comes from a contract and a recognised event.
* `total_fiber`, `duty_eq_right`: duties and rights match, party by party.
* `duty_contract`: a contract's total duty is its amount times the number of firings.
* `no_recognition_no_duty`: without recognition no one owes anything.

**Built on.** Stage 409 (`canonical_accounting`).

Status: **PROVED**.

## Not claimed

Netting across parties, or any priority among duties.
