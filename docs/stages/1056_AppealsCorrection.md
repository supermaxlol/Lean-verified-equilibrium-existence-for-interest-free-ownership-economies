# Stage 1056: AppealsCorrection (disputes, appeals and correction)

File: [`formal/AppealsCorrection.lean`](../../formal/AppealsCorrection.lean) (7 audited declarations; imports Mathlib, `DisputeAudit`, `DisputeFinality`, `FormedDispute`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

A first decision wrong with probability `e₁`; appeals correct errors except with probability `e₂`.

**Results.**

* `appeal_helps`: one appeal leaves error `e₁ e₂ ≤ e₁`.
* `rounds_error`, `rounds_vanish`: `k` rounds leave `e₁ e₂^k`, which goes to zero.

**Built on.** Stage 413 (`dispute_conservation_413`, `no_pay_disputed_413`), Stage 1068 (`reversed_unpaid_1068`), Stage 793 (`funded_dispute_793`).

Status: **PROVED**.

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

That appeals are always brought. Appeal costs and delays.
