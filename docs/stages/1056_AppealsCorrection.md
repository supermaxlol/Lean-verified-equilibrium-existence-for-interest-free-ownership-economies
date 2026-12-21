# Stage 1056: AppealsCorrection (disputes, appeals and correction)

File: [`formal/AppealsCorrection.lean`](../../formal/AppealsCorrection.lean) (10 audited declarations; imports Mathlib, `DisputeAudit`, `DisputeFinality`, `FormedDispute`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

A first decision wrong with probability `e₁`; appeals correct errors except with probability `e₂`.

**Results.**

* `appeal_helps`: one appeal leaves error `e₁ e₂ ≤ e₁`.
* `rounds_error`, `rounds_vanish`: `k` rounds leave `e₁ e₂^k`, which goes to zero.

**Built on.** Stage 413 (`dispute_conservation_413`, `no_pay_disputed_413`), Stage 1068 (`reversed_unpaid_1068`), Stage 793 (`funded_dispute_793`).

Status: the formal header states no PROVED/PARTIAL label (appeals always being
brought, and appeal costs and delays, not claimed), and the composition is
marked PARTIAL integration in-file. Label mismatch flagged: this note previously
said **PROVED**, which has no counterpart in the formal header; no label is
upgraded or asserted beyond the header. Witness and NEGATIVE were already
in-file (`rounds_conservation_composition_witness`,
`rounds_conservation_composition_NEGATIVE`), so this round changed only this
note (label alignment; count verified 10).

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

That appeals are always brought. Appeal costs and delays.

Alias composition (fix-brief round): `rounds_conservation_composition` applies Stage 413's `dispute_conservation_413` and `rounds_vanish` in one proof, with `rounds_conservation_composition_witness` (one claim of `3` from a pool of `10`, `e₁ = e₂ = 1/2`) and `rounds_conservation_composition_NEGATIVE` (dropping `h2 : e₂ ≤ 1`: `e₂ = 2` doubles the error). `no_pay_disputed_413`, `reversed_unpaid_1068` and `funded_dispute_793` remain aliases not used in proofs. Appeals always being brought, costs and delays remain OPEN.
