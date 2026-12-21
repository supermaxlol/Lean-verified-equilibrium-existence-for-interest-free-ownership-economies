# Stage 1068: DisputeFinality (Disputes and finality)

File: [`formal/DisputeFinality.lean`](../../formal/DisputeFinality.lean) (17 audited declarations; imports Mathlib, `DisputeAudit`, `FormedDispute`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Recognised events can be reversed while open, then finalised; only final, unreversed events are paid.

**Results.**

* `inv_step`, `reach_inv`, `run_inv`: paid is inside final, final inside recognised, and reversed events are never final.
* `paid_final`, `step_final`, `run_final`: payment needs finality, and finality is never undone.
* `reversed_unpaid`, `reverse_needs_open`: a reversed event is never paid, and only an open event can be reversed.

**Built on.** Stage 413 (`audit_conservation`, `audit_paid_attested`, `audit_paid_upheld`), Stage 793 (`funded_dispute`).

* `paid_final_audit_composition` (fix-brief alias round, PARTIAL integration): `paid_final` composed with Stage 413's `conservation` (`audit_conservation`), applied in the proof. The witness recognises, finalises and pays event `1` beside a one-claim audit pool with funds `5`; the NEGATIVE drops the named hypothesis `hs` (`Reach`): a record merely listing event `1` as paid satisfies neither admission nor finality, although the audit pool is reachable. `audit_paid_attested`, `audit_paid_upheld` and `funded_dispute` remain aliases not used in proofs, so integration is PARTIAL. The audited count also corrects the earlier undercount (14 declarations were already audited before this round).

Status: the formal header states no PROVED/PARTIAL label (that rulings are
correct, appeals beyond one challenge, and reversal after payment not
claimed; the composition is labelled PARTIAL integration in-file). Label
mismatch flagged: this note previously said **PROVED**, which has no
counterpart in the formal header; no label is upgraded or asserted beyond
the header. Witness and NEGATIVE were already in-file (`witness_paid_final`,
applying `paid_final` by name to the recognise/finalise/pay run for event
`1`, and `paid_final_NEGATIVE`, dropping the named hypothesis `Reach`; also
the `paid_final_audit_composition` witness/NEGATIVE pair), so this round
changed only this note (label alignment; count verified 17).

## Not claimed

That disputes are resolved correctly.
