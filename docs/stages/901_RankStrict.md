# Stage 901 — RankStrict (strict rank order on the joint path)

Status: PROVED

File: [`formal/RankStrict.lean`](../../formal/RankStrict.lean) (6 audited declarations; imports Mathlib, `RankPreservation`). Status: **not compiled in this backfill evidence; no CI verdict**.

Label check (backfill): the formal header carries no PROVED/PARTIAL/NEGATIVE label, so the note label **PROVED** above is retained unchanged and flagged as a header/note mismatch; it is not upgraded. Witness and NEGATIVE were already in-file (`jointPath_strict_witness`, `patience_strict_NEGATIVE`); no formal edit in this round, count already correct at 6.

Stage 897 showed weak rank order is kept. Here the strict version: a household that starts
strictly richer and is at least as patient stays strictly richer at every date. The grant pulls
shares together but never makes them cross or touch.

* `issue_strictMono`: issuance keeps strict order.
* `patience_strict`: saving keeps strict order when the richer household is at least as patient.
* `jointPath_strict`: strict order holds at every date.

## Not claimed

Anything when the richer household is less patient.

## Batch H audit

Witness: `jointPath_strict_witness` applies the headline at equal patience
one half and shares one quarter and three quarters. NEGATIVE:
`patience_strict_NEGATIVE` drops the patience order hypothesis and the
strict order fails. Composition:
`jointPath_strict_and_weak_composition` applies Stage 897 weak rank order
at the same parameters. Hollow test: the headline is proved in the file,
not a supplied hypothesis or a bundle. Label unchanged: PROVED.
