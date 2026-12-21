# Stage 906 — RankVarying (rank order under a changing issuance rule)

Status: PROVED

File: [`formal/RankVarying.lean`](../../formal/RankVarying.lean) (5 audited declarations; imports Mathlib, `VaryingJoint`, `RankStrict`). Status: **not compiled in this backfill evidence; no CI verdict**.

Label check (backfill): the formal header carries no PROVED/PARTIAL/NEGATIVE label, so the note label **PROVED** above is retained unchanged and flagged as a header/note mismatch; it is not upgraded.

Stages 897 and 901 proved rank order is kept when `λ` is fixed. Here `λ_t` may change every date,
for example by vote.

* `jointPathV_rank`: a household at least as patient and at least as rich stays at least as rich.
* `jointPathV_strict`: if it starts strictly richer, it stays strictly richer.
* `jointPathV_tie`: equal patience and equal start stay equal.

No choice of rules over time can reorder households of equal-or-greater patience.

## Not claimed

Anything when the richer household is less patient.

## Backfill witness and NEGATIVE

`jointPathV_strict_witness` applies `jointPathV_strict` by name at `Fin 2`, `γ = 1`, constant rule `lam = 1`, patience `1 / 2` against `1`, initial shares `2 / 5` against `3 / 5`, at every date. `jointPathV_strict_NEGATIVE` drops the single named hypothesis `hb` (`β i ≤ β j`) in the same model with patience weights swapped, where the order has reversed by date `1`. No existing statement was changed or weakened. Not compiled in this evidence; no CI verdict.
