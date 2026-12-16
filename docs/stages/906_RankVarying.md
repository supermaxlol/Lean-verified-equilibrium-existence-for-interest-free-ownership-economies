# Stage 906 — RankVarying (rank order under a changing issuance rule)

Status: PROVED

File: [`formal/RankVarying.lean`](../../formal/RankVarying.lean) (3 audited declarations; imports Mathlib, `VaryingJoint`, `RankStrict`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stages 897 and 901 proved rank order is kept when `λ` is fixed. Here `λ_t` may change every date,
for example by vote.

* `jointPathV_rank`: a household at least as patient and at least as rich stays at least as rich.
* `jointPathV_strict`: if it starts strictly richer, it stays strictly richer.
* `jointPathV_tie`: equal patience and equal start stay equal.

No choice of rules over time can reorder households of equal-or-greater patience.

## Not claimed

Anything when the richer household is less patient.
