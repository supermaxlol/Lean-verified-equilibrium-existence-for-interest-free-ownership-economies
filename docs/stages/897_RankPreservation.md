# Stage 897 — RankPreservation (the joint path keeps rank order)

Status: PROVED

File: [`formal/RankPreservation.lean`](../../formal/RankPreservation.lean) (5 audited declarations; imports Mathlib, `GrantSaving`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 893 settled equal patience. With unequal patience and three or more households,
uniqueness is still open. Here is one thing that does hold for any number of households with any
patience weights.

* `issue_mono`: issuance keeps the order of shares.
* `patience_mono`: if household `j` is at least as patient and at least as rich as `i`, saving
  keeps `j` ahead.
* `jointPath_rank`: then `j` stays at least as rich as `i` at every date.
* `jointPath_tie`: two households with equal patience and equal starting shares stay equal forever.

## Not claimed

Any statement when the richer household is less patient; uniqueness of the resting point with unequal patience.

## Batch H 600 to 899

rank_witness_composition applies jointPath_rank and jointPath_tie for two households. patience_order_without_simplex_NEGATIVE drops the simplex hypothesis in the same patience-step model.
