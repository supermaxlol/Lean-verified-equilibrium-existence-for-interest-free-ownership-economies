# Stage 1087: TaxRedistribution (taxation, redistribution and common infrastructure)

File: [`formal/TaxRedistribution.lean`](../../formal/TaxRedistribution.lean) (4 audited declarations; imports Mathlib, `DiminishingWelfare`, `GovernanceWelfare`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `post_total`: a flat levy with equal transfer keeps total income.
* `post_gap`, `post_rank`: every income gap shrinks to `1 - τ` of itself, and order is kept for `τ < 1`.
* `infrastructure_budget`: transfers plus infrastructure spend exactly the levy.

**Built on.** Stages 362 (`pigou_dalton_362`, `equal_max_362`), 432 (`pro_rata_432`, `equal_no_incentive_432`).

Status: **PROVED**.

## Not claimed

Effects of the levy on effort or saving; no optimal levy.
