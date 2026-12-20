# Stage 1087: TaxRedistribution (taxation, redistribution and common infrastructure)

File: [`formal/TaxRedistribution.lean`](../../formal/TaxRedistribution.lean) (7 audited declarations; imports Mathlib, `DiminishingWelfare`, `GovernanceWelfare`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `post_total`: a flat levy with equal transfer keeps total income.
* `post_gap`, `post_rank`: every income gap shrinks to `1 - τ` of itself, and order is kept for `τ < 1`.
* `infrastructure_budget`: transfers plus infrastructure spend exactly the levy.

* `post_pro_rata_composition`: `post_total` composed with Stage 432's `pro_rata_432`, applied in the proof (not merely cited); witness at `τ = 1 / 2`, incomes `![0, 10]`, payout `10`; NEGATIVE drops `0 < T` (payout `-10`) and the larger share is paid less. PARTIAL integration: `pigou_dalton_362`, `equal_max_362` and `equal_no_incentive_432` remain aliases not used in proofs.

**Built on.** Stages 362 (`pigou_dalton_362`, `equal_max_362`), 432 (`pro_rata_432`, `equal_no_incentive_432`).

Status: **PROVED**.

## Not claimed

Effects of the levy on effort or saving; no optimal levy.
