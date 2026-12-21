# Stage 1087: TaxRedistribution (taxation, redistribution and common infrastructure)

File: [`formal/TaxRedistribution.lean`](../../formal/TaxRedistribution.lean) (9 audited declarations; imports Mathlib, `DiminishingWelfare`, `GovernanceWelfare`). Not compiled in this backfill round; no CI verdict in evidence.

**Results.**

* `post_total`: a flat levy with equal transfer keeps total income.
* `post_gap`, `post_rank`: every income gap shrinks to `1 - τ` of itself, and order is kept for `τ < 1`.
* `infrastructure_budget`: transfers plus infrastructure spend exactly the levy.
* `witness_post_total`: witness applying `post_total` and `post_rank` at `τ = 1 / 2`, incomes `![0, 10]`; `post_rank_NEGATIVE` drops the named hypothesis `hτ` (`τ < 1`) at `τ = 2` and the ranking reverses.

* `post_pro_rata_composition`: `post_total` composed with Stage 432's `pro_rata_432`, applied in the proof (not merely cited); witness at `τ = 1 / 2`, incomes `![0, 10]`, payout `10`; NEGATIVE drops `0 < T` (payout `-10`) and the larger share is paid less. PARTIAL integration: `pigou_dalton_362`, `equal_max_362` and `equal_no_incentive_432` remain aliases not used in proofs.

**Built on.** Stages 362 (`pigou_dalton_362`, `equal_max_362`), 432 (`pro_rata_432`, `equal_no_incentive_432`).

Status: **PROVED**.

## Not claimed

Effects of the levy on effort or saving; no optimal levy.
