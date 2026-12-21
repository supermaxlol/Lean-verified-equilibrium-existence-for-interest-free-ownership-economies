# Stage 538: CycleLifecycle

File: [`formal/CycleLifecycle.lean`](../../formal/CycleLifecycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Escrow and wind-down inside one period's accounts.

Stage 530 has the steps of a period (deposit, release, spend, settle). Stage 529 has the wind-down of a failed firm.
Here a failed project's remaining firm cash is wound down inside stage 530's accounts: outside claims are paid
into the expense bucket `x` (suppliers, workers), and the rest goes to households by ownership share.

(i) `wind_total`: winding down keeps the period total `∑h + ∑e + f + x`.
(ii) `wind_ok`: winding down keeps every balance nonnegative.
(iii) `fail_total`: a period that ends in wind-down keeps the total (no revenue, nothing created or lost).
(iv) `success_total`: a period that ends in settlement raises the total by exactly the revenue (stage 530).
(v) `owners_last`: in a wind-down where assets fall short of claims, households receive nothing back.

Status: PROVED at the level of the period accounts. Stage 543 (`CycleEmbed`) embeds the settle step into stage
524's equilibrium; the wind-down branch needs project failure in stage 524 and remains OPEN.

Four tests: `wind_total_witness` constructs claims `3, 4`, owner shares `1/4, 3/4`, household cash `1, 2` and firm cash `10`, then applies `wind_total`. `wind_total_NEGATIVE` drops the named hypothesis `hσ` (shares sum to one): with both shares `1` the wind-down total rises from `14` to `17`. Composition: passes — `wind_total` uses stage 529's `Restructuring.paid_sum` inside stage 530's accounts. Hollow: total conservation is derived from the payout identity, not supplied.
