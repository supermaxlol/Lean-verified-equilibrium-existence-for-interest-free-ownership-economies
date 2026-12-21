# Stage 543: CycleEmbed

File: [`formal/CycleEmbed.lean`](../../formal/CycleEmbed.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Stage 524's period payouts as a stage 530 settlement.

Stage 538 leaves open embedding the period accounts (deposit, release, spend, settle; wind-down) into stage 524.
This stage does the accounting part for the settle step.

(i) `shares_sum`, `shares_nonneg`: final incomes `F > 0` give ownership shares `F i / ∑ F` summing to one.
(ii) `settle_delivers`: settling with these shares and revenue `∑ F − f` (the firm's cash `f` topped up to the total
     paid) gives each household exactly its final income.
(iii) `xsettle_delivers`: for any period equilibrium of stage 524 and any state, settling with shares in proportion to
      `xfinal` delivers `xfinal` to every household.
(iv) `xperiod_total`: the full period (deposit, release, spend, settle) then raises the account total by exactly
     `∑ xfinal − f`, where `f` is the firm's cash after spending.

Status: PROVED as accounting. The shares here are read off stage 524's outcome, not chosen ex ante; the
wind-down branch is not embedded, because stage 524 has no failing projects. Stage 552 (`FailureBranch`) adds failure states to
the accounts; an equilibrium that prices failure remains OPEN.

Witness/NEGATIVE backfill: `settle_delivers_witness` applies `settle_delivers` to final incomes `![1, 3]` with household cash `10, 20` and firm cash `1`, giving `11` and `23`. `settle_delivers_NEGATIVE` drops `hF` (`0 < ∑ F`): incomes `![1, -1]` sum to zero, all shares are `0`, and household 0 stays at `10`, not `11`. Label unchanged: PROVED as accounting only; shares are still read off the outcome, wind-down/failure pricing remains OPEN.
