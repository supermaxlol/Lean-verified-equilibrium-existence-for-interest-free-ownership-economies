# Stage 556: FailurePricing

File: [`formal/FailurePricing.lean`](../../formal/FailurePricing.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

An equilibrium that prices project failure.

Stage 552 adds failure states to the accounts but leaves open an equilibrium in which holdings price failure. Here is
the simplest such economy. A project pays `X > 0` on success (probability `π`) and nothing on failure. Households with
log utility and total wealth `W` hold shares `a` at price `q` and keep the rest as cash (no interest: cash pays one in
both states). Final wealth is `W − q a + a X` on success and `W − q a` on failure.

(i) `demand_optimal`: for `0 < q < π X`, the holding `a* = W (π X − q) / (q (X − q))` maximises expected log wealth over
    all holdings that keep wealth positive in both states.
(ii) `clearing_exists`: some price `q ∈ (0, π X)` makes `a* = 1` (one share outstanding).
(iii) `discount`: at that price `q < π X`: the share sells below its expected payoff, by a margin that comes from the
      failure risk borne by owners, not from any interest rate.
(iv) `pi_raises_demand`: at a given price, demand rises with the success probability.

Status: PROVED for one project, two outcomes, log utility, a representative household. Several projects and CRRA are not covered
(disagreeing households: stage 562 `BeliefAggregation`; price rising with `π`: stage 558 `PriceMonotone`); embedding this into stage 524 remains OPEN.

Witness/NEGATIVE backfill: `discount_witness` applies `discount`/`demand_optimal` at success probability `1 / 2`, wealth `2`, payoff `4`. `discount_NEGATIVE` drops positive wealth (`hW`): wealth `0` gives identically zero demand, so no clearing price. Label unchanged: PROVED for one project, log utility, representative household; embedding into stage 524 OPEN.
