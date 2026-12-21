# Stage 551: StatePrices

File: [`formal/StatePrices.lean`](../../formal/StatePrices.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 7 clean audits, no sorryAx; 3 linter warnings, not errors).

Label: **proved**, under the assumptions below.

Where stage 544's state prices come from.

Stage 544 assumes firm-share prices of the form `q j = ∑ s, p s * R s j` with `p > 0`. Here, with as many firms as
states and linearly independent payoffs (`R` invertible), this form is derived.

(i) `arrow_pay`: for each state `s` there is a portfolio of firm shares paying one in `s` and nothing elsewhere.
(ii) `prices_rep`: `p := q R⁻¹` (the cost of these portfolios) satisfies `q j = ∑ s, p s R s j`, for any prices `q`.
(iii) `prices_pos`: if no portfolio with a nonnegative, somewhere positive payoff is free or better (no arbitrage),
      every `p s` is positive.
(iv) `optimum_no_arb`: if some household with strictly increasing preferences is at an optimum at prices `q` (as in
     any equilibrium of stage 522), there is no arbitrage.
(v) `state_prices`: so at such prices, positive state prices exist and stage 544 applies.

Status: PROVED when payoffs span the states with exactly as many firms as states. With fewer firms than states
(incomplete markets) this fails in general; with more firms, stage 555 (`RedundantFirms`) prices the redundant firms
by replication. The link to stage 522's structures is by hypothesis (an optimum at prices `q`).

Witness/NEGATIVE backfill: `state_prices_witness` applies the headline to identity payoffs, prices `![1 / 2, 1 / 3]`, utility weighted by those prices, zero holding optimal. `state_prices_NEGATIVE` drops invertibility (`hR`): zero payoffs with prices `![1, 0]` admit no state prices. Label unchanged: PROVED for spanning payoffs; incomplete markets OPEN as above.
