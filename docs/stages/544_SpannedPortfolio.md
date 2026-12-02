# Stage 544: SpannedPortfolio

File: [`formal/SpannedPortfolio.lean`](../../formal/SpannedPortfolio.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

From firm shares to state claims, under spanning.

Stage 536 derives the log-utility rule in a market for state-contingent claims; stage 522's households instead buy
firm shares `v j` at prices `q j`, with payoff `∑ j R s j v j` in state `s`. This stage gives the bridge.

(i) `cost_eq`: if share prices are state prices applied to payoffs, `q j = ∑ s p s R s j` (no arbitrage in a spanned
    market), a portfolio costs exactly the state-price value of its payoff.
(ii) `shares_optimal`: so no portfolio on the budget with positive payoffs beats the claims plan `opt` of stage 536.
(iii) `spanned_attains`: if every payoff profile is the payoff of some portfolio (spanning), some portfolio on the
      budget pays exactly `opt`; the share optimum and the claims optimum coincide.
(iv) `market_shares`: with stage 528's state prices `P s / R s`, some portfolio delivers stage 528's wealth `W h s`.

Status: PROVED under two assumptions: share prices are given by state prices (`q = p R`) and the payoff matrix
spans. Stage 551 (`StatePrices`) derives `q = p R` with `p > 0` at any household optimum when there are as many firms as
states with independent payoffs. With fewer firms than states (allowed in stage 522) spanning fails and (iii) does not
apply.
