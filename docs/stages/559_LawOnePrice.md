# Stage 559: LawOnePrice

File: [`formal/LawOnePrice.lean`](../../formal/LawOnePrice.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 8 linter warnings, not errors).

Label: **proved**, under the assumptions below.

The law of one price from a household optimum.

Stage 555 assumes the law of one price. Here a household values final payoffs and leftover cash, more of either being
strictly better, and chooses firm shares within its budget. If it is at an optimum at prices `q`:

(i) `zero_cost`: every portfolio with zero payoff in every state costs zero.
(ii) `lop`: a firm costs exactly what its replicating portfolio of basis firms costs (the hypothesis of stage 555).
(iii) `no_arb`: there is no arbitrage (stage 551's `NoArb`).
(iv) `prices_from_optimum`: so with one independent basis firm per state, positive state prices price every firm.

Status: PROVED. Leftover cash is held at no interest. The household is a price-taker with a budget `W`.
