# Stage 555: RedundantFirms

File: [`formal/RedundantFirms.lean`](../../formal/RedundantFirms.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

Label: **proved**, under the assumptions below.

State prices with more firms than states.

Stage 551 needs exactly as many firms as states. Here there are any number of firms `J`, of which some `b s`
(one per state) have linearly independent payoffs. Every other firm's payoff is then a combination of theirs.

(i) `replicates`: each firm's payoff is replicated by the basis firms with weights `c = Rb⁻¹ R_j`.
(ii) `prices_all`: under the law of one price (a firm costs what its replicating portfolio costs), every firm's
     price is `∑ s, p s R s j` with `p` the basis state prices.
(iii) `state_prices_all`: if moreover the basis firms admit no arbitrage, every `p s > 0` (stage 551 (iii)).

Status: PROVED under the law of one price and no arbitrage among the basis firms, both taken as hypotheses here; the law
of one price follows from no arbitrage when leftover cash has value, which stage 559 (`LawOnePrice`) shows from a household optimum. With fewer
independent payoffs than states (incomplete markets), state prices are not unique and this argument does not apply.

Witness/NEGATIVE backfill: `state_prices_all_witness` applies the headline to basis firms paying in one state each plus a redundant firm paying in both, prices `![1 / 2, 1 / 3, 5 / 6]`. `state_prices_all_NEGATIVE` drops the law of one price (`hlop`): repricing the redundant firm at `2` leaves basis no-arbitrage intact but no positive state prices price all firms. Label unchanged: PROVED under law of one price and basis no-arbitrage.
