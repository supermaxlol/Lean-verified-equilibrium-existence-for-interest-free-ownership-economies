# Stage 1558 - FirmProductionAndInvestmentChoice

# Firm production and investment choice (Stage 1558)

TEER roadmap 1517--1616, Milestone 35 (1557--1566), endogenous economic coordination, Stage 1558: `FirmProductionAndInvestmentChoice`.
stage integrated in v2.33 in `workspace/drafts-1517-1616/`; integrated in v2.33 into the
formal library, and neighbouring stages are prose-cited only, not
imported. Roadmap requirement: Derive firms' production, factor demand, investment and retained earnings.

Overlap: landed `FirmSupply`, `CapacityReplacement` and `ContractsToProduction` already derive firm supply and replacement; this file is a bridge/interface layer joining retained-profit and replacement-gap accounting to the landed replacement path.

**Results.**

* `retainedProfit`
* `replacementGap`
* `replacement_covered_iff`
* `retained_add_investment`
* `underinvestment_NEGATIVE`
* `headline` (proof uses `OperatorCapacityInvestment.best_response_iff`)
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above.

**Supplied:** profit, investment, depreciation, capital, and the depreciation path quantities in the headline.
**Derived:** retained profit, the replacement gap, its threshold form, and the NEGATIVE.

**Built on.** `OperatorCapacityInvestment.best_response_iff`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that the stated investment is profit-maximising, that factor prices clear, or that retained profit is liquid. Witness numbers are stated numbers, not measurements.

## Witness and NEGATIVE fix

Witness now applies `headline` to two operators with capacity one each, spending four and unit cost one, where the best-response condition is discharged through the imported characterisation. NEGATIVE unchanged: investment below depreciation leaves a negative replacement gap. Composition: `headline` uses `OperatorCapacityInvestment.best_response_iff`. Hollow test: capacity best response only, not firm production. OPEN: derivation of spending and costs from prices and production. Status remains PARTIAL.
