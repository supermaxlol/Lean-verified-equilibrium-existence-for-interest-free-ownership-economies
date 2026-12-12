# Stage 1044: DynamicIncomplete (dynamic incomplete markets)

File: [`formal/DynamicIncomplete.lean`](../../formal/DynamicIncomplete.lean) (6 audited declarations; imports Mathlib, `IncompleteNegishi`, `ConsumptionFloor`, `IncompleteStatePrices`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

The assets open at a date form a set; assets open and close over time.

**Results.**

* `span_mono`: opening assets never removes a marketed payoff.
* `value_mono`: the best attainable value rises when assets open.
* `closing_loses` (NEGATIVE): closing an asset can remove a payoff nothing else replicates.

**Built on.** Stage 386 (`incomplete_existence_386`), Stage 390 (`sequential_390`), Stage 643 (`state_prices_643`).

Status: **PROVED**.

## Not claimed

Equilibrium when the set of open assets is chosen in equilibrium.
