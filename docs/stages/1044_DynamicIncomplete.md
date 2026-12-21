# Stage 1044: DynamicIncomplete (dynamic incomplete markets)

File: [`formal/DynamicIncomplete.lean`](../../formal/DynamicIncomplete.lean) (9 audited declarations; imports Mathlib, `IncompleteNegishi`, `ConsumptionFloor`, `IncompleteStatePrices`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

The assets open at a date form a set; assets open and close over time.

**Results.**

* `span_mono`: opening assets never removes a marketed payoff.
* `value_mono`: the best attainable value rises when assets open.
* `closing_loses` (NEGATIVE): closing an asset can remove a payoff nothing else replicates.

**Built on.** Stage 386 (`incomplete_existence_386`), Stage 390 (`sequential_390`), Stage 643 (`state_prices_643`).

Status: the formal header states no PROVED/PARTIAL label (`closing_loses` is labelled NEGATIVE there; equilibrium when the set of open assets is itself chosen is not claimed). Label mismatch flagged: this note previously said **PROVED**, which has no counterpart in the formal header; no label is upgraded or asserted beyond the header.

## Not claimed

Equilibrium when the set of open assets is chosen in equilibrium.

Alias composition (fix-brief round): `value_incomplete_composition` applies Stage 386's `incomplete_existence_386` and `value_mono` in one proof, with `value_incomplete_composition_witness` (one household/state/asset, log utility) and `value_incomplete_composition_NEGATIVE` (dropping `h : Jset ⊆ Jset'`: span on `{0,1}` is not inside span on `{0}`). `sequential_390` and `state_prices_643` remain aliases not used in proofs. Equilibrium with the open asset set chosen in equilibrium remains OPEN. Witness and NEGATIVE were already in-file (`value_incomplete_composition_witness`, `value_incomplete_composition_NEGATIVE`), so this round changed only this note (label alignment; count verified 9).
