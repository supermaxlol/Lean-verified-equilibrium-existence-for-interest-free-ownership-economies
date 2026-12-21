# Stage 1060: EscPrimitives (ESC primitives)

File: [`formal/EscPrimitives.lean`](../../formal/EscPrimitives.lean) (14 audited declarations; imports Mathlib, `EvidenceInterface`, `MultiAssetGEI`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Events, contracts, obligations and settlements. A contract fires on a recognised event of its trigger kind and creates one obligation per firing.

**Results.**

* `triggered_nil`, `triggered_empty`: no history or no recognition, no obligation.
* `triggered_source`: every obligation comes from a recorded, recognised event of the trigger kind, with the contract's parties and amount.
* `triggered_length`: the number of obligations is the number of firing events.
* `span_basis_invariant`: an invertible change of the payoff basis spans the same payoffs (the Event, State, Contract split of the research brief, Build 1C).
* `price_not_probability` (NEGATIVE): the probability of an event does not by itself fix the price of a claim on it.

* `triggered_reads_composition`: `triggered_length` composed with Stage 532's `reads_only_reports_532`, applied in the proof (not merely cited); witness on the `witness_triggered_length` contract and history; NEGATIVE drops equal reports and settlement differs between worlds. PARTIAL integration: `state_prices_371` remains an alias not used in proofs.

**Built on.** Stage 532 (`reads_only_reports_532`), Stage 371 (`state_prices_371`).

Status: the formal header states no PROVED/PARTIAL label (that a recognised event
happened is not claimed; the composition is labelled PARTIAL integration in-file, with
`state_prices_371` remaining an alias not used in proofs). Label mismatch flagged:
this note previously said **PROVED**, which has no counterpart in the formal header;
no label is upgraded or asserted beyond the header. Witness and NEGATIVE were
already in-file (`witness_triggered_length`, `triggered_recognition_NEGATIVE`,
`triggered_reads_composition_witness`, `triggered_reads_composition_NEGATIVE`), so
this round changed only this note (label alignment; count corrected 12 to 14).

## Not claimed

Any price of a contract. That event probabilities are irrelevant to prices in general; only that they do not fix them alone.
