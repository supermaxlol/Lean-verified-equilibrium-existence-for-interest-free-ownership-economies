# Stage 1060: EscPrimitives (ESC primitives)

File: [`formal/EscPrimitives.lean`](../../formal/EscPrimitives.lean) (9 audited declarations; imports Mathlib, `EvidenceInterface`, `MultiAssetGEI`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Events, contracts, obligations and settlements. A contract fires on a recognised event of its trigger kind and creates one obligation per firing.

**Results.**

* `triggered_nil`, `triggered_empty`: no history or no recognition, no obligation.
* `triggered_source`: every obligation comes from a recorded, recognised event of the trigger kind, with the contract's parties and amount.
* `triggered_length`: the number of obligations is the number of firing events.
* `span_basis_invariant`: an invertible change of the payoff basis spans the same payoffs (the Event, State, Contract split of the research brief, Build 1C).
* `price_not_probability` (NEGATIVE): the probability of an event does not by itself fix the price of a claim on it.

**Built on.** Stage 532 (`reads_only_reports_532`), Stage 371 (`state_prices_371`).

Status: **PROVED**.

## Not claimed

Any price of a contract. That event probabilities are irrelevant to prices in general; only that they do not fix them alone.
