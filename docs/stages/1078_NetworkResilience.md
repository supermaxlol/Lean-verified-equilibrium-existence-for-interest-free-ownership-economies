# Stage 1078: NetworkResilience (network resilience)

File: [`formal/NetworkResilience.lean`](../../formal/NetworkResilience.lean) (4 audited declarations; imports Mathlib, `ProductiveNetwork`, `SupplyChainRisk`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `output_mono_demand`, `demand_drop_bounded`: a demand shock moves gross output in its own direction in every good, and output stays non-negative.
* `output_mono_technology`: higher input requirements need more gross output everywhere.
* `unproductive_fails` (NEGATIVE): a shock that makes the network unproductive leaves no feasible output.

**Built on.** Stage 1070, Stage 876 (`no_output_876`), Stage 1076 (`own_reaches_1076`, `debt_cut_off_1076`).

Status: **PROVED**.

## Not claimed

A quantity bound on the response, or rerouting of inputs.
