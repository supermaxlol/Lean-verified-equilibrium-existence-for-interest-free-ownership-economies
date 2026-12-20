# Stage 1078: NetworkResilience (network resilience)

File: [`formal/NetworkResilience.lean`](../../formal/NetworkResilience.lean) (10 audited declarations; imports Mathlib, `ProductiveNetwork`, `SupplyChainRisk`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `output_mono_demand`, `demand_drop_bounded`: a demand shock moves gross output in its own direction in every good, and output stays non-negative.
* `output_mono_technology`: higher input requirements need more gross output everywhere.
* `unproductive_fails` (NEGATIVE): a shock that makes the network unproductive leaves no feasible output.

**Built on.** Stage 1070, Stage 876 (`no_output_876`), Stage 1076 (`own_reaches_1076`, `debt_cut_off_1076`).

* `output_mono_demand_composition` (fix-brief alias round, PARTIAL integration): `output_mono_demand` composed with Stage 1076's `own_reaches` (`own_reaches_1076`), applied in the proof; qualified `#print axioms` lines were also added for the three aliases. The witness is one good with coefficient `1 / 2`, demand rising `1` to `2` (output `2` to `4`), and an ownership chain with revenue `1` and share `1 / 2`; the NEGATIVE drops the named hypothesis `hcc` (`∀ g, c g ≤ c' g`): demand falling `2` to `1` takes output from `4` to `2`. The target of `no_output_876` is already applied inside `unproductive_fails` under its original name; `debt_cut_off_1076` remains an alias not used in proofs.

Status: **PROVED**.

## Not claimed

A quantity bound on the response, or rerouting of inputs.
