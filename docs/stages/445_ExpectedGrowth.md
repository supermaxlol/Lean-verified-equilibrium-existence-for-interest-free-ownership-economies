# Stage 445: a probability law on shocks, and expectations

Status: PROVED

File: [`formal/ExpectedGrowth.lean`](../../formal/ExpectedGrowth.lean). Status: **proved** (5 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 7 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

## Setup
Shocks are independent across dates, with law `π` on a finite set of states. A path up to horizon `T` has probability `Π_t π(p_t)`.

## Results
- `prob_total`: path probabilities sum to 1.
- `units_formula`: on every path, units at `T` equal `Π_{t<T}(1 + rate_t) · N_0`.
- `expected_units`: expected units at `T` equal `(1 + r̄)^T · N_0`, where `r̄` is the mean reinvestment rate. Independence turns the expected product into a product of expectations.
- `expected_share_bound`: without secondary trade, the expected distance of a share from `1/n` is at most `ρ^T` times its initial distance. For `lam < 1` this falls geometrically.
- `two_state_expected`: with two equally likely states and rates 1 and 1/2, expected units grow by a factor of 7/4 per date.

## Not proved
- Shocks correlated over time.
- Expected household welfare.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage445_witness_expected_units` applies `expected_units` to the shared model with two equally likely states, rates `1`/`1/2`, `lam = 1/2`, horizon `2`: expected units are `147/8`.
* NEGATIVE: `stage445_negative_drop_prob_total` drops `hπ` (`∑ s, π s = 1`) of `prob_total` in the same two-state model with `π = 1` on both states: horizon-`2` path probabilities sum to `4`, not `1`.
* Hollow test: the witness conclusion is an expected unit count over all paths, and the NEGATIVE is a probability total different from `1`; neither restates a hypothesis.
* Composition: OPEN. The witness does not compose expected units with `expected_share_bound` (which needs the no-trade hypothesis on every path) or with expected welfare. Label unchanged: PROVED.
