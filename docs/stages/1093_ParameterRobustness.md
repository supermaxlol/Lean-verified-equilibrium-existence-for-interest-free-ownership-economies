# Stage 1093: ParameterRobustness (robustness to parameter error)

File: [`formal/ParameterRobustness.lean`](../../formal/ParameterRobustness.lean) (6 audited declarations; imports Mathlib, `CertifiedAlgorithms`, `ShockSharing`). Not compiled in this backfill round; no CI verdict in evidence.

**Results.**

* `output_upper_robust`, `output_lower_robust`, `output_robust`: the technology `A` is the same in both systems. Only final demand changes. If demand moves by at most `e` times the productivity margin `xb - A xb` of a known output bound `xb`, gross output moves by at most `e xb` in each good.
* `mulVec_add_smul`: the linear step used above.
* `witness_output_robust`: witness applying `output_robust` by name in the one-good model with coefficient `1 / 2`, bundle `xb = 2`, `e = 1 / 2`, demand `1` to `3 / 2` and output `2` to `3`, every hypothesis (including productivity) checked; `output_robust_NEGATIVE` drops the single named hypothesis `hc` (demand moves by at most `e` times the slack) in the same model with demand `3` and output `6`, a move of `4` against the bound `1`.

**Built on.** Stage 1070, Stage 1090 (certificates), Stage 361 (`equity_survives_361`, `debt_wipeout_361`).

Status: **PROVED** for demand error with a fixed technology.

## Not claimed

Robustness to error in the input coefficients `A`. Robustness of prices or of the stochastic results. Only the network output under a change of final demand is covered.
