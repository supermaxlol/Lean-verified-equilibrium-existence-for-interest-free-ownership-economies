# Stage 1093: ParameterRobustness (robustness to parameter error)

File: [`formal/ParameterRobustness.lean`](../../formal/ParameterRobustness.lean) (4 audited declarations; imports Mathlib, `CertifiedAlgorithms`, `ShockSharing`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `output_upper_robust`, `output_lower_robust`, `output_robust`: the technology `A` is the same in both systems. Only final demand changes. If demand moves by at most `e` times the productivity margin `xb - A xb` of a known output bound `xb`, gross output moves by at most `e xb` in each good.
* `mulVec_add_smul`: the linear step used above.

**Built on.** Stage 1070, Stage 1090 (certificates), Stage 361 (`equity_survives_361`, `debt_wipeout_361`).

Status: **PROVED** for demand error with a fixed technology.

## Not claimed

Robustness to error in the input coefficients `A`. Robustness of prices or of the stochastic results. Only the network output under a change of final demand is covered.
