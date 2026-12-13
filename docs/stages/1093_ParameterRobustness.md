# Stage 1093: ParameterRobustness (robustness to parameter error)

File: [`formal/ParameterRobustness.lean`](../../formal/ParameterRobustness.lean) (4 audited declarations; imports Mathlib, `CertifiedAlgorithms`, `ShockSharing`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `output_upper_robust`, `output_lower_robust`, `output_robust`: if input coefficients are off by at most `e` times a known output bound `xb`, gross output moves by at most `e xb` in each good, within the stated productivity margin.
* `mulVec_add_smul`: the linear step used above.

**Built on.** Stage 1070, Stage 1090 (certificates), Stage 361 (`equity_survives_361`, `debt_wipeout_361`).

Status: **PROVED**.

## Not claimed

Robustness of prices or of the stochastic results. Only the network output is covered.
