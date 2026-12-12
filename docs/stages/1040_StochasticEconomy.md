# Stage 1040: StochasticEconomy (canonical stochastic economy)

File: [`formal/StochasticEconomy.lean`](../../formal/StochasticEconomy.lean) (13 audited declarations; imports Mathlib, `StochasticHistory`, `StochasticInfinite`, `StochasticOwnership`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Finite states, a Markov kernel, histories, and admissible policies that depend only on the states seen so far.

**Results.**

* `kernel_comp`, `kpow_stochastic`: compositions and `n`-step kernels are Markov kernels.
* `expect_const`, `expect_mono`, `expect_le_max`, `expect_add`, `expect_smul`: the one-step expectation is linear, monotone and keeps constants.
* `const_admissible`, `markov_admissible`, `admissible_comp`: constant and current-state policies are admissible, and admissibility survives combination.

**Built on.** Stage 744 (`markov_history_744`), Stage 739 (`bellman_contraction_739`), Stage 436 (`pro_rata_rule_436`).

Status: **PROVED**.

## Not claimed

General probability spaces. Only finite states are built.
