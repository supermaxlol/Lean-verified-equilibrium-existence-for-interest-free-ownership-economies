# Stage 1040: StochasticEconomy (canonical stochastic economy)

File: [`formal/StochasticEconomy.lean`](../../formal/StochasticEconomy.lean) (16 audited declarations; imports Mathlib, `StochasticHistory`, `StochasticInfinite`, `StochasticOwnership`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Finite states, a Markov kernel, histories, and admissible policies that depend only on the states seen so far.

**Results.**

* `kernel_comp`, `kpow_stochastic`: compositions and `n`-step kernels are Markov kernels.
* `expect_const`, `expect_mono`, `expect_le_max`, `expect_add`, `expect_smul`: the one-step expectation is linear, monotone and keeps constants.
* `const_admissible`, `markov_admissible`, `admissible_comp`: constant and current-state policies are admissible, and admissibility survives combination.

**Built on.** Stage 744 (`markov_history_744`), Stage 739 (`bellman_contraction_739`), Stage 436 (`pro_rata_rule_436`).

Status: the formal header states no PROVED/PARTIAL label (finite states and kernels only;
general probability spaces and measurable selection not claimed). Label mismatch flagged:
this note previously said **PROVED**, which has no counterpart in the formal header; no
label is upgraded or asserted beyond the header.

## Not claimed

General probability spaces. Only finite states are built.

## Batch H audit

Witness: `stochastic_kernel_witness` applies the kernel and expectation
results to the two-state kernel with every entry one half. NEGATIVE:
`expect_const_NEGATIVE` drops the row-sum hypothesis and constants are not
kept. Composition: `two_step_expect_composition` joins the two-step kernel
and expectation results at the same kernel. The earlier-stage aliases are
re-exports and are not counted as new composition. Hollow test: the kernel
and expectation headlines are proved in the file. Label: header states no
PROVED/PARTIAL label (finite states only); the earlier PROVED label in this
note is flagged above as a mismatch. Witness and NEGATIVE were already
in-file (`stochastic_kernel_witness`, `expect_const_NEGATIVE`), so this
round changed only this note (label alignment; count verified 16).

Correction (fix brief): Finite Markov kernel lemmas only. Earlier results re-exported by alias, not used.
