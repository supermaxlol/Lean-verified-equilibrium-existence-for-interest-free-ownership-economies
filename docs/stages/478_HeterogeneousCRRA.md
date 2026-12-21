# Stage 478: households with different risk aversion and beliefs

Status: PARTIAL

File: [`formal/HeterogeneousCRRA.lean`](../../formal/HeterogeneousCRRA.lean). Status: **compiled** (full compile: 0 errors, 0 warnings, 9 clean audits, no sorryAx).

## Setup
Stage 477: one CRRA household with relative risk aversion `γ` buys the state-contingent issues exactly as a CES demander with elasticity `σ = 1/γ`. Here there are several households `h`, each with its own wealth `W_h ≥ 0`, elasticity `σ_h` and weights `a_h > 0` (its own `γ_h` and its own beliefs `π_h`). Aggregate demand is the sum of the households' CES demands.

## Results
- `grossSubst_sum`, `scaleSpend_sum`: the two conditions of stage 429 survive adding demands.
- `hetero_unique`: if every household has `σ_h ≥ 1`, the equilibrium is unique.
- `spend_le`: each household spends at most its wealth on any one issue.
- `hetero_exists`: an equilibrium exists for any elasticities, provided one household with positive wealth has `σ_h ≥ 0`.
- `crra_hetero_exists`, `crra_hetero_unique`: for CRRA households with any `γ_h > 0` and any positive beliefs an equilibrium exists; it is unique when every `γ_h ≤ 1`.

## Reading
Disagreement about outcome probabilities and different attitudes to risk do not break existence. Uniqueness is proved for households that are no more risk averse than log (`γ_h ≤ 1`).

## Open
- Uniqueness when some `γ_h > 1` and the `γ_h` differ: the single-index argument of stage 471 needs one common elasticity.

## Witness/NEGATIVE backfill
- `crra_hetero_exists_witness`: two issues/households, `θ = K = 1`, savings `![1, 2]`, risk aversions `![1/2, 2]`, beliefs `1/2`, payoffs `1`; all hypotheses checked and `crra_hetero_exists` applied.
- `crra_hetero_exists_NEGATIVE`: same model with named hypothesis `hS0` (`0 < S h0`) dropped at all-zero savings (`0 ≤ S h` retained); aggregate demand `0` against positive supply, so no equilibrium exists.
- Composition: `crra_hetero_exists` composes `hetero_exists` with stage-477 `weights_pos`. Label remains PARTIAL: uniqueness for differing `γ_h > 1` is not proved in this stage (closed later in stage 482, not relabelled here).
