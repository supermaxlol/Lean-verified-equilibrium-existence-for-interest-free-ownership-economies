# Stage 477: CRRA utility in the state-contingent multi-issue equilibrium

Status: PROVED

File: [`formal/StateContingentCRRA.lean`](../../formal/StateContingentCRRA.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 10 clean audits, no sorryAx).

## Setup
Stage 453: issue `j` pays `x_j > 0` per unit only in outcome state `j` (probability `π_j > 0`); log households spend `π_j S` on issue `j` whatever payoffs and prices. Here households have CRRA utility `c^(1−γ)/(1−γ)`, `γ > 0`, `γ ≠ 1`. Write `p = 1 − γ`, `z_j = x_j/q_j`.

## Results
- `tangent`: `c^p/p ≤ d^p/p + d^(p−1)(c − d)` for `c, d > 0`, `p ≤ 1`, `p ≠ 0`.
- `crra_optimal`: spending `y*_j = S w_j/Σw`, `w_j = (π_j z_j^p)^(1/γ)`, maximises `Σ π_j (z_j y_j)^p/p` over positive `y` with `Σy = S`.
- `crra_units_eq`: the units bought are the CES demand of stage 429 with `σ = 1/γ`, wealth `S` and weights `a_j = π_j^(1/γ) x_j^((1−γ)/γ)`.
- `crra_exists_unique`: the joint equilibrium exists (446) and is unique (471 with 429) for every `γ > 0`.
- `weights_log`: at `γ = 1` the weights are `π`, recovering 453.

## Reading
For `γ ≠ 1` payoffs enter the demand weights, so they change spending and prices, not only welfare. Existence and uniqueness survive.

## Open
- Payoffs overlapping across states (stage 480 gives the household problem, not the equilibrium).
- Heterogeneous `γ` across households (stage 478).

## Witness/NEGATIVE backfill
- `crra_exists_unique_witness`: two issues, `θ = K = 1`, `γ = 2`, `S = 3`, beliefs `1/2`, payoffs `1`; all hypotheses checked and `crra_exists_unique` applied.
- `crra_exists_unique_NEGATIVE`: same model with named hypothesis `hS` (`0 < S`) dropped at `S = 0`; demand `0` against positive supply, so no equilibrium exists.
- Composition: `crra_exists_unique` composes the imported CES existence/uniqueness results (446/471 via `cesDemand`/`weights`).
