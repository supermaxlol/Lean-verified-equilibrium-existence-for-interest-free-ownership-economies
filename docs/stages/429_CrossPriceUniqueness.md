# Stage 429: uniqueness with cross-price effects

Status: PROVED

File: [`formal/CrossPriceUniqueness.lean`](../../formal/CrossPriceUniqueness.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits).

## Results
- `no_rise`, `cross_unique`: the stage-414 multi-issue equilibrium is unique when demand for
  each issue may depend on all issue prices, provided
  - `GrossSubst`: raising another issue's price does not lower demand for `j`;
  - `ScaleSpend`: scaling all prices up by `r > 1` does not raise spending on any issue.
  Proof: at the issue with the largest price ratio `r = q'_j / q_j > 1`, spending at `q'` is at
  most spending at `q`, while issue proceeds `q · min(θq, K)` are strictly increasing (421).
- `ces_grossSubst`, `ces_scale`, `ces_unique`: CES demand across issues,
  `D_j(q) = W a_j q_j^(−σ) / Σ_k a_k q_k^(1−σ)`, satisfies both conditions for every `σ ≥ 1`,
  so its equilibrium is unique. For `σ > 1` demand for each issue depends on every price.

## Limits
- Existence for CES is not proved here.
- Gross complements (`σ < 1`) are not covered.
- Without the scale condition uniqueness fails (425 `flat_demand_two_equilibria`).
