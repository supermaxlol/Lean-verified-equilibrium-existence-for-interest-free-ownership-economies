# Stage 431: existence of the CES multi-issue equilibrium

Status: PARTIAL (relabelled from PROVED: the CES demand rule is supplied, not derived from household choice)

File: [`formal/CESExistence.lean`](../../formal/CESExistence.lean). Status: **compiled** (full compile: 0 errors, 0 warnings, 2 clean audits).

## Results
- `ces_exists`: a stage-414 joint equilibrium exists for CES demand across issues,
  `D_j(q) = W a_j q_j^(−σ) / Σ_k a_k q_k^(1−σ)`.
  - Conditions: any finite nonempty set of issues, `W > 0`, `a > 0`, `σ ≥ 1`, `θ > 0`, `K > 0`.
  - All three 414 conditions are checked: continuity, spending ≤ W, and the low-price condition at a
    common low price `ε` with `ε² ≤ W a_j / (θ_j Σ a)`.
- `ces_exists_unique`: with stage 429 the equilibrium is unique.

## Limits
- One CES wealth `W` across issues.
- Gross complements (`σ < 1`) are not covered.
