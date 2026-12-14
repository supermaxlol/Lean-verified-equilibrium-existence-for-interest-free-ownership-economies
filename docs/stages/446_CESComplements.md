# Stage 446: CES equilibrium existence for gross complements (0 ≤ σ ≤ 1)

Status: PROVED

File: [`formal/CESComplements.lean`](../../formal/CESComplements.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 2 clean audits).

## Idea
- For `σ ≤ 1` the exponent `1 − σ` is non-negative, so on the price box the CES denominator is bounded by `D = Σ a_k hi_k^(1−σ)`. This bound does not depend on the low price `ε`.
- With `ε ≤ 1`, demand for an issue at price `ε` is at least `W a_j / D`.
- That exceeds supply `θ_j ε` once `ε ≤ W a_j / (D θ_j)`.
- Continuity and the spending bound are as in stage 431, so the stage-414 existence theorem applies.

## Results
- `ces_exists_complements`: an equilibrium exists for `0 ≤ σ ≤ 1`.
- `ces_exists_all`: together with stage 431, an equilibrium exists for every `σ ≥ 0`.

## Open
Uniqueness for `σ < 1`. The gross-substitutes property behind stage 429 fails for complements, so that argument does not carry over.
