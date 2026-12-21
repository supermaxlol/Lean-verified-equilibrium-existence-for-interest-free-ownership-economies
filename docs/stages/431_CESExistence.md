# Stage 431: existence of the CES multi-issue equilibrium

Status: PARTIAL (relabelled from PROVED: the CES demand rule is supplied, not derived from household choice)

File: [`formal/CESExistence.lean`](../../formal/CESExistence.lean). Status: **compiled** (2 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 4 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage431_witness_ces_exists_unique` applies `ces_exists_unique` to two issues, `θ = ![1,2]`, `K = ![3,4]`, CES wealth `12`, `σ = 2`, weights `![1,3]`: a unique joint equilibrium exists.
* NEGATIVE: `stage431_negative_drop_wealth_pos` drops `hW` (`0 < W`) in the same model with `W = -12`: demand for issue `0` is negative at positive prices while supply is positive, so no equilibrium exists.
* Hollow test: the witness conclusion is existence-and-uniqueness of equilibrium prices, and the NEGATIVE is non-existence in the same system; neither restates a hypothesis.
* Composition: OPEN. The CES demand rule is supplied, not derived from household choice, and the witness does not compose the equilibrium with household optimality. Label unchanged: PARTIAL.
