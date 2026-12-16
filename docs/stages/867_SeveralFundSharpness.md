# Stage 867 — SeveralFundSharpness (unconditional uniqueness and monotone comparative statics for several-fund returns)

Status: PROVED

File: [`formal/SeveralFundSharpness.lean`](../../formal/SeveralFundSharpness.lean) (5 audited declarations; imports MultiFundUnique). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

## Why this stage

Resolves the open necessity question in `docs/ROADMAP.md` for Stage 845 (`MultiFundUnique`): Stage 834 (`MultiFund`) proved existence of simultaneous equilibrium returns `R ≥ 1` solving `(R_f - 1) * S_f(R) = n_f`, and Stage 845 proved uniqueness under the contraction bound `n_f * L_f < m_f²`, leaving open whether that small-inflow condition is necessary.

## Proved

- **Strict excess-set contribution monotonicity (`tau_sum_sub_pos`)**: whenever `P = {f | R'_f < R_f}` is nonempty, every household's aggregate contribution to the higher-return funds in `P` strictly rises (`0 < ∑ f ∈ P, (τ_f(R) - τ_f(R'))`).
- **Monotone comparative statics (`returns_monotone_in_inflow`)**: if `n ≤ n'` coordinatewise, equilibrium returns rise weakly in every fund (`R ≤ R'`) with zero upper bound on inflows.
- **Unconditional global uniqueness (`returns_unique_unconditional`, `multi_fund_unconditionally_unique`)**: removes Stage 845's condition `n_f * L_f < m_f²` completely — Stage 834's interior several-fund equilibrium return vector is unconditionally unique for EVERY `n ≥ 0`.
- **Explicit non-necessity witness (`stage845_bound_not_necessary_witness`)**: 1-household, 2-fund economy (`δ = 1, y = 1, w = 10, n = 100`) where Stage 845's condition fails strictly (`49/9 < 500/3`), yet the equilibrium exists and is strictly unique.

## Not claimed

- Corner solutions violating Stage 834's interiority condition `(1 + Δ_h) y_{hf} < δ_{hf} w_h`.
