# Stage 471: uniqueness of the multi-issue CES equilibrium for gross complements

Status: PROVED

File: [`formal/CESComplementsUnique.lean`](../../formal/CESComplementsUnique.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 6 clean audits, no sorryAx).

## Setup
CES demand across issues is `D_j(q) = W a_j q_j^(−σ) / Den(q)`, with `Den(q) = Σ_k a_k q_k^(1−σ)`. Firm `j` supplies `s_j(q) = min(θ_j q, K_j)`. Stage 429 proved uniqueness for `σ ≥ 1` using gross substitutes, and that argument does not apply when `σ < 1`.

## Argument
At an equilibrium, spending equals proceeds for each issue. Dividing by `q_j^(1−σ)` gives `G_j(q_j) = a_j λ(q)`, where `G_j(x) = x^σ s_j(x)` and `λ(q) = W / Den(q)`.

Suppose two equilibria had `λ(q) < λ(q')`. Every price would then be strictly higher at `q'`. Because `1 − σ ≥ 0`, this gives `Den(q) ≤ Den(q')`, so `λ(q') ≤ λ(q)`, a contradiction. Hence `λ` is the same at both equilibria, and since each `G_j` is strictly increasing, so is every price.

## Results
- `G_strictMono`: `G_j` is strictly increasing for `σ > 0`.
- `eq_G`: every equilibrium satisfies `G_j(q_j) = a_j λ(q)`.
- `lam_not_lt`: two equilibria cannot have `λ(q) < λ(q')`.
- `ces_unique_complements`: for `0 < σ ≤ 1` the equilibrium is unique.
- `ces_unique_pos`: combined with stage 429, the equilibrium is unique for every `σ > 0`.
- `leontief_two_equilibria`: at `σ = 0` (perfect complements) uniqueness fails. With two issues, `θ = K = a = 1` and `W = 3`, both `q = (1, 2)` and `q = (2, 1)` are equilibria. Both issues sell at capacity, and only `Σ q_k` is pinned down.

## Reading
With stages 431 and 446, the CES model has an equilibrium for every `σ ≥ 0`. That equilibrium is unique for every `σ > 0` and need not be unique at `σ = 0`.

## Open
- Nothing remains open for this CES model.
- Other non-CES demand systems with complements are not covered.

Four tests: `ces_unique_pos_witness` exhibits the equilibrium `q=(3/2,3/2)` at `θ=K=a=1`, `W=3`, `σ=1` and applies `ces_unique_pos` to make it the only one. `ces_unique_pos_NEGATIVE` keeps `θ, K, a, W` and drops the named hypothesis `hσ0` (`0 < σ`) at `σ=0`, where `leontief_two_equilibria` gives two distinct equilibria. Composition: `ces_unique_pos` composes this stage's complements argument with stage 429's substitutes uniqueness. Hollow: an explicit equilibrium is exhibited and checked, not assumed.
