# Stage 581: UniformPatience

Status: PROVED

File: [`formal/UniformPatience.lean`](../../formal/UniformPatience.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Gap B for every issuance level when all households share one patience.

Stage 565's household system with `b h = β` for every `h`, any weights `π ≥ 0`, any `p > 1`,
any issuance `e ≥ 0`:

  `ρ_t^p = ∑_h π_h T(t)/T(0) + e ∑_{1≤j<t} ρ_j^p ∑_h T(t)/T(j)`,  `T(t) = ∑_{t≤k≤N} β^k ρ_k`.

(1) `rhs_eq`, `closed`: with one patience the tails do not depend on `h`, so the transfer
    recursion is a pure growth factor. With `S = ∑ π / T(0)` and `α = 1 + e·|H|`,
    `S + e|H| ∑_{1≤j<t} ρ_j^p/T(j) = S·α^(t−1)`, hence `ρ_t^p = (∑ π) α^(t−1) T(t)/T(0)`.
(2) `unique_uniform`: rescale `ρ̃_k = ρ_k α^(−k/p)`, `b̃ = β α^(1/p)`, `π̃ = π/α`. Tails are
    unchanged (`b̃^k ρ̃_k = β^k ρ_k`) and `ρ̃` solves the no-issuance system of stage 364 with
    `κ = 1/p`. Stage 397 (`unique_fix_general`) makes it unique, so `ρ` is unique, for every
    `e ≥ 0` (no smallness, no nondegeneracy hypothesis).

Heterogeneous patience with `e > 0` stays OPEN: there the transfer `e·Y_t` is the same for
every household while tails differ, so the coefficients of the forcing sum vary with `t`, and no rescaling removes them.

## Witness and NEGATIVE

Witness: `unique_uniform_witness`.
One household, weight `3 / 2`, uniform patience `β = 1`, horizon `2`,
`p = 2`, issuance `e = 1`.
Every headline hypothesis (`hπ`, `hβ`, `hp`, `he`) is checked, and
`unique_uniform` is applied by name.

NEGATIVE: `unique_uniform_hp_drop_NEGATIVE`.
The same model with `p = 1 / 2`, dropping the named hypothesis
`hp : 1 < p`; `hπ`, `hβ` and `he` are retained.
The paths `ρ ≡ 1` and `ρ = (1, 1 / 4, 1 / 4)` both solve the system,
so uniqueness fails.

Limits: with one household the uniform-patience condition is vacuous
across households; the witness does not exercise several households
sharing `β`. Heterogeneous patience, left OPEN above, was later closed
by stage 586.
