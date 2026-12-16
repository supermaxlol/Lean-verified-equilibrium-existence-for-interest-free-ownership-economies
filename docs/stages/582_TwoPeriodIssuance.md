# Stage 582: TwoPeriodIssuance

Status: PROVED

File: [`formal/TwoPeriodIssuance.lean`](../../formal/TwoPeriodIssuance.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx).

Label: **proved**, under the assumptions below.

Gap B at horizon `N = 2`: uniqueness for every issuance level, any number
of households, any patience profile.

Stage 565's household system at `N = 2`, `x = ρ_1`, `y = ρ_2`, `ρ_0 = 1`:

  `x^p = g1(x, y) = ∑_h π_h s_h/(1 + s_h)`,                         `s_h = b_h x + b_h² y`,
  `y^p = g2(x, y) = ∑_h π_h c_h/(1 + s_h) + e x^p ∑_h c_h/(b_h x + c_h)`, `c_h = b_h² y`.

Argument (no derivatives, no nondegeneracy hypothesis). Take two solutions with `y ≤ y'` and
put `λ = y'/y ≥ 1`.
(1) `g1_scale`: `s ↦ s/(1+s)` is increasing and `f(νs) ≤ ν f(s)` for `ν ≥ 1`. So
    `g1(x₂, y₂) ≤ ν g1(x₁, y₁)` when `x₂ ≤ ν x₁` and `y₂ ≤ ν y₁`. Since `ν^p > ν`, the first
    equation forces `x ≤ x' ≤ λ x` (`x_le`, `x_le_lam`).
(2) `g2_bound`: with `x ≤ x' ≤ λ x`, the private part grows at most by `λ` and the transfer
    part at most by `λ^p`. The private part is strictly positive (`t1_pos`), so `λ > 1` would
    give `y'^p = g2(x', λy) < λ^p g2(x, y) = y'^p`. Hence `λ = 1`, then `x = x'`.

Scope: horizon two only. For `N ≥ 3` the final-date bound (2) goes through whenever the
ratios `ρ'_t/ρ_t` of two solutions are nondecreasing in `t`, from 1 at `t = 0` to `λ` at
`t = N`. The analogue of step (1), that this ordering is forced by equations `1..N−1`, is
not proved. Gap B for general `N` and heterogeneous patience stays OPEN.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 584, 586: Gap B for every N, heterogeneous patience.
- Nothing in this note stays OPEN.
