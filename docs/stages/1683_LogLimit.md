# Stage 1683 -- LogLimit

# Log limit (Stage 1683)

Roadmap closure 1667--1696, Milestone 47, Stage 1683: `LogLimit`.
Integrated in v2.34. Classified
COMPOSE by the overlap audit. Stage 1682 excludes `σ = 1`; draft
Stage 1634 showed the log supergradient `1 / c` supports on
`x > 0` (Stage 297 `log_sg`) but fails the Stage 1119 domain
`x ≥ 0`. This stage proves log utility is the `σ → 1` limit of
the normalised CRRA family and that the supergradients converge
with it, so the log case is the continuous boundary of Stage
1682 -- interiorly, with the boundary failure unchanged.

**Results.** `crra_tendsto_log`: for `x > 0`,
`(x ^ (1 - σ) - 1) / (1 - σ) → Real.log x` as `σ → 1`, `σ ≠ 1`.
`supergradient_tendsto`: `c ^ (-σ) → c⁻¹` as `σ → 1`.
`log_supergradient_interior`: Stage 297 `log_sg` composed.

**Built on.** Mathlib `Real.hasStrictDerivAt_const_rpow` and
`HasDerivAt.tendsto_slope_zero` in proof; Stage 297
`LucasTransversality.log_sg`.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `x > 0`, `c > 0` | Supplied; interiority load-bearing |
| Utility limit and supergradient limit as `σ → 1` | Derived |
| Log support on `x > 0` | Derived (Stage 297) |
| Log support on `x ≥ 0` | False; NEGATIVE, as in Stage 1681 |
| Uniform convergence / interchange with path sums | Not claimed |

**NEGATIVE.** `log_limit_not_on_closed_domain_NEGATIVE`: the limit
does not repair the closed-domain failure -- at `c = 1` the log
candidate still fails at `x = 0`. Continuity in `σ` is interior
only.

**Non-vacuity.** `witness_concrete`: at `x = c = 1` both limits
are the log values `0` and `1`.

**Status: PROVED (COMPOSE).** The `σ = 1` hole in Stage 1682 is
filled as a limit, interiorly. Stage 1119 for log utility still
needs either a domain change to `x > 0` or interior comparison
consumption; that price is unchanged and named.

**Not claimed.** Log decentralisation on the Stage 1119 domain,
or convergence of discounted utility sums as `σ → 1`.

Strict witness: already present in `witness_concrete`. Strict NEGATIVE: `x_zero_drop_NEGATIVE` drops interior `x` and shows the limit fails at `x = 0`.
