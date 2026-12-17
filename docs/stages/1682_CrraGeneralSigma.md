# Stage 1682 -- CrraGeneralSigma

# CRRA general sigma (Stage 1682)

Roadmap closure 1667--1696, Milestone 47, Stage 1682:
`CrraGeneralSigma`. Integrated in v2.34. Classified COMPOSE by the overlap audit. Stage
1634 used CRRA exponent `p ∈ (0, 1)`, i.e. relative risk aversion
`σ = 1 - p ∈ (0, 1)` only. This stage states the general-`σ`
utility `(x ^ (1 - σ) - 1) / (1 - σ)` and its supergradient
`c ^ (-σ)` for every `σ > 0`, `σ ≠ 1`, at interior points, from
Stage 297 `LucasTransversality.crra_supergradient` at `p = 1 - σ`.

**Results.** `crraUtility`, `crra_supergradient_general`: for
`σ > 0`, `σ ≠ 1`, `c > 0`, the marginal utility `c ^ (-σ)` is
positive and supports the utility at every `x > 0`.
`crra_supergradient_nonneg_domain`: when additionally `σ < 1` the
support extends to `x ≥ 0`, the Stage 1119 domain, recovering
Stage 1634.

**Built on.** Stage 297 `crra_supergradient` and
`power_sg_nonneg`, composed in proof at `p = 1 - σ`.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Curvature `σ > 0`, `σ ≠ 1`; interior `c > 0` | Supplied |
| Supergradient `c ^ (-σ)`, positivity, support on `x > 0` | Derived |
| Support on `x ≥ 0` | Derived only for `σ < 1`; false in general, NEGATIVE |
| `σ = 1` | Excluded here; Stage 1683 log limit |
| Euler growth / transversality along a path | Not claimed; Stages 1684--1685 |

**NEGATIVE.** `sigma_gt_one_fails_at_zero_NEGATIVE`: at `σ = 2`,
`c = 1` the candidate supergradient `1` does not support the
utility on `x ≥ 0`: the formula value at `x = 0` is `1`, while the
support bound there is `-1`. General `σ` therefore does not
discharge Stage 1119 on its stated domain without interiority of
the comparison consumption or `σ < 1`.

**Non-vacuity.** `witness_concrete`: `σ = 2`, `c = 1`,
supergradient `1` supports on `x > 0` by the headline.

**Status: PROVED (COMPOSE).** CRRA supergradients now cover all
`σ > 0`, `σ ≠ 1` interiorly. The Stage 1656 residual narrows to
the domain boundary at `x = 0` for `σ ≥ 1`, exactly as tabled.

**Not claimed.** Support at zero consumption for `σ ≥ 1`, or the
log case.

Strict witness: already present in `witness_concrete`. Strict NEGATIVE: `sigma_negative_drop_NEGATIVE` drops positive curvature at `σ = -1`.
