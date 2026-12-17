# Stage 1680 -- SupergradientConcaveInterior

# Supergradient, concave interior (Stage 1680)

Roadmap closure 1667--1696, Milestone 47, Stage 1680:
`SupergradientConcaveInterior`. Integrated in v2.34. Classified COMPOSE by the overlap audit. Stage
1634 discharged supergradient existence only on the interior CRRA
subclass (Stage 297 `LucasTransversality.power_sg_nonneg`), and
Stage 1119 `ConcaveDecentral.planner_is_equilibrium` needs a
supergradient sequence for general concave utility. This stage
widens the subclass: any utility concave on `[0, ∞)` and
differentiable at an interior consumption point has its derivative
as a supergradient on the whole half-line Stage 1119 quantifies
over.

**Results.** `concave_interior_supergradient_exists`: existence of
a supergradient at every interior differentiable point of a concave
utility, namely `deriv u c`, supporting `u` at every `x ≥ 0`.
`crra_regression`: the CRRA member agrees with Stage 297, so the
general theorem and the Stage 1634 construction coincide where
both apply (stated as the same inequality, not identified
numerically beyond it).

**Built on.** Mathlib `ConvexOn.le_slope_of_hasDerivAt` /
`slope_le_of_hasDerivAt` applied to `-u` in proof; Stage 297
`LucasTransversality.power_sg_nonneg` composed in the regression.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Utility `u`, concavity on `[0, ∞)` | Supplied |
| Interior point `c > 0`, differentiability at `c` | Supplied; both load-bearing (Stage 1681) |
| Supergradient `deriv u c` and the support inequality on `x ≥ 0` | Derived |
| Non-negativity of the supergradient | Not derived; monotonicity of `u` would supply it, Stage 1685 names it |
| Supergradients at corners or non-differentiable interior points | Not claimed; Stage 1681 |

**NEGATIVE.** `concavity_load_bearing_NEGATIVE`: the convex
utility `u x = x ^ 2` at `c = 1` is not supported by its derivative
`2` on `x ≥ 0` (fails at `x = 0`: `0 ≤ 1 - 2` is false).
Differentiability and interiority without concavity do not give a
supergradient.

**Non-vacuity.** `witness_concrete`: linear utility `u x = x` at
`c = 1` has supergradient `1` by the headline.

**Status: PROVED (COMPOSE).** Supergradient existence is no longer
CRRA-only: it holds for every concave utility at interior
differentiable points. Remaining supplied for Stage 1119 are
interiority along the path, differentiability, Euler growth and
transversality (Stages 1684--1685).

**Not claimed.** An envelope theorem, supergradients for the
general Class B optimum at corners, or Euler growth derived from
planner optimality.

Strict witness: already present in `witness_concrete`. Strict NEGATIVE: `concavity_drop_NEGATIVE` drops concavity and shows no slope supports `x ^ 2` at `1`.
