# Stage 1739 -- GeneralUtilityClass

# General utility class (Stage 1739)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no neighbouring stage.

**Headline.** Decentralisation in the base is already stated for an
*arbitrary* period utility `u : ℝ → ℝ`: `general_utility_decentralisation_PARTIAL`
composes Stage 1119 `ConcaveDecentral.household_optimal` (household
optimality at given prices for any `u` carrying a supergradient path
`d` satisfying Euler + transversality) with
`ConcaveDecentral.planner_is_equilibrium` (planner path is a household
optimum, budget identity included), for the same arbitrary `u`. The
class is then shown non-empty beyond log: every CRRA curvature
`p < 1`, `p ≠ 0`, carries the supergradient inequality at every
positive point (`crra_in_general_class`, Stage `GeneralCRRA.crra_supergradient`),
and log does too (`HomotheticOwnership.log_supergradient`). So the general
class is exactly "supergradient-supported at the candidate path",
not "CRRA" and not "log".

**Kill criterion applied.** The supergradient path `d`, its Euler
recursion and transversality are hypotheses, not derived from `u`:
deriving `d` from an arbitrary concave `u` (subdifferential existence
at every path point, measurability/selection along the path) would
need a new supplied selection field. Per the kill criterion this
stage stops at PARTIAL and does not claim decentralisation for
arbitrary concave, let alone arbitrary, utility.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Arbitrary `u`, prices `R w`, paths `a a' c'`, supergradient path `d ≥ 0` with Euler + TVC, utility limits `U U'` | Supplied (Stage 1119 hypotheses) |
| Household optimality `U' ≤ U` and planner budget identity for that `u` | Derived (Stage 1119 composed) |
| CRRA `p < 1, p ≠ 0` and log supergradient inequalities | Derived (`GeneralCRRA`) |
| Existence/selection of `d` from `u`; corner supergradients; joint tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `convex_utility_no_supergradient_NEGATIVE`: `u x = x ^ 2`
has no supergradient at `0` on `x ≥ 0` at all, so the general class
cannot be widened to arbitrary (non-concave) utility by dropping the
supergradient hypothesis.

**Non-vacuity.** `witness_concrete`: CRRA `p = 1 / 2` supergradient
inequality between `a = 9` and `b = 4`, and log between `1` and `e`-free
points `a = 2, b = 1` in inequality form.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the household headline at `β = 1/2`, utility `-(x - 1)^2`, unit return and wage, constant unit assets and consumption, zero supergradient path and zero totals. `hsg_drop_NEGATIVE` drops the supergradient hypothesis in the same budget model with convex utility `x^2` and alternative consumption `-2`; the totals are `2` and `8`, so the conclusion leg is false. No hollow leg identified in the household headline conclusion.

**Status: PARTIAL (BRIDGE). General-`u` decentralisation at supplied
supergradient path; deriving the path from `u` remains open.**
