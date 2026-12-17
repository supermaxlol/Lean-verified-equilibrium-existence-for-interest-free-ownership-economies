# Stage 1740 -- GeneralProduction

# General production (Stage 1740)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no neighbouring stage.

**Headline.** For an arbitrary base `Technology` (concave,
homogeneous of degree `T.degree`, monotone, nonnegative), factor
payments at marginal products `m` exhaust output up to exactly the
degree residual: `general_production_exhaustion_PARTIAL` composes
`GeneralProductionTechnology.euler_residual_and_exhaustion` with
`degree_le_one_of_pos_output` to derive that the residual
`(1 - degree) * output` is nonnegative whenever some bundle produces
positive output, payments equal output iff degree is `1` at positive
output (the iff is derived here from the residual identity), and
payments fall short under decreasing returns. Cobb-Douglas and
compute-augmented CRS are the degree-`1` special case, not the
general claim.

**Kill criterion applied.** The marginal-product vector `m` and the
ray-derivative identity `hray` are supplied: deriving `m` as
supergradients of an arbitrary concave technology at an arbitrary
bundle (and identifying them with equilibrium factor prices in the
joint tuple) would need a new supplied selection/identification.
Per the kill criterion this stage stops at PARTIAL.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Technology `T`, marginal products `m`, bundle `x ≥ 0`, ray-derivative identity | Supplied |
| Residual identity, exhaustion at degree `1`, shortfall under DRS | Derived (`euler_residual_and_exhaustion`) |
| `degree ≤ 1` from positive output; residual `≥ 0`; exhaustion iff degree `1` | Derived here (`degree_le_one_of_pos_output` + residual) |
| `m` derived from `T`; `m` = tuple factor prices; essentiality | Not claimed; PARTIAL residual |

**NEGATIVE.** `factor_shares_not_pinned_NEGATIVE` (base): two CRS
technologies with the same output `3` at `(1,1)` carry different
marginal shares `(2,1)` vs `(1,2)` -- generality of production does
not pin factor shares. Increasing returns are also excluded by the
axioms (`increasing_returns_NEGATIVE`, base).

**Non-vacuity.** `witness_concrete`: base sqrt technology, output
`5` at `(4,9)`, degree `1 / 2`, payments `5 / 2`, residual `5 / 2`.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the headline at the sqrt technology, witness marginals and input `(4, 9)`. `hray_drop_NEGATIVE` drops the ray-derivative hypothesis at the same technology and input with constant marginals `10`; that hypothesis and the residual identity leg are both false. No hollow leg identified in the headline conclusion.

**Status: PARTIAL (BRIDGE). Exhaustion/residual for general
technology at supplied marginal products; deriving `m` and its
identification with tuple prices remains open.**
