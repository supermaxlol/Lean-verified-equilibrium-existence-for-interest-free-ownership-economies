# Stage 1747 -- RegimeComparisonAtlas

# Regime comparison atlas (Stage 1747)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no neighbouring stage.

**Headline.** The atlas compares regimes leg by leg; it does not
conjoin them into one tuple. Production regimes at identical demand
data: CRS price `2` / quantity `8` versus Leontief price `6` /
quantity `4`, with DRS strictly between (`crs_vs_drs_vs_leontief`,
base `class_decides_equilibrium_NEGATIVE` + `witness_concrete`).
Price regimes at identical technology/capacities: every clearing
price is the unit-cost pin with slack capacity or above unit cost
with capacity binding (`slack_vs_binding`, base `clearing_regimes`).
Ownership regimes are already atlased at Stages 1724/1662
(post-wage) and 1744 (pro-rata vs equalising) and are not restated.

**Kill criterion applied.** Comparing regimes is not identifying
them: a single tuple simultaneously CRS, DRS, Leontief, slack and
binding, or a welfare ranking across regimes, would need new
supplied selection/identification fields. Per the kill criterion
this stage stops at PARTIAL and keeps every leg separately
quantified.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Demand data `a b unitCost capacity`; technology/capacities for price leg | Supplied |
| CRS/DRS/Leontief price-quantity comparisons; slack-vs-binding disjunction | Derived (base legs) |
| Cross-regime identification or welfare ranking; regime selection | Not claimed; PARTIAL residual |

**NEGATIVE.** `class_decides_NEGATIVE` (base): the production class
alone moves price from `2` to `6` at identical data -- no
regime-free price exists. `discontinuous_supply_NEGATIVE` (base):
with discontinuous supply no equilibrium price exists at all.

**Non-vacuity.** `witness_concrete`: witness economy prices
`2 < 10 / 3 < 6` across CRS/DRS/Leontief by computation from base
values.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the CRS versus Leontief leg at the base witness economy. `hcap_drop_NEGATIVE` drops the capacity hypothesis in the same economy with capacity `8`; the Leontief quantity leg is false there. Hollow leg: `crsPrice e = 2` is the unfolded definition `crsPrice e = e.unitCost` combined with the supplied hypothesis `e.unitCost = 2`, so that leg is PARTIAL as derivation.

**Status: PARTIAL (ATLAS). Regime comparisons leg by leg; no joint
tuple, no selection, no ranking claimed.**
