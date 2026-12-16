# Stage 1423 — MachineMaintenanceAndDepreciation

# Machine maintenance and depreciation (Stage 1423)

Roadmap 1417--1466, Milestone 22 (1422--1426), Stage 1423:
maintenance, replacement, obsolescence and physical capital
survival. The milestone target requires this stage: autonomous
capital that is never maintained or replaced is a wasting asset, and
any self-reproduction claim that omits wear is false by arithmetic
before it is false by engineering.

The restricted layer is one stock with three forces on it. Wear at
base rate `δ0` is reduced by maintenance effort `m` to the effective
rate `δ0 / (1 + m)`; investment `I` adds to the stock; obsolescence
is folded into `δ0` as the part of wear maintenance cannot remove,
which is why the effective rate stays positive at every finite
maintenance level when `δ0 > 0`. The law of motion, the exact
replacement requirement, the maintenance comparative static and the
unmaintained decay path are derived.

**Results.**

* `effectiveWear_pos`, `effectiveWear_lt`: effective wear is
  positive at every finite maintenance level when base wear is, and
  strictly below base wear when maintenance is positive.
* `nextStock_eq`: the law of motion in expanded form -- stock, less
  effective wear, plus investment.
* `maintenance_raises_nextStock`: more maintenance, other things
  equal, leaves a strictly larger next stock.
* `replacement_iff`: the stock is exactly maintained,
  `nextStock = K`, exactly when investment equals effective wear on
  the stock. Replacement is a derived quantity, not a choice of
  words.
* `replacement_falls_with_maintenance`: the replacement investment
  required to hold the stock constant falls as maintenance rises;
  maintenance and replacement are substitutes at stated rates.
* `decay_path`: with no maintenance and no investment, the stock
  after `t` periods is `(1 - δ0) ^ t * K0`, by induction.
* `decay_tendsto_zero`: for base wear in `(0, 1)`, the unmaintained,
  unreplaced stock tends to zero.
* `maintenance_alone_cannot_grow` (NEGATIVE): with no investment and
  positive base wear, next stock is strictly below current stock at
  every finite maintenance level. Maintenance slows decline; it does
  not replace investment.
* `no_maintenance_no_investment_shrinks` (NEGATIVE): with neither
  maintenance nor investment and positive wear, the stock strictly
  shrinks in one period.
* `wear_discount_bridge`: by Stage 922's wear arithmetic, the
  patience--wear denominator `1 - β * (1 - δ)` is positive at the
  stated bounds, so wear does not by itself break the stationary
  valuation behind Stage 936.
* `witness_nonvacuous`: stated numbers at which maintenance halves
  effective wear and replacement exactly holds the stock.

**Built on.** Stage 922 (`DepreciationGolden.D_pos`,
`kstar_d_pos` -- depreciation in the stationary stock and its
valuation denominator). Stage 1422 in prose: investment `I` here is
the allocation derived there, split between stocks. Stage 1417 in
prose: the stock whose survival is at issue.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| base wear rate `δ0`, incl. obsolescence | effective wear at each maintenance level |
| maintenance effort `m` | next stock and its comparative statics |
| investment `I`, current stock `K` | exact replacement requirement |
| maintenance technology `δ0 / (1 + m)` | unmaintained decay path and its limit |

**Status: PARTIAL.** One stock's survival arithmetic is proved as
stated. Maintenance cost, the choice of maintenance level, vintage
structure, spare-parts supply chains and failure risk are not in
this layer; the cost of maintenance must be charged against output
before any reproduction claim, which is Stage 1426's accounting.

**Not claimed.** That any real machine wears at these rates, that
maintenance effort is available without human or machine labour, or
any service life.
