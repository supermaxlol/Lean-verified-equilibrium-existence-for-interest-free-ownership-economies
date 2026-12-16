# Stage 1447 — ConcentratedPrivateOwnershipRegime

# Concentrated private ownership regime (Stage 1447)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 27 (1447--1451), alternative institutional distribution systems, Stage 1447: `ConcentratedPrivateOwnershipRegime`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

The baseline regime of Milestone 27: autonomous productive capital
is held by a concentrated owner group receiving share `c` of the
distributable surplus `Y`, while the remaining households together
receive share `1 - c` and no wage income is assumed in this layer.
Production and distribution are kept separate throughout: `Y > 0`
says output exists, and nothing in that fact alone puts any stated
floor `f` under non-owner income. The stage derives the exact
threshold at which concentration breaks the floor, the per-capita gap
between the two groups at stated group sizes, and the two-group
concentration index, so that the comparison stages 1448--1451 have a
matched baseline rather than a rhetorical one.

**Results.**

* `total_distribution`: owner plus non-owner income is exactly `Y` for every concentration share.
* `nonowner_floor_iff`: the non-owner floor holds exactly when owner income does not exceed `Y - f`.
* `concentration_hurts_nonowners`: raising the owner share weakly lowers non-owner income at non-negative surplus.
* `two_group_concentration`: `c^2 + (1-c)^2 = 1 - 2*c*(1-c)` and is at least `1/2`, with equality only at equal shares in the stated form.
* `per_capita_gap`: the owner minus non-owner per-capita gap at stated group sizes, in closed form.
* `positive_output_below_floor_NEGATIVE (NEGATIVE)`: surplus `100` with owner share `9/10` leaves non-owners `10`, below a floor of `20`, although output is positive.
* `concentrated_private_ownership_regime (headline)`: total distribution, the floor threshold and monotonicity joined.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** the distributable surplus, the owner share, group sizes and the stated floor. No production function, price system, tax, transfer or political process is supplied; the surplus is the amount available for distribution after whatever production and maintenance the earlier milestones establish.
**Derived:** owner and non-owner income, per-capita incomes and their gap, the floor threshold, the two-group concentration index and its lower bound, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251), whose income-total and assetless-household results are the landed ancestors of this baseline; neighbouring draft stages 1448--1451 are prose-cited only, not imported.

**Status: PARTIAL.** The two-group stated-numbers layer is complete as stated. Not yet joined: within-group inequality, market power and pricing by concentrated owners, political capture, endogenous accumulation of the owner share (Milestone 24), demand feedback from low non-owner income (Milestone 25), and any general-equilibrium closure.

**Not claimed.** No claim that concentration must arise, that it is inefficient or unjust in any welfare sense not stated here, that non-owners receive no transfers in a real economy, or any number about a real country, firm or household. The witness numbers are illustrative stated numbers, not measurements.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`DistributionalIncidenceAndLossAllocation.package_exhaustion`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
