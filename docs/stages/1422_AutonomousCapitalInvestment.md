# Stage 1422 — AutonomousCapitalInvestment

# Autonomous capital investment (Stage 1422)

Roadmap 1417--1466, Milestone 22 (1422--1426), Stage 1422:
autonomous-system-directed investment and capital allocation. The
milestone's target is that the productive system maintains and
replaces its own machinery, infrastructure and computational
capacity; automation is not modelled as a costless, permanently
available input. This stage derives where a given investment budget
goes. Where the budget comes from is Stage 1425; what wear does to
the stock is Stage 1423.

The restricted layer is one allocation decision. A budget `I` is
split between autonomous capital `x` and conventional capital
`I - x`, at supplied gross returns `rA` and `rH`, with a convex
concentration cost `(k / 2) * (x - I / 2) ^ 2` penalising departure
from an even split (installation capacity, integration risk and
diversification in reduced form). The optimal allocation, its exact
value gap, its feasibility corners and its comparative statics are
derived by completing the square. Nothing here says the allocator is
a machine rather than a human committee; the mathematics is the
allocation rule, and who or what executes it is an institutional
question for Milestone 29.

**Results.**

* `value_gap`: value at the derived allocation
  `xStar = I / 2 + (rA - rH) / k` exceeds value at every other `x`
  by exactly `(k / 2) * (x - xStar) ^ 2`.
* `xStar_maximises`: `xStar` is the unique global maximiser.
* `budget_split`: at every `x`, autonomous plus conventional
  investment is exactly the budget; allocation creates no funds.
* `xStar_mono_returnA`, `xStar_anti_returnH`: a higher autonomous
  return shifts investment toward autonomous capital; a higher
  conventional return shifts it away.
* `xStar_nonpos_iff`: the optimum puts nothing into autonomous
  capital exactly when its return disadvantage covers the
  concentration scale over the budget.
* `corner_zero_optimal`: under that condition, every feasible
  positive autonomous allocation is worth no more than none.
* `over_budget_infeasible` (NEGATIVE): allocating more than the
  budget to autonomous capital forces conventional investment
  negative. The budget binds; directed investment does not relax it.
* `autonomous_not_always_funded` (NEGATIVE): at stated returns the
  derived optimum funds autonomous capital not at all, so directed
  allocation does not automatically expand the autonomous stock.
* `capital_output_bridge`: by Stage 936, the stationary
  capital--output ratio depends on the capital share, patience and
  wear, not on productivity; allocation at a given budget does not
  change that ratio's determinants.
* `witness_nonvacuous`: at stated numbers the optimum splits a
  budget of `100` as `60` autonomous and `40` conventional.

**Built on.** Stage 936 (`CapitalOutput.capital_output` -- the
stationary capital--output ratio). Stage 1417 in prose: `x` is
investment in the autonomous stock aggregated there. Stage 1419 in
prose: the same completing-the-square derivation, applied to
allocation rather than to the automation fraction.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| investment budget `I` | optimal autonomous allocation `xStar` |
| returns `rA`, `rH` on the two stocks | exact value gap at every other split |
| concentration-cost scale `k > 0` | corner condition for zero autonomous funding |
| even-split reference point | comparative statics in both returns |

**Status: PARTIAL.** One allocation decision is derived exactly from
supplied returns and a supplied budget. Returns are not derived from
production, the budget is not derived from retained output (Stage
1425), and there is no dynamics, uncertainty or strategic interaction
between allocators.

**Not claimed.** That autonomous allocators outperform human ones,
that any real return takes these values, or that the autonomous
stock grows.
