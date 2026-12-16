# Stage 1445 — PostWageInfiniteReproduction

# Post-wage infinite reproduction (Stage 1445)

Roadmap 1417--1466, Milestone 26 (1442--1446), Stage 1445: prove
infinite-horizon reproduction under specified viability conditions. A
reserve -- retained production, energy and compute credits, spare parts
and settlement balances in one stated stock -- is topped up by a stated
surplus sequence and drawn down by a stated upkeep sequence, the cost
of keeping autonomous capital alive. The viability condition is that
surplus covers upkeep at every date. Under it the reserve never falls
below its starting level, at any date, without bound on the horizon:
that is the infinite-reproduction content of this layer. The converse
direction is exhibited too: a constant shortfall, however small,
exhausts any finite reserve eventually. Both directions are proved,
not assumed.

**Results.**

* `reserve_recursion`: next period's reserve is this period's plus
  surplus less upkeep.
* `viable_forever`: if surplus covers upkeep at every date, the reserve
  at every date is at least the initial reserve -- infinite-horizon
  reproduction of the reserve stock.
* `reserve_monotone`: under the same condition the reserve never falls
  from one date to the next.
* `constant_shortfall_exhausts`: if upkeep exceeds surplus by a fixed
  positive amount every period, the reserve is eventually negative,
  whatever the initial reserve.
* `post_wage_infinite_reproduction` (headline): recursion, viability at
  every date and monotonicity jointly under the covering condition.
* `small_shortfall_NEGATIVE` (NEGATIVE): initial reserve `100`, surplus
  `24`, upkeep `25` every period: reserve `99`, `98`, `0` at dates `1`,
  `2`, `100`, and negative thereafter. A one-unit shortfall is not a
  rounding error over an infinite horizon; it is eventual exhaustion.
* `zero_surplus_NEGATIVE` (NEGATIVE): surplus `0` against upkeep `25`
  takes reserve `100` to `75`, `50`, `25`, `0` in four periods.
  Autonomous production that retains nothing reproduces nothing.
* `witness_concrete`: initial reserve `100`, surplus `30`, upkeep `25`:
  reserve `105`, `110`, `150` at dates `1`, `2`, `10`, never below
  `100`, at zero wage income throughout.

**Supplied:** the initial reserve and the surplus and upkeep sequences.
Where surplus comes from -- production, prices, ownership claims -- is
not supplied in this layer.
**Derived:** the dated reserve path, viability at every date under the
covering condition, monotonicity, eventual exhaustion under constant
shortfall, and both NEGATIVEs.

**Built on.** `SelfReproduction`, `ViabilityForever`, cited as proved
there, not re-derived. Stages 1442--1444 are prose-cited only; the
stages are integrated.

**Status: PARTIAL.** The one-reserve stated-sequence viability
arithmetic is complete as stated, including the infinite horizon. Not
yet joined: endogenous surplus from production and demand (1437--1441),
many reserves with different upkeep, shocks, governance of the reserve,
and the capstone join (1446).

**Not claimed.** No claim that surplus covers upkeep in any real
economy, forever or at all; the covering condition is a hypothesis
whose discharge is the empirical and institutional work, not this
proof.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`ViabilityForever.reserve_criterion`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
