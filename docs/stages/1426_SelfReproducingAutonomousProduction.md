# Stage 1426 — SelfReproducingAutonomousProduction

# Self-reproducing autonomous production (Stage 1426)

Roadmap 1417--1466, Milestone 22 (1422--1426), Stage 1426, the
milestone capstone: establish conditions for autonomous productive
capacity to reproduce itself. Milestone 21 showed production without
human labour is a coherent technology condition; this milestone has
charged that production for allocation (1422), wear and maintenance
(1423), energy and compute supply (1424) and financing (1425). The
capstone joins the charges: output at zero human labour must cover
replacement investment, energy cost and a positive distribution,
with the stock held constant, period after period.

The restricted layer is a one-sector steady state. Output is
`A * min K (E / e)` at zero human labour, in Stage 1421's bottleneck
form with conventional capital and resources folded into the
autonomous stock. Holding the stock constant requires replacement
investment `δ * K` (Stage 1423's condition at effective wear `δ`).
Full utilisation requires energy `E = e * K` at price `pE`.
Self-reproduction with distribution at least `d * K` is the funds
condition `δ * K + pE * E + d * K ≤ Y` (Stage 1425's accounting).
Existence under a stated productivity threshold, non-existence below
it, and constancy of the stock path are derived. The threshold is
the content: productivity must cover wear, energy and distribution
per unit of stock, and when it does not, no positive steady state of
this form exists -- the shortfall cannot be financed away inside
the accounting.

**Results.**

* `steady_state_exists`: if `δ + pE * e + d ≤ A`, there is a
  positive stock, energy supply, replacement investment and
  distribution satisfying full utilisation, exact replacement and
  the funds condition at zero human labour.
* `steady_state_requires_threshold` (NEGATIVE): if
  `A < δ + pE * e + d`, no positive stock with full utilisation,
  exact replacement, distribution at least `d * K` and the funds
  condition exists. Below the threshold, self-reproduction with
  that distribution is impossible in this layer, not merely
  unfinanced.
* `threshold_sharp`: the two directions meet -- the threshold
  condition is exactly the boundary between existence and
  non-existence at the stated distribution rate.
* `stock_path_constant`: a stock replaced exactly every period
  stays at its initial level for all periods, by induction.
* `distribution_bound`: in any such steady state the distribution
  rate satisfies `d ≤ A - δ - pE * e`; reproduction caps what can
  be distributed per unit of stock.
* `one_good_bridge`: by Stages 872--877 one-good arithmetic in
  `SelfReproduction.one_good_stock`, an input coefficient below one
  reproduces consumption with the stated stock, and at coefficient
  one positive consumption cannot be reproduced
  (`no_reproduction_one_good`) -- the same threshold shape in the
  earlier programme's terms.
* `witness_nonvacuous`: stated numbers above the threshold with an
  explicit steady state, and stated numbers below it.

**Built on.** Stage 872--877 (`SelfReproduction.one_good_stock`,
`no_reproduction_one_good`, `leontief_solution` -- reproduction as a
threshold on the input coefficient). Stages 1421--1425 in prose:
the bottleneck output form, replacement condition, energy
requirement and funds accounting joined here; their statements are
restated in this layer's variables rather than imported, so the
join is visible and checkable.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| productivity `A`, wear rate `δ` | existence of a positive steady state |
| energy intensity `e`, energy price `pE` | exact productivity threshold |
| distribution rate `d` per unit stock | cap on the distribution rate |
| bottleneck output form, zero labour | constancy of the replaced stock path |
| funds accounting of Stage 1425 | non-existence below the threshold |

**Status: PARTIAL.** A one-sector, zero-labour steady state with
exact replacement, paid energy and a positive distribution exists
exactly above the stated threshold, as proved. Household income
from the distribution, ownership of the stock, market clearing,
growth, shocks and governance are Milestones 23--29. This stage
proves the productive system can reproduce itself; it does not
prove anyone can live on it.

**Not claimed.** That any real productivity clears the threshold,
that the distribution reaches households, or any infinite-horizon
equilibrium of a complete economy.
