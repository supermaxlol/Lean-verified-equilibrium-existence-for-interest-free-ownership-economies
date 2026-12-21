# Stage 1120: NetworkPrices (the network's return and wage, set by owners and a numeraire)

File: [`formal/NetworkPrices.lean`](../../formal/NetworkPrices.lean) (9 audited declarations; imports `IntegratedNetwork`, `OwnerTransition`). The witness backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Network price restrictions remain.

**Results.**

* `owners_stationary`: an owner following Stage 1116's rule at the constant gross return `1 + π` keeps wealth constant at every date exactly when `β (1 + π) = 1`. So the stationary return is `π = 1/β - 1`.
* `prices_unique`: with `(1 + π) A` productive, the price equations `p j = (1 + π) (p A) j + w l j` have at most one solution for each wage.
* `prices_scale`: prices are the wage times the labour-value prices `p₁` (the solution at `w = 1`).
* `wage_numeraire`: if the basket `d` has positive labour value, exactly one wage `w = 1 / (p₁ · d)` makes it cost one.
* `frontier`, `wage_falls`: a higher return raises labour values in every good, so the numeraire wage falls. This is the wage-return trade-off.
* `network_prices`: at `π = 1/β - 1` there is exactly one wage and one price vector with non-negative prices, the price equations and a unit-cost basket, and owners' wealth is constant. Stage 1079's income identity then holds at these prices.
* `zero_labour_value_no_numeraire_NEGATIVE` (NEGATIVE): with every other `network_prices` hypothesis kept, a basket with zero labour value cannot be made to cost one. The positive labour value hypothesis cannot be dropped.
* `network_prices_witness`: witness applying `network_prices` by name in the NEGATIVE's one-good model with labour per unit `1` instead of `0` (`β = 1 / 2`, basket one unit), so every hypothesis holds, owners' wealth is constant, and exactly one wage and price vector meet the price equations with a unit-cost basket. Backfill witness not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1116 (`polW`, `D`), Stage 876 (`ownership_prices`), Stage 1070 (`leontief_unique`), Stage 1078 (`output_mono_technology`), Stage 1079 (`income_identity`).


## Not claimed

Labour supply from households' hours inside the network. The path off the stationary state. That the numeraire's choice leaves real allocations unchanged.
