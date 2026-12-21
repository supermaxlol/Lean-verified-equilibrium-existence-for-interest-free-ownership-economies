# Stage 1153 — HeterogeneousComputeOperators

**Status: PARTIAL.** Operator technology, frontier, supply regimes and bounds are exact
for the stated requirements, prices and capacities, but prices are given, capacities are
inherited from the register, and no allocation, clearing or entry is derived. Dispatch
is Stage 1154, clearing 1155, entry 1157, strategic behaviour 1158, tied rents 1160,
capacity choice 1163.

## What changes

Stage 1137 has many operators but one technology and no capacity limit. Here each
operator `j` has its own input requirements `a j k`, dated capacity `cap j t` bounded by
its serviceable register stock (Stage 1148), and unit cost `c j = ∑ k, q k * a j k` at
common input prices. Requirements are not dated; capacity is. Scalar productivity is
the proportional special case (`a j k = a₀ k / θ j`), not a separate model.

## Results

- `frontier_cost`, `frontier_unique` — feasible output `Q` costs at least `c j * Q`,
  attained only by the proportional plan (Stage 1136 cited at `a := a j`).
- `supply_regimes`, `supply_strict` — at price `p`: produce at capacity if `c j < p`
  (binding-capacity regime Stages 1136/1137 cannot state), nothing if `p < c j`,
  indifference at `p = c j`; strict off the optimum.
- `capacity_rent` — binding-regime rent `(p - c j) * cap j t`; relaxing capacity by
  `ε` adds exactly `(p - c j) * ε`; at `p ≤ c j` extra capacity is worth nothing.
- `aggregate_cost` — `∑ j, c j * Q j = ∑ k, q k * (∑ j, a j k * Q j)`; requirements do
  not factor out of the operator sum.
- `cost_order_bounds` — total cost between `cmin * Qtot` and `cmax * Qtot`, strictly
  below the top when a cheaper operator produces.
- `cheaper_operator_dominates` — merit-order inclusion: positive production at
  non-negative profit requires `c j ≤ p`; the cheaper operator is at capacity in every
  maximising plan, the dearer loses money on positive output.
- `identical_recovers_1137` — one technology plus non-binding capacities recover Stage
  1137 exactly (`outputs_clear`, `inputs_clear`, `zero_profits` cited by name).
- `proportional_productivity` — scalar productivity corollary.
- `equal_cost_split_free` (NEGATIVE) — equal costs with heterogeneous capacities still
  do not pin the split; same total output, same total cost.
- `cheapest_cannot_serve_all` (NEGATIVE) — cheapest capacity below required output
  forces another producer and cost strictly above `c j₀ * Qtot`.
- `frontier_cost_witness` — `frontier_cost` applied by name at price `3`,
  requirement `2`, capacity `10`, output `4`, input plan `8` (frontier bound
  attained, `6 * 4 ≤ 3 * 8`).
- `frontier_cost_NEGATIVE_dropping_feasible` (NEGATIVE) — same prices and
  output with input plan `4`, dropping only the `Feasible` component of the
  named hypothesis `hF : FeasibleOp a cap j t Q X`; the frontier bound fails.
- `register_capacity_consistency` — capacities aggregate to at most `Kreg t`; no
  feasible allocation exceeds the register stock.

## Supplied versus derived

Supplied: operator/input sets, requirement matrix, common input prices, dated
capacities with the register bound, output price and allocations where stated.
Derived: unit costs and order, feasible sets, frontier with uniqueness, supply regimes,
capacity rent, aggregate accounting, cost bounds, merit-order inclusion, Stage 1137
recovery, both NEGATIVE boundaries, register consistency.
Not derived: allocation/dispatch, clearing, price formation, entry/exit, strategic
behaviour, rationing, tied-rent allocation, capacity choice, rent ownership.


Backfill evidence: `frontier_cost_witness` and `frontier_cost_NEGATIVE_dropping_feasible` added in this round (15 audited declarations in the formal file, up from 13); not compiled and no CI verdict in this evidence. Label aligned to the formal header (**PARTIAL**), no mismatch, no upgrade.

## Built on

Stage 1136 `JointComputeFactorChoice` (`cost_bound`, `joint_unique`, `joint_optimal`,
`profit_prop`, `no_production`), Stage 1137 `ComputeIndustryGE` (recovered), Stage 1148
`ComputeAssetRegister` (`Register.serviceable`, `Register.Kreg`). Nothing re-proved.
