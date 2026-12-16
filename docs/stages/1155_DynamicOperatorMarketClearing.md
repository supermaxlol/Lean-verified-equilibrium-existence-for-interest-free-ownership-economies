# Stage 1155: DynamicOperatorMarketClearing


Status: **PARTIAL**. Clearing and solvency are supplied fields and hypotheses. Path existence is assembly from supplied clearing and solvency. It is not derived.
**Status: PARTIAL.** Dated equilibrium path defined and its identities,
price regimes, budget feeding, conditional/stationary existence and both
negative boundaries proved for the stated model; general existence (1244),
strategic bidding (1158) and household demand feedback beyond 1146 are not
claimed. Integrated in v2.31, compiled in CI.

## What it proves

- `ClearsAt`: one-date spending-mode clearing: demand `M / p` equals
  merit-order dispatch (1154), price at least marginal cost, equality under
  slack capacity. Physical (1152) mode kept separate.
- `DynamicEq`: equilibrium path as one structure over supplied economy
  parameters (dated costs, requirements, shared inputs, spending, hardware
  price, derived investment path `I`, serviceable stock path `serv`);
  fields tie clearing, capacity ≤ serviceable, additions summing to `I`,
  and operator budgets (1149) fed by receipts/input cost/capex.
- `clearing_identities`: dispatch sums to demand, receipts aggregate to
  spending, input requirements bounded, aggregate rent = spending −
  dispatch cost.
- `price_regimes`: slack regime price = marginal cost with no dispatched
  operator below cost; full regime demand = total capacity and price =
  spending / total capacity ≥ marginal cost. Dated form of 1133's regimes.
- `operator_budget_path`: horizon aggregate receipts = cumulative
  spending; aggregate capex = hardware bill for cumulative investment.
- `capacity_path`: total capacity within serviceable stock; dated capex
  exactly `q * I t`.
- `net_eq_rent`: operator net flow in rent form: the bridge 1156 consumes.
- `exists_path_of_per_date_dispatch`: conditional assembly, no cross-date
  fixed point (investment derived, allocation supplied; per-date dispatch
  existence inherited from 1154).
- `stationary_equilibrium_exists`: constant path from a one-date witness;
  not long-run equilibrium with entry (1164).
- NEGATIVE `clearing_not_reproduction`: zero rent every date plus
  recurring replacement capex exhausts cash in finite time.
- NEGATIVE `price_cannot_create_capacity`: demand above total capacity
  admits no clearing dispatch at any price; physical excess is backlog.

## Supplied vs derived

Supplied: costs/requirements, shared inputs, spending path (derived only
in 1146's setting), serviceable stock and investment paths (1148/1147 at
instantiation: kept as parameters `serv`/`I` rather than binding the full
1147 parameter list), additions allocation, non-market budget lines,
opening cash. Derived: everything listed above. Wages/maintenance sit
outside unit cost `c j t` as separate budget lines, stated in the module.

## Built on / not claimed

1154 `FeasibleDispatch`/`MeritOrder`/`infeasible_above_capacity`, 1149
`Budget`/`net`/`cash`/`Solvent`, 1152 `Schedule`, 1133 demand shape.
Not claimed: entry (1157), bidding (1158), rationing (1159), tied rents
(1160), optimal investment (1163), long-run equilibrium (1164), viability
(1156), general existence (1244), identical-cost recovery of 1133/1137 as a
separate theorem (full/slack regimes give its shapes; a named corollary
is integrated), tie multiplicity along the path.

## Compile risks (integrated stage)

- `price_regimes` full-regime algebra (`field_simp` then `linarith`) and
  the `hcap_ne` contradiction step may need reshaping.
- `clearing_identities` final `rfl` relies on `dispatchCost` unfolding
  definitionally.
- Implicit-argument unification in `infeasible_above_capacity.1 hD x`.
- Imports assume 1154/1149/1152 integrateds land under their integrated module
  names; `ComputeDemandClearing` is imported for the demand shape but no
  name from it is cited directly: drop if lint requires.
