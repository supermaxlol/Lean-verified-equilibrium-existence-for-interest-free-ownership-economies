# Stage 1174: Joint goods/labour/compute clearing

Module: `formal/JointGoodsLabourComputeClearing.lean`
Namespace: `JointGoodsLabourComputeClearing`
Status: **PARTIAL** (11 audited declarations)

Earlier stages cleared one market at a time: Stage 1130 goods and capital
with compute absent, Stage 1137 compute with spending given, Stage 1155
compute across dates. This stage states one date at which goods, labour
and compute clear together. Households fund compute services at derived
spending `Mh` (Stage 1172 aggregate quantity `Mh / p`) and firms use the
same quantity as a productive input at their optimum `Cstar p` (Stage
1169), so joint clearing is the condition that the two demands agree,
with factor prices at marginal products (Stage 1167), the compute price
at zero-profit unit cost (Stage 1137, slack capacity), and the Stage 1171
resource constraint exhausting gross output.

**Supplied:** `A`, `α`, `γ`, state `K`, `L` (labour supply fixed), input
prices `q`, requirements `a`, household spending `Mh`. **Derived:** wage,
rent, slack-regime price, quantity, and all consistency identities.

## Results

- `joint_clearing_consistent` (headline): Euler exhaustion
  `w * L + r * K + p * C = Y`; factor incomes exhaust net output,
  `w * L + r * K = netOutput`; household spending is pinned to compute's
  Euler share, `Mh = γ * Y`; the split divides factor incomes,
  `cons + invG = w * L + r * K`; the priced input bill equals `Mh`
  exactly (Stage 1171 `resource_cost_identity_of_supplied_prices`). Spending, quantity and
  output cannot be chosen independently.
- `walras_redundancy`: given factor pricing and the compute bill equal
  to the resource cost, the goods leg holds exactly when the split
  divides factor incomes. One leg is redundant given the others.
- `price_regimes`: slack capacity gives `p = unitCost q a` and zero
  operator rent over the input bill; a binding-capacity price at or
  above unit cost leaves rent `(p - unitCost q a) * C ≥ 0`, strict
  above unit cost, and household quantity demand falls strictly in the
  price at fixed spending (Stage 1172 `demand_elasticity`). Dated
  dispatch form: Stage 1155 `price_regimes`.
- `labour_price_consistent`: at `γ = 0`, wage and rent are Stage 1005's
  `FactorPrices.wage`/`rent` and exhaustion is Stage 1005's `euler`.
  The boundary is `γ = 0`, not `C = 0` (Stage 1167 essentiality).
- `existence_conditional`: slack regime, positive state and unit cost,
  household spending consistent with derived demand
  (`Mh = γ * Y` at `Cstar (unitCost q a)`): clearing prices and split
  exist by explicit construction. The spending-consistency hypothesis
  is the equation Stage 1175's stationary path must satisfy every date.
- `price_unique_slack`: the slack price is pinned at unit cost; the
  operator split under cost ties remains non-unique (Stage 1154
  `ties_not_pinned`).
- `compute_raises_wage`: compute deepening and cheaper compute both
  raise the wage level (Stage 1170), complementarity in levels.
- `clearing_without_funding` (NEGATIVE): joint clearing does not fund
  investment: at zero saving and zero retained cash, Stage 1173's
  funding identity cannot hold for the clearing split. Clearing is not
  reproduction (cf. Stage 1155 `clearing_not_reproduction`).
- `price_cannot_clear_physical_shortage` (NEGATIVE): demand above total
  operator capacity admits no feasible dispatch at any price (Stage
  1154 `infeasible_above_capacity`); within the date it is backlog or
  rationing (Stages 1152, 1159).

- `joint_clearing_consistent_witness`: headline applied by name at one
  input with unit cost `1 / 2`, `A = K = L = C = 1`, `α = 1 / 4`,
  `γ = 1 / 2`, wage and rent `1 / 4`, `cons = invG = 1 / 4`,
  `p = Mh = 1 / 2`; `joint_clearing_consistent_NEGATIVE_dropping_hp`
  (NEGATIVE) is the same state with input price `-1 / 2`, so
  `p = Mh = -1 / 2` and `JointClearing` still holds, dropping only
  `hp : 0 < p`: factor payments plus the compute bill sum to `0`, not
  output. Backfill pair not compiled in this round; no CI verdict in
  evidence.

## Built on

Stage 1171 (`ResourceFeasible`, `netOutput`, `resource_cost_identity_of_supplied_prices`,
`resource_identity`), Stage 1167 (`Y`, `wageC`, `rentC`, `rC`,
`euler_augmented`), Stage 1169 (`Cstar`, `demand_derived`,
`marginal_at_cstar`, `cstar_pos`), Stage 1172 (`computeDemand`,
`demand_elasticity`), Stage 1170 (wage complementarity), Stage 1173
(`Funding`), Stage 1154 (`FeasibleDispatch`,
`infeasible_above_capacity`), Stage 1136 (`unitCost`), Stage 1137
(zero-profit price), Stage 1005 (`FactorPrices`).

## Status and limits

PARTIAL: joint consistency, Walras redundancy, price regimes and
conditional slack-regime existence are proved as stated, but labour
supply is fixed (chosen labour not claimed), existence is conditional
on the spending-consistency equation, binding-capacity prices are
characterised rather than derived from dispatch, and log utility with
full depreciation of goods capital is inherited. No general existence
claim. Stationarity is Stage 1175; the integrated equilibrium is Stage
1176. The witness/NEGATIVE backfill above is not compiled in this round
and has no CI verdict in evidence. Manifest, lakefile and axiom-log
entries follow CI confirmation.
