# Stage 1320: EndogenousFactorPriceClearing — prices formed by supply, demand and resources

File: [`formal/EndogenousFactorPriceClearing.lean`](../../formal/EndogenousFactorPriceClearing.lean) (15 audited declarations, matching 15 `#print axioms` lines; imports `JointGoodsLabourComputeClearing`, `OperatorBestResponseCorrespondence`, `IntegratedNetwork`). Label: **PARTIAL**, aligned with the formal header; not upgraded. The witness/NEGATIVE pair was already present, so no formal change was made in this backfill round; not compiled in this round and no CI verdict in evidence.

**Status: PARTIAL.** Milestone 1 price leg. The compute price,
wage, rent, quantity, household spending and regime are derived
from primitives; input prices, capacities, factor quantities and
identical operator technology remain supplied. Draft, not yet
compiled; CI compiles the integrated library. Manifest, lakefile and
axiom-log entries follow CI confirmation.

## Objective

The base had factor prices at marginal products (1167), firm
demand from profit maximisation (1169), joint clearing in the
slack regime with price pinned at unit cost by a structure field
(1174 `JointClearing.price_cost`, `price_unique_slack`), the
excess-demand map around that pin (1242), Walras accounting
(1243), the degenerate-box audit of the supplied boundary-sign
route (1247), and derived date consistency at the pinned price
(1255). Price consistency was everywhere supplied or pinned;
no stage formed the price from supply against demand. This stage
does, and subsumes the consolidation item "endogenous prices for
1079 via the 1242 clearing map" as the 1079 instance below.

## What is proved

- `FactorPriceClearing`: resource feasibility (1171), factor
  prices at marginal products (1167), firm-optimal quantity
  (1169), household spending paying for the quantity, supply best
  response at identical technology (1239 `supplyBR`) aggregating
  to the quantity. No price-floor, regime or spending clause is
  a field; each field own line, own type.
- `clearing_price_floor`: price below unit cost is impossible —
  supply shuts down (1239 characterisation) against positive firm
  demand. The floor is a theorem.
- `clearing_regimes`: every clearing is slack (price = unit
  cost, zero rent, quantity within capacity) or binding (price
  strictly above unit cost, every operator at capacity, quantity
  = total capacity, strictly positive rent). Scarcity is the only
  route above the pin.
- `clearing_identities`: Euler exhaustion, `Mh = γ * Y` derived
  (1174 `existence_conditional` supplied it as `hMh`), split =
  factor incomes + rent `(p - unitCost q a) * C`, marginal
  product of compute = price, positive wage and rent. The rent
  leg is the binding-regime addition to the 1243 Walras picture.
- `scarcity_price_exists`: demand at unit cost above total
  capacity ⇒ exactly one price above unit cost equates firm
  demand to total capacity (1239 continuity, 1169 vanishing and
  strict antitonicity, IVT).
- `clearing_of_price`: at a named price at/above unit cost with
  an aggregating supply best response, factor prices, split and
  spending are constructed (split divides net output evenly —
  constructed, not household-chosen, named in the status).
- `slack_clearing_joint`: slack clearing is 1174 `JointClearing`
  field by field; 1174 `joint_clearing_consistent` cited for its
  identities.
- `endogenous_clearing_exists` (headline): from primitives alone
  — `A, α, γ, K, L`, input prices/requirements with positive unit
  cost, non-negative capacities of positive total — wage, rent,
  price, quantity, split, spending and supply selection exist
  clearing goods, labour and compute, in whichever regime the
  primitives dictate (proportional fill in slack, full capacity
  at the scarcity price in binding).

## NEGATIVE

- `no_clearing_below_cost_or_capacity`: no clearing below unit
  cost; none at non-positive total capacity at any price. Price
  rations demand down to capacity; it does not create capacity
  (1174 `price_cannot_clear_physical_shortage`, 1155
  `price_cannot_create_capacity`).
- `clearing_price_unique`: at fixed primitives, clearing price,
  quantity and spending are unique. The 1247 degenerate box is
  determination, not an assumption: a supplied spending level
  other than `γ * Y` at the clearing quantity allows no clearing.
  Exact clearing pins price (at unit cost in slack, at the
  scarcity price in binding) — stated plainly, not dressed as a
  wide-box argument.
- `network_price_not_pinned_by_technology` (1079): network prices
  double when the supplied wage doubles, technology unchanged.
  `network_instance` cites 1079 `network_equilibrium`; the wage
  there is an input, here `wageC` is derived.

## Non-vacuity witness

`witness_clearing`: `A = 2`, `α = 1/4`, `γ = 1/2`, `K = L = 1`,
one input at unit price/requirement (unit cost `1`), one operator
of capacity `1/4`. Demand at unit cost is `1` (proved), so the
binding regime occurs: price `2`, quantity `1/4` at full
capacity, wage = rent = `1/4`, output `1`, spending `1/2`,
consumption `1/2`, goods investment `1/4`, rent `1/4 > 0`. All
hypotheses discharged at concrete values; not the slack pin.

## Supplied vs derived

Supplied: `A, α, γ`, factor quantities `K, L` (labour supply
fixed; chosen labour is 1318 binding), input prices `q` and
requirements `a` (identical technology; heterogeneous unit costs
and vector input-price formation open, 1348), operator
capacities (predetermined within the date), positive unit cost
and positive total capacity as hypotheses. Derived: wage, rent,
compute price in both regimes, quantity, household spending,
rent, regime, uniqueness. Constructed, not chosen: the
consumption/investment split. Not derived: input prices,
capacity, rent distribution to owners, next-date funding (1174
`clearing_without_funding` stands), household optimisation
behind the spending identity (1318/1321), dynamics.

## Imports and composes

Imports: 1174 `JointGoodsLabourComputeClearing`, 1239
`OperatorBestResponseCorrespondence`, 1079 `IntegratedNetwork`.
Composes/cites: 1174 (`JointClearing`,
`joint_clearing_consistent`), 1169 (`Cstar`, `cstar_pos`,
`demand_derived`, `marginal_at_cstar`,
`demand_strictAntiOn_price`, `demand_vanishes_high_price`), 1167
(`Y`, `wageC`, `rentC`, `rC`, `euler_augmented`, `output_pos`,
`prices_pos`), 1171 (`ResourceFeasible`, `resourceCostOf`), 1239
(`supplyBR`, `supplyBR_characterisation`,
`firmDemandBR_singleton_continuous`), 1136 (`unitCost`), 1079
(`network_equilibrium`; `SelfReproduction.vecMul`,
`SelfReproduction.Productive`). 1242/1243/1255 cited in prose
only, not imported; nothing about their objects restated.
Section-implicit citations supplied by name where the cited
module's type variables are not determined by the arguments
(`supplyBR_characterisation`, `firmDemandBR_singleton_continuous`
at `(J := J) (ι := κ)`; `joint_clearing_consistent` at
`(κ := κ)`; `network_equilibrium` at `(G := G)` with `A, π, w,
l, c` named). No `open scoped Classical` in this module; no
filter predicates stated, so the 1221/1229 instance-form trap
does not arise.

## Limits and open items

- Interface note for 1321: its draft assumes "price pinned at
  unit cost; genuine price formation beyond the pin not claimed".
  This stage keeps the pin as the slack regime (so 1321's slack
  instance is unchanged) and adds the binding scarcity regime;
  1321 should cite the regime disjunction rather than the pin
  alone where capacity may bind.
- Heterogeneous operator costs: with distinct unit costs the
  floor becomes a merit-order marginal cost (1154/1155) and the
  regime statement needs the supply interval (1247/1250); not
  claimed here.
- Household spending is derived as an identity, not yet bound to
  household optimisation at the derived price (1318/1321).
- Rent accrues as a residual; its distribution to owners and
  funding consequences are not derived here.
- One date only; no dynamics, no chosen labour, no endogenous
  input prices (1348).

## Risks

Not compiled; no local Lean toolchain, CI compiles the integrated library.
Signatures of every cited declaration were read in source.
Main fix-forward spots: definitional unfolding of
`HeterogeneousComputeOperators.unitCostOp` at identical
technology in the floor/regime/slack-fill arguments (expected to
unify with `unitCost q a` by beta/definition); anonymous
constructor flattening in `clearing_of_price` and the witness;
`set`-folded quantity in the slack branch of
`endogenous_clearing_exists`; IVT image-membership form in
`scarcity_price_exists` (pattern follows 1247
`crossing_price_unique`); witness `rpow` numerics
(`(1/4)^(1/2) = 1/2` via `Real.sqrt_eq_rpow`, `Cstar` values via
`Real.rpow_natCast`); `simp` closing the witness unit cost and
aggregate supply sum over `Fin 1`.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `endogenous_clearing_exists_witness` applies the headline at two operators with capacities `1 / 4` and `1 / 2`.

NEGATIVE. Three NEGATIVE theorems are present: `no_clearing_below_cost_or_capacity` (dropping the named positive-total-capacity hypothesis, and separately price at or above unit cost), `clearing_price_unique` (price/spending are not free supplied inputs), and `network_price_not_pinned_by_technology` (dropping a derived wage in the Stage 1079 network instance).

OPEN remainder. Network wage and markup remain supplied in the network instance.
