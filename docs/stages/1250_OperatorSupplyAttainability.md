# Stage 1250: OperatorSupplyAttainability — supply attainability in the slack regime

**Status: PARTIAL.** Wave 11 eliminates Stage 1244's supplied
`DateConsistency` clause by clause. This stage closes the
operator-supply clause in the slack regime: identical operator
technology, price equal to common unit cost, capacities defined
from the state stock. Integrated in v2.31, compiled in the library; CI compiles the integrated library. Manifest, lakefile and axiom-log entries follow CI
confirmation. No complete-economy claim is made.

## What is proved

Stage 1242's clearing context supplies capacities, costs,
requirements, input prices and input supply as free fields, and
Stage 1244 assumes an attainable dispatch at every date. Here the
operator fields are defined from parameters and state, and
attainability is derived under a named capacity-adequacy condition.

- `OperatorData`: the five operator fields (capacity, cost,
  requirements, input prices, input supply) as a partial structure.
  No placeholder values are introduced for the household, funding
  and goods fields later stages construct; assembly into a full
  clearing context belongs to the assembly stage.
- `capOf`: equal split of the state compute stock,
  `s.Kc / card J`. This is an aggregate capacity definition, not a
  claim that the register distributes serviceable hardware equally.
- `operatorDataOf`: operator data derived from parameters, state
  and a compute quantity — equal-split capacities, common unit
  cost, common requirements and input prices, input supply exactly
  covering the quantity.
- `supplyInterval`: the exact aggregate supply interval at a price,
  `[∑_{c j < p} cap j, ∑_{c j ≤ p} cap j]`, with classical
  decidability for the filters recorded in the module.
- `cap_total_and_register`: equal-split capacities are
  non-negative at a non-negative stock and aggregate exactly to
  `s.Kc`; under Stage 1237 `Coherent` the aggregate is the register
  stock `r.Kreg t`. Stage 1153 `register_capacity_consistency`
  applies when the per-operator serviceable bound
  `capOf s j ≤ r.serviceable j t` is supplied. Aggregate coherence
  alone does not imply that per-operator bound.
- `slack_supply_attainable`: at `p = unitCost par.q par.a`, with
  identical requirements, non-negative firm demand and capacity
  adequacy `Cstar … p ≤ s.Kc`, the equal split of demand is a Stage
  1239 supply best response aggregating to `Cstar`, input use is
  exact, merit order at the price is vacuous, dispatch is feasible,
  and Stage 1155 `ClearsAt` holds at spending `p * Cstar`. Positive
  unit cost is explicit because `ClearsAt` is a spending form. This
  discharges the attainable-dispatch interface in the slack regime.
- `capacity_adequacy_necessary` (NEGATIVE): if `s.Kc < Cstar … p`
  at unit-cost price `p`, no supply best response at any price at
  or above unit cost aggregates to demand, and below unit cost
  supply is identically zero. The zero-stock case with positive
  demand is included. Adequacy is an invariant-domain condition
  whose preservation is deferred, not a per-date derivation.
- `heterogeneous_interval_exact`: for general requirements and
  input prices, aggregate attainability by a supply best response
  holds exactly on `supplyInterval`. Sufficiency is the
  proportional fill of the tied group, proved as a convex
  combination of the strict-below and weak-below endpoint fills
  using Stage 1239 convexity. With shared-input feasibility
  supplied, the selection is a feasible merit-order dispatch and
  Stage 1154 `aggregate_identities` gives input slack and the
  dispatch-cost identity. Without it, Stage 1154
  `merit_order_can_be_infeasible` remains the boundary: merit order
  by unit cost can violate a binding shared input while a feasible
  dispatch exists at higher cost.
- `slack_not_entry_stable` (NEGATIVE): an active operator priced
  exactly at unit cost in a Stage 1157 entry equilibrium must have
  non-positive salvage, so positive salvage makes slack clearing
  exit-unstable; the hysteresis band leaves activity
  history-dependent. Long-run capacity `M / (c + u)` (Stage 1163)
  and finite-operator Nash capacity
  `M * (card J - 1) / (card J * (c + u))` (Stage 1161), strictly
  below the long-run total, are cited as steady-state comparisons
  at supplied spending and holding charge — not per-date
  attainability at a predetermined stock. The slack price is
  operating unit cost only; the holding/replacement charge is not
  in it.
- `unit_cost_pos_condition`: under non-negative input prices and
  requirements, unit cost is positive exactly when some input has
  `0 < par.q k * par.a k`. Stage 1237 `ParamsValid` supplies the
  non-negativity but not the strict contribution; positivity is a
  named parameter strengthening for the invariant domain. If every
  contribution is zero, unit cost is zero.

## Supplied versus derived

Supplied: parameters; the state stock `s.Kc`; a nonempty finite
operator set; labour and the Stage 1169 demand quantity `Cstar`;
non-negativity of that quantity; capacity adequacy; positive unit
cost where the spending form is used; the per-operator register
bound where register consistency is used; heterogeneous
requirements and input prices in the boundary theorem; entry cost,
salvage, holding charge and spending in the comparison theorem.

Derived: capacity, cost, requirement, input-price and input-supply
fields; aggregate capacity identities; the exact supply interval
and its proportional-fill sufficiency; slack-regime attainability
with input feasibility, merit order and clearing form; necessity
of adequacy; the entry-stability boundary; the exact unit-cost
positivity condition.

## Deviations and corrections, recorded

- Stage 1247 is not in `formal/` at drafting time, so the supply
  interval is defined and proved here rather than imported from
  the audit stage. If Stage 1247 lands first, this stage's
  interval should be identified with it rather than duplicated.
- The design allowed a partial operator-data structure instead of
  a full clearing context with placeholder fields. That option is
  taken: `OperatorData` carries only the five operator fields.
- Equal-split capacity is aggregate-coherent with the register
  under `Coherent`, but it is not automatically a per-operator
  split of serviceable stock. The register leg therefore carries
  the per-operator bound as an explicit hypothesis.
- `ClearsAt` needs positive price and is stated at spending
  `p * Cstar`; adequacy alone does not supply either. Both are
  named in `slack_supply_attainable`.
- Non-negativity of `Cstar` is explicit. It follows from Stage
  1169 positivity hypotheses in the intended regime, but those
  hypotheses belong to the invariant domain, not to this stage.

## Not claimed

Heterogeneous supply elimination beyond the exact interval
condition; vector input-price formation; shared-input shadow-price
existence; entry, exit or capacity choice as equilibrium outcomes
at a predetermined stock; preservation of capacity adequacy;
metering truth; identity uniqueness in the world; any number
about a real economy.

## Priority 1 and 3 fix

Witness added. `heterogeneous_interval_exact_witness` applies the interval headline at one operator type. Unit cost and capacity two are concrete. Demand one is attainable. Status remains PARTIAL.

## Stricter audit fix

`heterogeneous_interval_exact_witness` already applied the headline by name. `heterogeneous_interval_hcap_necessary` drops only `hcap`: capacity is minus one, price two, demand minus one lies in the interval, and no supply best response exists. Corrected count: 12 axiom-printed declarations (8 theorems). Not compiled in this round; CI is the verdict. Status remains PARTIAL.
