# Stage 1350: Network clearing and bottlenecks

**Status: PARTIAL.** Milestone 7 (general productive economy).
Map row: partial — 1159 rationing, 1160 tied rents, 1203
propagation; gap is supply-chain clearing with rent allocation
in a general network. This stage proves the join for a serial
Leontief chain and cites the general-network propagation leg
beside it; merging rent allocation into the general
input-output matrix remains open, as does general shadow-price
existence beyond Stage 1160's named `ShadowPriceExistence`
interface.

## Model

Nodes `J`; node `j` supplies `requirement j` per unit of final
output against `capacity j`; spending chases final output;
final demand is split into priority classes. A `Clearing` is
output feasible at every node and maximal, price exhausting
spending, nonnegative node rents summing requirement-weighted
to the price and zero at slack nodes, and a Stage 1159 priority
allocation of output among classes. Bottleneck decides how
much is served, priority who is served, rent only where
capacity binds.

## Results

- `clearing_output_unique`: output pinned by maximality both
  ways, price pinned as spending over output, allocation pinned
  class by class (1159 `priority_alloc_unique`). Rent split is
  the one thing clearing leaves free.
- `clearing_total_rent`: total node rent is exactly spending,
  each node's rent payment `rent j * capacity j` in
  `[0, spending]` — chain form of 1160
  `tied_rent_total_pinned`.
- `clearing_shortfall`: total shortfall is total demand minus
  output floored at zero, concentrated below the first short
  class (1159 `shortfall_conservation` cited). The chain fixes
  the size of the shortfall; priority only distributes it.
- `clearing_exists_of_binding`: positive feasible maximal
  output binding at a positive-requirement node clears by
  formula — price spending/output, rent concentrated on the
  binding node, water-filling allocation. No compactness, no
  duality.
- `capacity_drop_propagates`: capacity loss at a binding node
  cuts feasible output by at least loss/requirement, and when
  demand already exceeds output, total class shortfall rises
  by at least the same amount. Local loss reappears downstream
  as unserved demand, quantified.
- `cited_propagation_and_local`: 1203 `propagation_multiplier`
  and `local_viability_not_system_viability`, 1160
  `tied_rent_total_pinned` and `rent_accounting_identity`,
  cited whole.

## NEGATIVE

`rent_split_not_pinned_NEGATIVE`: two tied binding nodes allow clearings
with identical output, price and allocation giving all rent to
either node, total rent spending under both, every convex
combination of rent vectors also clearing. Clearing determines
total bottleneck rent, nothing about its division between tied
owners; the split is an institutional assignment, not an
equilibrium implication. Companion boundary cited from 1203:
node-by-node solvency does not imply zero system shortfall —
local clearing is not network clearing.

## Witness (two tied nodes)

Capacities 2, 4; requirements 1, 2; both bind at output 2;
spending 6, price 3; two classes demanding 3/2 each, served
3/2 and 1/2, total shortfall 1; total rent 6 under either
split, rents (3, 0) against (0, 3/2); halving node 2 capacity
to 2 caps output at 1 and raises total shortfall to at least
2. `witness_two_node` exhibits all of it.

## Supplied vs derived

Supplied: node capacities and requirements, spending, priority
order and class demands; in `clearing_exists_of_binding`, a
positive maximal feasible output binding at a named node; in the
cited matrix leg, the network matrix and its productivity.
Derived: uniqueness of output, price and allocation; total rent
pinned at spending; exact shortfall and its concentration;
existence at a binding bottleneck; quantified propagation of a
binding node's capacity loss; the tied-split NEGATIVE.

## Built on / not claimed

Built on Stage 1159 (`ComputeCapacityRationing`), Stage 1160
(`TiedBottleneckRentAllocation`), Stage 1203
(`ComputeNetworkShockPropagation`), cited as proved there.
Not claimed: clearing with rents on a general input-output
matrix with cycles/intermediate demand (the map gap, narrowed
to the serial chain), a rent-allocation rule for tied nodes,
substitution, endogenous network formation, capacity choice,
fairness floors, welfare ranking of rationing rules, derived
priority order/demands/requirements/capacities, or any number
about a real supply chain.

CI risk: stage is integrated, integrated in v2.32; no local oleans,
so the integration build and axiom harvest are the first full
compiler check. Main risks are the cited-bundle restatements in
`cited_propagation_and_local` matching their sources exactly and
the witness `norm_num`/`fin_cases` computations.

## Priority 1 and 3 audit

`clearing_headline_witness` now applies uniqueness, total rent and shortfall to the two tied node clearings. `rent_split_not_pinned_NEGATIVE` keeps the same chain and varies only the rent split.

## Backfill audit (2026-12-21)

Pair already present, so no Lean change in this round and no
`Witness1350` module exists or was added.
`clearing_headline_witness` (with `witness_two_node` on
`twoNodeChain`) applies `clearing_output_unique`,
`clearing_total_rent` and `clearing_shortfall` by name at the
two tied nodes; `rent_split_not_pinned_NEGATIVE` is the
same-model NEGATIVE, holding output, price and allocation fixed
while the rent split varies. Label checked: PARTIAL in both the
formal header and this note, retained and not upgraded.
Count by plain read: 12 declarations, each with a qualified
`#print axioms` line. Not compiled in this round; this audit is
a plain-read check only and the CI/lane verdict remains the
compiler verdict.
