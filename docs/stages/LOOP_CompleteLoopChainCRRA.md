# The milestone chain with CRRA owners

Module: `CompleteLoopChainCRRA.lean`. Label: **PROVED** with slack compute capacity and
disturbances that respect the levy bound. Author: Shehzad Ahmed.

`crra_chain_closes`: one path with CRRA owners facing the production core's changing return
forever (`CompleteLoopCRRAInfinite`) and, at every date, Events, Evidence, Recognition, Contracts
(escrow by share summing to the levy), Financing, Production (factor payments, compute at unit
cost), Household income (wages less levy, nonnegative), Saving (infinite-horizon CRRA optimum),
Ownership, Governance (K_I, OWRV kernel), Settlement (capital law, goods balance).

- `crra_chain_witness`: capacity-64 witness, curvature 2, any disturbance path without cost surges.
- `crra_chain_cost_surge_NEGATIVE`: a cost surge every date breaks the levy bound for every `u > 0`;
  workers' net wage turns negative.

## Assumptions

### `crra_chain_closes`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Owner curvature is given for each owner [σ].
- Lower capital edge, upper capital edge, lower saving factor bound and uniform discount bound are real numbers [m M ρlo k].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].

#### Conditions on size

- Compute demand at unit cost at the band top fits total capacity [hD].
- At every date, levy funding fits inside the wage share, `u * funding ≤ 1 - P.α - P.γ` [hLevy].

#### Supplied, not derived

- The levy budget unit share is a real number [u].
- The disturbance at every date is supplied as one path [d].

#### Bundle, see its fields below

- The infinite horizon resource, band and uniform discount conditions hold [H].

### Bundled fields

#### `DemandAtBand`

##### Conditions on size

- Compute demand at unit cost at the band top fits total capacity. This is the whole definition, not a field [DemandAtBand P M].

#### `IHyp`

##### Conditions on size

- Lower band condition holds, expanded under Bot [IHyp.bot].
- Uniform discount bound is below one [IHyp.k_lt_one].
- Every discounted return factor in band is at most uniform bound [IHyp.hk].

##### Bundle, see its fields below

- Finite horizon conditions hold, expanded under CBase [IHyp.base].

#### `CBase`

##### Primitives

- Regular primitives hold, expanded under Regular [CBase.reg].
- Capital and compute shares sum below one, leaving a positive wage share [CBase.αγ].
- Every owner curvature is positive [CBase.σ_pos].
- No owner curvature equals one [CBase.σ_ne_one].

##### Conditions on size

- Lower capital edge is positive [CBase.m_pos].
- Lower edge is at most starting capital [CBase.m_le].
- Starting capital is at most upper edge [CBase.le_M].
- Resources at upper edge do not exceed upper edge [CBase.top].
- Lower saving factor bound is positive [CBase.ρlo_pos].
- Every discounted return factor in the band is below one [CBase.hk].
- Every saving factor in the band is at least the lower bound [CBase.hρ].

#### `Bot`

##### Conditions on size

- Least saving from production resources at lower edge stays above lower edge [Bot].

#### `Regular`

##### Primitives

- Every patience is positive [Regular.β_pos].
- Productivity is positive [Regular.A_pos].
- Capital share is positive [Regular.α_pos].
- Capital share is below one [Regular.α_lt_one].
- Depreciation is at most one [Regular.δ_le_one].
- Starting capital is positive [Regular.K0_pos].
- Starting ownership shares are positive [Regular.x0_pos].
- Starting ownership shares sum to one [Regular.x0_sum].
- Labour supply is positive [Regular.Lbar_pos].
- Compute share is positive [Regular.γ_pos].
- Compute share is below one [Regular.γ_lt_one].
- Unit compute cost is positive [Regular.unitCost_pos].
- Compute capacities are nonnegative [Regular.cap_nonneg].

##### Conditions on size

- Total compute capacity is positive [Regular.cap_pos].
