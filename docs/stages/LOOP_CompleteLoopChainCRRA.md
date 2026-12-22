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

- The economy primitives are given [P].
- The value `σ` is given [σ].
- The value `m M ρlo k` is given [m M ρlo k].
- The value `u` is given [u].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].
- The disturbance path is given [d].

#### Conditions on size

- Compute demand at unit cost fits capacity at the band top [hD].
- The levy share fits inside the wage share [hLevy].

#### group unsure

- The infinite horizon resource, band and uniform discount conditions hold [H].

### Bundled fields

#### `DemandAtBand`

##### Conditions on size

- Compute demand at unit cost at the band top fits total capacity [DemandAtBand.demand_fits].

#### `IHyp`

##### Conditions on size

- Lower band condition holds, expanded under Bot [IHyp.bot].
- Uniform discount bound is below one [IHyp.k_lt_one].
- Every discounted return factor in band is at most uniform bound [IHyp.hk].

##### group unsure

- Finite horizon conditions hold, expanded under CBase [IHyp.base].
