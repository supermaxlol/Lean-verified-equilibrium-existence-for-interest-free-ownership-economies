# The milestone chain on one path of the complete production core

Module: `CompleteLoopChain.lean`. Label: **PROVED** for the chain on the production core with
log owners, slack compute capacity and disturbances that respect the levy bound. Author: Shehzad Ahmed.

| Link | Where it holds on the path |
| --- | --- |
| Events | The date's disturbance strikes the institution, then the maintenance action responds (Stage 1862). |
| Evidence | `KEvidence` every date: provenance sound (1814), admissible under the recognition rulebook (1815); evidence renewed each date. |
| Recognition | The recognition gate specification is the starting one at every date (`spec_instPath`) and interoperable with the financing gate (1850). |
| Contracts | The levy is escrowed in each owner's name by ownership share; escrow claims sum to the levy (`prodPathE`). Paid from wages, so owners' consumption is unchanged. |
| Financing | Levy = share `u` of output times the maintenance funding, `4 × adminCost`. |
| Production to Settlement | `loop_closes_production`: output from the price leg, factor payments, log-optimal owners, issuance at book value, ballot = shares, institution in K_I and the OWRV kernel, saving = investment. |
| Workers | Workers may own claims; under income growth holding none is optimal. |

- `chain_closes` (PROVED): all of the above on one path.
- `chain_witness`: `witY` at `u = 1/2000` under every disturbance path with no cost surge.
- `cost_surge_NEGATIVE`: a cost surge every date doubles funding every date; for every `u > 0`
  the levy bound fails and no path has the production properties.

The Lean docstring lists three pieces as not on this path. Each now has its own chain:
CRRA owners in `CompleteLoopChainCRRA` (`crra_chain_closes`), binding compute capacity in
`CompleteLoopRationed` (`rationed_chain_closes`), and saving workers on rationed output with a
changing return and varying funding in `CompleteLoopSavingWorkers` (`saving_chain_closes`, full
depreciation). The three are separate chains: one path with CRRA owners and saving workers together
is not built.

## Assumptions

### `chain_closes`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- Every owner patience is below one [hβ1].
- Lower and upper capital band edges are real numbers [m M].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].

#### Conditions on size

- Capital band condition holds, with fields listed under Band [hB].
- Compute demand at unit cost at the band top fits total capacity [hD].
- At every date, levy funding fits inside the wage share, `u * funding ≤ 1 - P.α - P.γ` [hLevy].

#### Supplied, not derived

- The levy budget unit share is a real number [u].
- The disturbance at every date is supplied as one path [d].

### Bundled fields

#### `Band`

##### Conditions on size

- Lower capital edge is positive [Band.m_pos].
- Lower edge is at most starting capital [Band.m_le].
- Starting capital is at most upper edge [Band.le_M].
- For every owner, patience times resources at upper edge stays at or below upper edge [Band.top].
- For every owner, patience times resources at lower edge stays at or above lower edge [Band.bot].

#### `DemandAtBand`

##### Conditions on size

- Compute demand at unit cost at the band top fits total capacity. This is the whole definition, not a field [DemandAtBand P M].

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
