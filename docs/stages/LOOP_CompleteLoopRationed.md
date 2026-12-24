# Production when compute capacity binds

Module: `CompleteLoopRationed.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

Output is `outR K = min (outY K) (capY K)`: compute at unit-cost demand below the switch, at total
capacity above it. Resources `resR K = (1 - δ) K + α outR K`.

| Result | Content |
| --- | --- |
| `clearQ`, `outR_market` | The compute market's clearing quantity (B1) is `min (computeAt K) capacity`, and `outR` is output at that quantity. |
| `compute_share` | At the market price compute is paid its output share `γ outR` (Stage 1247 `clearing_identities`). |
| `resR_props` | `resR` is positive, increasing, continuous and falls per unit of capital. |
| `rationed_equilibrium` | CRRA owners in equilibrium forever on rationed output; at every date the compute market clears at the date's price, compute is paid its share, the rent is nonnegative and positive exactly when capacity binds, and it pays a Stage 1139 project's upkeep exactly when it covers it (W4). |
| `rationed_chain_closes` | The milestone chain on one path with rationed output: institution under disturbances, evidence, recognition, escrow by share, levy, wages, compute at the market price, rent, shares, governance, capital law, goods balance with compute paid at the market price. |
| `rationed_witness`, `rationed_chain_witness` | `witY` (capacity 16), curvature 2, band `[1/64, 256]`; capacity binds inside the band (positive rent at capital 256). |
| `pinned_price_fails_in_band_NEGATIVE` | At capital 256 there is no clearing at unit cost, so unrationed output is not feasible there. |

## Assumptions

### `clearQ`

#### Primitives

- Economy primitives meet the regularity conditions listed under Regular [hP].
- Capital is a real number [K].
- Capital is positive [hK].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Equality of J indices can be decided [DecidableEq J].

### `outR_market`

#### Primitives

- Economy primitives meet the regularity conditions listed under Regular [hP].
- Capital is a real number [K].
- Capital is positive [hK].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Equality of J indices can be decided [DecidableEq J].

### `compute_share`

#### Primitives

- Economy primitives meet the regularity conditions listed under Regular [hP].
- Capital is a real number [K].
- Capital is positive [hK].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Equality of J indices can be decided [DecidableEq J].

#### Conditions on size

- Capital and compute shares sum below one, leaving a positive wage share [hαγ].

### `resR_props`

#### Primitives

- Economy primitives meet the regularity conditions listed under Regular [hP].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].

#### Conditions on size

- Capital and compute shares sum below one, leaving a positive wage share [hαγ].

### `rationed_equilibrium`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Owner curvature is given for each owner [σ].
- Lower capital edge, upper capital edge, lower saving factor bound and uniform discount bound are real numbers [m M ρlo k].
- Equality of J indices can be decided [DecidableEq J].
- There is at least one I index [Nonempty I].

#### Conditions on size

- Capital and compute shares sum below one, leaving a positive wage share [hαγ].

#### Bundle, see its fields below

- The infinite horizon resource, band and uniform discount conditions hold [H].

### `rationed_chain_closes`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Owner curvature is given for each owner [σ].
- Lower capital edge, upper capital edge, lower saving factor bound and uniform discount bound are real numbers [m M ρlo k].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].
- Equality of J indices can be decided [DecidableEq J].
- There is at least one I index [Nonempty I].

#### Conditions on size

- Capital and compute shares sum below one, leaving a positive wage share [hαγ].
- At every date, levy funding fits inside the wage share, `u * funding ≤ 1 - P.α - P.γ` [hLevy].

#### Supplied, not derived

- The levy budget unit share is a real number [u].
- The disturbance at every date is supplied as one path [d].

#### Bundle, see its fields below

- The infinite horizon resource, band and uniform discount conditions hold [H].

### Bundled fields

#### `IHyp`

##### Conditions on size

- Lower band condition holds, expanded under Bot [IHyp.bot].
- Uniform discount bound is below one [IHyp.k_lt_one].
- Every discounted return factor in band is at most uniform bound [IHyp.hk].

##### Bundle, see its fields below

- Finite horizon conditions hold, expanded under CBase [IHyp.base].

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

#### `CBase`

##### Primitives

- Regular primitives hold, expanded under Regular [CBase.reg].
- Rationed resources are positive at positive capital [CBase.F_pos].
- Rationed resources do not fall when capital rises [CBase.F_mono].
- Rationed resources are continuous at positive capital [CBase.F_cont].
- Return per unit rationed capital does not rise when capital rises [CBase.ret_anti].
- Every owner curvature is positive [CBase.σ_pos].
- No owner curvature equals one [CBase.σ_ne_one].

##### Conditions on size

- Lower capital edge is positive [CBase.m_pos].
- Lower edge is at most starting capital [CBase.m_le].
- Starting capital is at most upper edge [CBase.le_M].
- Rationed resources at upper edge do not exceed upper edge [CBase.top].
- Lower saving factor bound is positive [CBase.ρlo_pos].
- Every discounted return factor in the band is below one [CBase.hk].
- Every saving factor in the band is at least the lower bound [CBase.hρ].

#### `Bot`

##### Conditions on size

- Least saving from rationed resources at lower edge stays above lower edge [Bot].
