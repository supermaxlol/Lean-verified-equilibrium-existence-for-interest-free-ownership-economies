# CRRA owners in equilibrium for any resource function

Module: `CompleteLoopCRRAGeneric.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

The finite-horizon (Brouwer) and infinite-horizon (diagonal subsequence, Tannery) CRRA equilibrium
of `CompleteLoopCRRAProduction` and `CompleteLoopCRRAInfinite`, stated for any resource function
`F` that is positive, increasing, continuous on `(0, ∞)` and falls per unit of capital (fields of
`CBase`). The proofs are those two files' with `res P` replaced by `F`. Instances: the production
core's `res P`; rationed output `CompleteLoopRationed.resR P`.

## Assumptions

### `crra_production_equilibrium`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- The resource function from capital to next resources is given [F].
- Owner curvature is given for each owner [σ].
- Lower capital edge, upper capital edge and lower saving factor bound are real numbers [m M ρlo].
- The horizon is a natural number [T].

#### Conditions on size

- Least saving from resources at the lower edge stays above the lower edge [hbot].

#### Bundle, see its fields below

- The finite horizon resource and band conditions hold [H].

### `crra_infinite_equilibrium`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- The resource function from capital to next resources is given [F].
- Owner curvature is given for each owner [σ].
- Lower capital edge, upper capital edge, lower saving factor bound and uniform discount bound are real numbers [m M ρlo k].

#### Bundle, see its fields below

- The infinite horizon resource, band and uniform discount conditions hold [H].

### Bundled fields

#### `Bot`

##### Conditions on size

- Least saving from resources at lower edge stays above lower edge [Bot].

#### `CBase`

##### Primitives

- Regular primitives hold, expanded under Regular [CBase.reg].
- Resources are positive at positive capital [CBase.F_pos].
- Resources do not fall when capital rises [CBase.F_mono].
- Resources are continuous at positive capital [CBase.F_cont].
- Return per unit capital does not rise when capital rises [CBase.ret_anti].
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

#### `IHyp`

##### Conditions on size

- Lower band condition holds, expanded under Bot [IHyp.bot].
- Uniform discount bound is below one [IHyp.k_lt_one].
- Every discounted return factor in band is at most uniform bound [IHyp.hk].

##### Bundle, see its fields below

- Finite horizon conditions hold, expanded under CBase [IHyp.base].

#### `GBase`

Added after these lists were made: `CBase` without `top`. Same fields otherwise. `CBase.toG` drops `top`.

#### `RHyp`

Added after these lists were made: the infinite-horizon limit's conditions, with no lower band.

- Uniform discount bound is below one [RHyp.k_lt_one].
- Every discounted return factor in band is at most uniform bound [RHyp.hk].
- Finite horizon conditions without `top` hold, expanded under GBase [RHyp.base].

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
