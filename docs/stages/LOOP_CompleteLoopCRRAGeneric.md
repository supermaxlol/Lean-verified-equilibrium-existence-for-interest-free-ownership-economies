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

- The economy primitives are given [P].
- The value `F` is given [F].
- The value `σ` is given [σ].
- The value `m M ρlo` is given [m M ρlo].
- The value `T` is given [T].

#### Conditions on size

- The lower band condition holds [hbot].

#### group unsure

- The finite horizon resource and band conditions hold [H].

### `crra_infinite_equilibrium`

#### Primitives

- The economy primitives are given [P].
- The value `F` is given [F].
- The value `σ` is given [σ].
- The value `m M ρlo k` is given [m M ρlo k].

#### group unsure

- The infinite horizon resource, band and uniform discount conditions hold [H].

### Bundled fields

#### `Bot`

##### Conditions on size

- Least saving from resources at lower edge stays above lower edge [Bot.bot].

#### `CBase`

##### Primitives

- Regular primitives hold, expanded under Regular [CBase.reg].
- Resources are positive, or capital and compute shares sum below one in production form [CBase.F_pos or αγ].
- Resources do not fall with capital, generic form [CBase.F_mono].
- Resources are continuous for positive capital, generic form [CBase.F_cont].
- Return per unit falls with capital, generic form [CBase.ret_anti].
- Every curvature is positive [CBase.σ_pos].
- No curvature equals one [CBase.σ_ne_one].

##### Conditions on size

- Lower capital edge is positive [CBase.m_pos].
- Lower edge is at most starting capital [CBase.m_le].
- Starting capital is at most upper edge [CBase.le_M].
- Resources at upper edge do not exceed upper edge [CBase.top].
- Lower saving factor bound is positive [CBase.ρlo_pos].
- Every discounted return factor in band is below one [CBase.hk].
- Every saving factor in band is at least lower bound [CBase.hρ].

#### `IHyp`

##### Conditions on size

- Lower band condition holds, expanded under Bot [IHyp.bot].
- Uniform discount bound is below one [IHyp.k_lt_one].
- Every discounted return factor in band is at most uniform bound [IHyp.hk].

##### group unsure

- Finite horizon conditions hold, expanded under CBase [IHyp.base].
