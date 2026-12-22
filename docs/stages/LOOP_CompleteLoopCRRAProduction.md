# CRRA owners in equilibrium on the production core

Module: `CompleteLoopCRRAProduction.lean`. Label: **PROVED** at every finite horizon; the
infinite-horizon limit is `CompleteLoopCRRAInfinite`. Author: Shehzad Ahmed.

On the production core the return `R_t = res(K_t)/K_t` changes with capital. CRRA owners'
saving fractions depend on future returns, and the returns depend on the capital their saving
builds. Existence comes from Brouwer's theorem (Stage 1277 `brouwer_interface`) on the capital
path `K_1..K_T` in the box `[m, M]^T`. Owners consume all wealth at the horizon; at each earlier
date their saving fraction is Stage 768's one-step optimum (`CompleteLoopCRRADated.step_bellman`).

| Result | Content |
| --- | --- |
| `retK_anti` | With `α + γ < 1` the return falls with capital (uses `outY_power`). |
| `Phi_mem`, `Phi_contOn` | The saving-out-of-resources map sends the box into itself and is continuous on it. |
| `fixed_point_exists` | A fixed point in the box, by Brouwer. |
| `crra_production_equilibrium` | At every horizon `T`: capital in `[m, M]`; capital law (saving equals investment, claims at book value); shares positive and summing to one; every owner's saving fraction optimal at every date at the equilibrium return; terminal value `W^{1-σ}/(1-σ)`; compute market clears at every date (B1). |
| `crra_production_witness` | `witY` with `σ = 2` for both owners, band `[1/64, 512]`, `ρlo = 1/16`. |
| `crra_production_fails_without_bot_NEGATIVE` | Same economy with lower edge `64`: every `CBase` condition holds, the lower band fails, and at horizon one no equilibrium path stays in `[64, 512]`. |

Conditions (`CBase` plus `Bot`): regular primitives, `α + γ < 1`, `σ_i > 0`, `σ_i ≠ 1`,
`m ≤ K0 ≤ M`, `res(M) ≤ M`, and on returns between `res(M)/M` and `res(m)/m`:
`β_i R^{1-σ_i} < 1` and `ρ_i ≥ ρlo > 0`; lower band `m ≤ ρlo/(1+ρlo) res(m)`.

## Assumptions

### `crra_production_equilibrium`

#### Primitives

- Equality of J indices can be decided [DecidableEq J].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Owner curvature is given for each owner [σ].
- Lower capital edge, upper capital edge and lower saving factor bound are real numbers [m M ρlo].
- The horizon is a natural number [T].

#### Conditions on size

- Least saving from resources at the lower edge stays above the lower edge [hbot].

#### Bundle, see its fields below

- The finite horizon resource and band conditions hold [H].

### Bundled fields

#### `Bot`

##### Conditions on size

- Least saving from production resources at lower edge stays above lower edge [Bot].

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
