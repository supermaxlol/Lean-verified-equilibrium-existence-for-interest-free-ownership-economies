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

- The index set has the stated finite or nonempty structure [[DecidableEq J]].
- The economy primitives are given [P].
- The value `σ` is given [σ].
- The value `m M ρlo` is given [m M ρlo].
- The value `T` is given [T].

#### Conditions on size

- The lower band condition holds [hbot].

#### group unsure

- The finite horizon resource and band conditions hold [H].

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
