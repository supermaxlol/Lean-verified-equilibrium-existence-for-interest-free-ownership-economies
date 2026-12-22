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

- The primitives are regular [hP].
- The value `K` is given [K].
- The condition `0 < K` holds [hK].

### `outR_market`

#### Primitives

- The primitives are regular [hP].
- The value `K` is given [K].
- The condition `0 < K` holds [hK].

### `compute_share`

#### Primitives

- The primitives are regular [hP].
- The value `K` is given [K].
- The condition `0 < K` holds [hK].

#### Conditions on size

- The condition `P.α + P.γ < 1` holds [hαγ].

### `resR_props`

#### Primitives

- The primitives are regular [hP].

#### Conditions on size

- The condition `P.α + P.γ < 1` holds [hαγ].

### `rationed_equilibrium`

#### Primitives

- The economy primitives are given [P].
- The value `σ` is given [σ].
- The value `m M ρlo k` is given [m M ρlo k].

#### Conditions on size

- The condition `P.α + P.γ < 1` holds [hαγ].

#### group unsure

- The infinite horizon resource, band and uniform discount conditions hold [H].

### `rationed_chain_closes`

#### Primitives

- The economy primitives are given [P].
- The value `σ` is given [σ].
- The value `m M ρlo k` is given [m M ρlo k].
- The value `u` is given [u].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].
- The disturbance path is given [d].

#### Conditions on size

- The condition `P.α + P.γ < 1` holds [hαγ].
- The levy share fits inside the wage share [hLevy].

#### group unsure

- The infinite horizon resource, band and uniform discount conditions hold [H].

### Bundled fields

#### `IHyp`

##### Conditions on size

- Lower band condition holds, expanded under Bot [IHyp.bot].
- Uniform discount bound is below one [IHyp.k_lt_one].
- Every discounted return factor in band is at most uniform bound [IHyp.hk].

##### group unsure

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
