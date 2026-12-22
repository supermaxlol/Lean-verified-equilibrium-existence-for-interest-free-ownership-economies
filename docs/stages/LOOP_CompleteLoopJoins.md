# The interface map's joins on the complete core

Module: `CompleteLoopJoins.lean`. Label: **PROVED** for W3, W4, B1, B5 and the claim-price part
of B2. Reading each date's claim market as an instance of the two-date existence results is
PROVED in `CompleteLoopClaims.date_market_exists`. Author: Shehzad Ahmed.

The interface map (19 Dec) lists five joins that no stage delivered. Each is built here on the
complete cores, with a witness and a NEGATIVE.

| Join | Result | Content |
| --- | --- | --- |
| W3 | `kern_eq_successorKernel` | OWRV's kernel of the 1656 economy, read as an OWRV system (`escSys`), is exactly ESC's successor viability kernel (Stage 1324). |
| W3 | `kernel_recursive`, `w3_witness` | Every kernel state is OWRV-recursively viable; Stage 1656's witness state is. |
| W3 | `w3_NEGATIVE` | Stage 1656's zero-hours state is in the safe set and outside the kernel. |
| W3 | `complete_start_in_kernel` | The complete core's start is in its own OWRV kernel, derived from primitives rather than assumed. |
| B1 | `clearing_at` | At any positive capital the compute market clears at a unique price: unit cost exactly when demand at unit cost fits capacity, above it with positive rent otherwise. |
| B1 | `b1_loop_closes` | The complete core with a clearing price at every date, no capacity assumption (uses `CompleteLoopCore.loop_closes_quantities`). |
| B1 | `b1_witness` | Half capacity, where the old core had no complete path: the loop closes; the date-zero price is above unit cost; rent is positive. |
| B1 | `b1_pinned_price_NEGATIVE` | On that economy the price pinned at unit cost does not clear. |
| W4 | `w4_rent_upkeep` | Upkeep paid from each date's compute rent: Stage 1139's sustainability holds exactly when `δB ≤ r` and `q δB ≤ rent`; rent is positive exactly when capacity binds. |
| W4 | `w4_witness` | A project with positive upkeep equal to the binding date-zero rent is sustainable. |
| W4 | `w4_slack_NEGATIVE` | On a slack economy rent is zero at every date, so upkeep one is never sustainable. |
| B5 | `outY_power` | Output at firm-optimal compute is `Ã K^θ`, `θ = α/(1-γ)`. |
| B5 | `b5_same_path`, `b5_converges` | With `δ = 1` and one patience, the production core's capital path is Stage 1131's `Kp`; with `α + γ < 1` it converges to 1131's `Ks`. |
| B5 | `b5_unequal_patience_NEGATIVE` | With patience `1/8, 1/2` no single patience gives 1131's path. |
| B2 | `b2_claim_price` | Issuing at one unit of goods per claim, the issuer's choice is optimal only at claim price 1 (book value), where the claim return is the core's `g`. |
| B2 | `b2_NEGATIVE` | At any other claim price the issuer has no optimal issuance. |

Reversed choice: the compute price pinned at unit cost (with `PriceCapacity` to keep it
consistent). Old version's NEGATIVE: `CompleteLoopCore.complete_fails_without_capacity`.

## Assumptions

### `kern_eq_successorKernel`

#### Supplied, not derived

- The equilibrium parameters are given [par].
- The governance menu is given [menu].
- The domain bounds are given [b].

### `kernel_recursive`

#### Primitives

- The condition `ESCBookBudgetDynamics.EndogenousState I P J` holds [s].

#### Supplied, not derived

- The equilibrium parameters are given [par].
- The governance menu is given [menu].
- The domain bounds are given [b].
- The condition `s ∈ SuccessorViabilityKernel (P := P) par menu b` holds [hs].

### `complete_start_in_kernel`

#### Primitives

- The economy primitives are given [P].
- The primitives are regular [hP].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].

#### Conditions on size

- Demand at unit cost fits capacity and discounted growth is at most one [hCap].

### `clearing_at`

#### Primitives

- The economy primitives are given [P].
- The primitives are regular [hP].
- The value `K` is given [K].
- The condition `0 < K` holds [hK].

### `b1_loop_closes`

#### Primitives

- The economy primitives are given [P].
- The primitives are regular [hP].
- The condition `for every owner, P.β i < 1` holds [hβ1].
- The value `u` is given [u].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].
- The disturbance path is given [d].

#### Conditions on size

- The levy share fits inside the wage share [hLevy].

### `w4_rent_upkeep`

#### Primitives

- The economy primitives are given [P].
- The primitives are regular [hP].
- The value `t` is given [t].
- The value `q δB r X` is given [q δB r X].
- The condition `0 < q` holds [hq].
- The condition `0 ≤ δB` holds [hd].
- The condition `0 ≤ X` holds [hX].
- The condition `0 ≤ r` holds [hr].

### `b5_same_path`

#### Primitives

- The economy primitives are given [P].
- The primitives are regular [hP].
- The condition `P.δ = 1` holds [hδ].
- The value `b` is given [b].
- The condition `for every owner, P.β i = b` holds [hβ].
- The value `t` is given [t].

### `b5_converges`

#### Primitives

- The economy primitives are given [P].
- The primitives are regular [hP].
- The condition `P.δ = 1` holds [hδ].
- The value `b` is given [b].
- The condition `for every owner, P.β i = b` holds [hβ].

#### Conditions on size

- The condition `P.α + P.γ < 1` holds [hαγ].

### `b2_claim_price`

#### Primitives

- The value `I κ J` is given [I κ J].
- The economy primitives are given [P].
- The value `q` is given [q].

### Bundled fields

#### `PriceCapacity`

##### Conditions on size

- Every discounted growth factor is at most one [PriceCapacity.growth_bound].
- Compute demand at unit cost at starting capital fits total capacity [PriceCapacity.demand_fits].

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
