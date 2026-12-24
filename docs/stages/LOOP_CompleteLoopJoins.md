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

#### Primitives

- Owner, sector, compute and state component index types are given [I κ J P].
- There are finitely many I indices [Fintype I].
- Equality of I indices can be decided [DecidableEq I].
- There are finitely many κ indices [Fintype κ].
- There are finitely many J indices [Fintype J].
- There is at least one J index [Nonempty J].

#### Supplied, not derived

- Compute equilibrium parameters are given [par].
- The governance menu is given [menu].
- Domain bounds for the state are given [b].

### `kernel_recursive`

#### Primitives

- The state being tested is an endogenous state [s].
- Owner, sector, compute and state component index types are given [I κ J P].
- There are finitely many I indices [Fintype I].
- Equality of I indices can be decided [DecidableEq I].
- There are finitely many κ indices [Fintype κ].
- There are finitely many J indices [Fintype J].
- There is at least one J index [Nonempty J].

#### Supplied, not derived

- Compute equilibrium parameters are given [par].
- The governance menu is given [menu].
- Domain bounds for the state are given [b].

#### The object the theorem is about

- The state lies in the successor viability kernel [hs].

### `complete_start_in_kernel`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].
- There is at least one I index [Nonempty I].

#### Conditions on size

- Compute demand and discounted growth conditions hold, with fields listed under PriceCapacity [hCap].

### `clearing_at`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- Capital is a real number [K].
- Capital is positive [hK].
- Equality of J indices can be decided [DecidableEq J].

### `b1_loop_closes`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- Every owner patience is below one [hβ1].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].
- There is at least one I index [Nonempty I].
- Equality of J indices can be decided [DecidableEq J].

#### Conditions on size

- At every date, levy funding fits inside the share left after capital, `u * funding ≤ 1 - P.α` [hLevy].

#### Supplied, not derived

- The levy budget unit share is a real number [u].
- The disturbance at every date is supplied as one path [d].

### `w4_rent_upkeep`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- The date is a natural number [t].
- Replacement cost, upkeep, repair rate and band are real numbers [q δB r X].
- Replacement cost is positive [hq].
- Upkeep is nonnegative [hd].
- The band is nonnegative [hX].
- The repair rate is nonnegative [hr].
- There is at least one I index [Nonempty I].
- Equality of J indices can be decided [DecidableEq J].

### `b5_same_path`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- The date is a natural number [t].
- There is at least one I index [Nonempty I].

#### Supplied, not derived

- Depreciation is full, so old capital does not carry over [hδ].
- Common patience is a real number [b].
- Every owner patience equals the common patience [hβ].

### `b5_converges`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- There is at least one I index [Nonempty I].

#### Conditions on size

- Capital and compute shares sum below one, leaving a positive wage share [hαγ].

#### Supplied, not derived

- Depreciation is full, so old capital does not carry over [hδ].
- Common patience is a real number [b].
- Every owner patience equals the common patience [hβ].

### `b2_claim_price`

#### Primitives

- Owner, sector and compute index types are given [I κ J].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- The claim price is a real number [q].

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
