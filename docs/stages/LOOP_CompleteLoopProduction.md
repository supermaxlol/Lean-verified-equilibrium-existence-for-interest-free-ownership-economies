# Complete core with the price leg's production (reversal 7)

Module: `CompleteLoopProduction.lean`. Label: **PROVED** (log owners). Author: Shehzad Ahmed.

Reversed choice: output as the reduced form `A K`. Output is now the price leg's own
`Y = A K^α L^(1-α-γ) C*^γ` at firm-optimal compute. Factor payments are marginal products
(`factor_payments`): capital `α Y`, labour `(1-α-γ) Y`, compute bill `γ Y`.

| Result | Content |
| --- | --- |
| `capital_band` | Under `Band m M` (primitive), capital stays in `[m, M]`. Only monotone output is used. |
| `dated_value` | Dated log value constants `a_t = ∑ β^k c_{t+k}` exist and satisfy `a_t = c_t + β a_{t+1}`. |
| `dated_bellman` | Consuming `(1-β) W` attains the dated value; nothing does better, at any return. |
| `loop_closes_production` | All links; price clears; saving equals investment; goods balance with the compute bill; workers' net consumption nonnegative; owners' dated Bellman; issuance at book value; 1181 concentration. |
| `prod_joint_fixed_point` | Unique fixed point of the joint map, satisfying the conclusion. |
| `production_witness` | Patience `1/8, 1/2`, `A = 16`: output `16 K^(2/3)`, band `[1, 64]`, capital 64 then 40, return changes. |
| `production_fails_without_demand_bound` | Capacity 15: price fails at date 0. |
| `production_fails_without_levy_bound` | Levy above the wage bill. |
| `ak_income_not_marginal_product_NEGATIVE` | Old choice: `α A K = 512` against marginal product `128`. |

## Assumptions

### `loop_closes_production`

#### Primitives

- The economy primitives are given [P].
- The primitives are regular [hP].
- The condition `for every owner, P.β i < 1` holds [hβ1].
- The value `m M` is given [m M].
- The value `u` is given [u].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].
- The disturbance path is given [d].

#### Conditions on size

- Capital starts in the band and the band is preserved [hB].
- Compute demand at unit cost fits capacity at the band top [hD].
- The levy share fits inside the wage share [hLevy].

### `prod_joint_fixed_point`

#### Primitives

- The economy primitives are given [P].
- The primitives are regular [hP].
- The condition `for every owner, P.β i < 1` holds [hβ1].
- The value `m M` is given [m M].
- The value `u` is given [u].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].
- The disturbance path is given [d].

#### Conditions on size

- Capital starts in the band and the band is preserved [hB].
- Compute demand at unit cost fits capacity at the band top [hD].
- The levy share fits inside the wage share [hLevy].

### Bundled fields

#### `Band`

##### Conditions on size

- Lower capital edge is positive [Band.m_pos].
- Lower edge is at most starting capital [Band.m_le].
- Starting capital is at most upper edge [Band.le_M].
- Saving from resources at upper edge stays below upper edge [Band.top].
- Saving from resources at lower edge stays above lower edge [Band.bot].

#### `DemandAtBand`

##### Conditions on size

- Compute demand at unit cost at the band top fits total capacity [DemandAtBand.demand_fits].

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
