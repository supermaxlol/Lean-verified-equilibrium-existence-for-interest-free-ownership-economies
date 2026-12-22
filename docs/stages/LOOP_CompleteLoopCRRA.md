# Complete core with CRRA owners (reversal 6)

Module: `CompleteLoopCRRA.lean`. Label: **PROVED** on the complete core at a constant return.
Author: Shehzad Ahmed.

Reversed choice: log utility only. Each owner has curvature `σ_i > 0` and saves
`s_i = (β_i g^(1-σ_i))^(1/σ_i)` of wealth (Stage 1178 `savingShare`).

| Result | Content |
| --- | --- |
| `crra_owner_choice` | Saving `s` attains the CRRA Bellman value `A* W^(1-σ)/(1-σ)`; no saving fraction in `(0,1)` does better (Stage 768 `T_hom`, `next_Astar`). |
| `crra_loop_closes` | The complete core at saving fractions `s` (`crraPar`): every `CompleteLoopCore` conclusion, unique joint fixed point, `0 < s_i < 1`, log owners keep `β_i`, positive consumption, CRRA optimality, CRRA Euler equation every date. Ownership goes to the largest `s_i`. |
| `crra_witness` | Patience `1/4, 1/2`, curvature `2, 1`, `g = 1`: both save half. |
| `crra_fails_without_kappa_bound` | Drops `β g^(1-σ) < 1`: `s = 1`, consumption zero. |
| `log_rule_breaks_crra_euler_NEGATIVE` | Old choice: the log rule breaks the Euler equation when `σ ≠ 1`, `β g ≠ 1`. |

CRRA with a changing return is built in `CompleteLoopCRRAProduction.crra_production_equilibrium`, `CompleteLoopCRRAInfinite.crra_infinite_equilibrium` and `CompleteLoopChainCRRA.crra_chain_closes`.

## Assumptions

### `crra_owner_choice`

#### Primitives

- The value `σ β R W` is given [σ β R W].
- The condition `0 < σ` holds [hσ].
- The condition `σ ≠ 1` holds [hσ1].
- The condition `0 < β` holds [hβ].
- The condition `0 < R` holds [hR].
- The condition `0 < W` holds [hW].

#### Conditions on size

- The condition `β * R ^ (1 - σ) < 1` holds [hk].

### `crra_loop_closes`

#### Primitives

- The economy primitives are given [P].
- The primitives are regular [hP].
- The value `σ` is given [σ].
- The condition `for every owner, 0 < σ i` holds [hσ].
- The value `u` is given [u].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].
- The disturbance path is given [d].

#### Conditions on size

- The condition `for every owner, P.β i * growth P ^ (1 - σ i) < 1` holds [hk].
- Demand at unit cost fits capacity and discounted growth is at most one [hCap].
- The levy share fits inside the wage share [hLevy].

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
