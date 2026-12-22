# Workers may own claims (reversal 5, first part)

Module: `CompleteLoopWorkers.lean`. Label: **PROVED** and **NEGATIVE**, copied from the per-result labels below. Author: Shehzad Ahmed.

Reversed choice: workers hold no claims. A worker may buy claims out of net income and sell them
later, with no borrowing.

| Result | Label | Content |
| --- | --- | --- |
| `hand_to_mouth_optimal` | PROVED | With `β R_{t+1} y_t ≤ y_{t+1}` every date, consuming income is at least as good as every no-borrowing plan at every finite horizon. |
| `saving_strictly_better_NEGATIVE` | NEGATIVE | If `β R_1 y_0 > y_1`, saving at date 0 is strictly better at horizon two. |
| `workers_choose_no_claims` | PROVED | On `CompleteLoopCore`, no disturbances, strict levy bound, `β_w ≤ min β`: zero claims is the worker's choice. |
| `workers_choose_no_claims_production` | PROVED under the named income-growth condition | Production core. |
| `worker_witness` | witness | Worker patience `1/8` on the complete core's witness. |
| `patient_worker_saves_NEGATIVE` | NEGATIVE | Worker patience `9/10` strictly gains by saving. |

The joint fixed point when patient workers save is built in `CompleteLoopHouseholds.households_close` and `CompleteLoopSavingWorkers.saving_workers_close`.

## Assumptions

### `hand_to_mouth_optimal`

#### Primitives

- The value `β` is given [β].
- The value `y R c F` is given [y R c F].
- The condition `0 < β` holds [hβ].
- The condition `at every date, 0 < y t` holds [hy].
- The condition `at every date, 0 < R t` holds [hR].
- The value `T` is given [T].

#### Supplied, not derived

- The condition `at every date, β * R (t + 1) * y t ≤ y (t + 1)` holds [hgrow].
- The supplied consumption and claims plan is feasible [hF].

### `workers_choose_no_claims`

#### Primitives

- The economy primitives are given [P].
- The primitives are regular [hP].
- The value `u` is given [u].
- The starting institutional state is given [x0].
- The value `βw` is given [βw].
- The condition `0 < βw` holds [hβw].
- The value `T` is given [T].
- The value `c F` is given [c F].

#### Conditions on size

- The levy share fits inside the wage share [hLevy].
- The condition `for every owner, βw ≤ P.β i` holds [hle].

#### Supplied, not derived

- The supplied consumption and claims plan is feasible [hF].

### `workers_choose_no_claims_production`

#### Primitives

- The economy primitives are given [P].
- The value `u` is given [u].
- The starting institutional state is given [x0].
- The disturbance path is given [d].
- The value `βw` is given [βw].
- The condition `0 < βw` holds [hβw].
- The condition `at every date, 0 < prodIncome P u x0 d t` holds [hpos].
- The condition `at every date, 0 < Rt P t` holds [hR].
- The value `T` is given [T].
- The value `c F` is given [c F].

#### Supplied, not derived

- The condition `at every date, βw * Rt P (t + 1) * prodIncome P u x0 d t ≤ prodIncome P u x0 d (t + 1)` holds [hgrow].
- The supplied consumption and claims plan is feasible [hF].

### Bundled fields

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
