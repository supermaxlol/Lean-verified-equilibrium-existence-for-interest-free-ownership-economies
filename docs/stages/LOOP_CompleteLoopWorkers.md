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

- Patience is a real number [β].
- Income and return paths are given [y R].
- Patience is positive [hβ].
- Income is positive at every date [hy].
- The return on claims is positive at every date [hR].
- The horizon is a natural number [T].

#### Supplied, not derived

- Next income is at least patience times next return times current income [hgrow].

#### Defines the plan being compared

- Compared consumption at every date is given [c].
- Compared claims at every date are given [F].
- Compared consumption and claims meet starting claims, no borrowing, positive consumption and the budget [hF].

### `workers_choose_no_claims`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- The starting institutional state is given [x0].
- Worker patience is a real number [βw].
- Worker patience is positive [hβw].
- The horizon is a natural number [T].

#### Conditions on size

- Starting levy funding fits below the share left after capital, `u * (4 * adminCost x0) < 1 - P.α` [hLevy].
- Worker patience is at most every owner patience [hle].

#### Supplied, not derived

- The levy budget unit share is a real number [u].

#### Defines the plan being compared

- Compared consumption at every date is given [c].
- Compared claims at every date are given [F].
- Compared consumption and claims meet starting claims, no borrowing, positive consumption and the budget [hF].

### `workers_choose_no_claims_production`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- The starting institutional state is given [x0].
- Worker patience is a real number [βw].
- Worker patience is positive [hβw].
- The horizon is a natural number [T].

#### Supplied, not derived

- The production return is positive at every date [hR].

- Production income is positive at every date [hpos].

- The levy budget unit share is a real number [u].
- The disturbance at every date is supplied as one path [d].
- Next production income is at least worker patience times next return times current production income [hgrow].

#### Defines the plan being compared

- Compared consumption at every date is given [c].
- Compared claims at every date are given [F].
- Compared consumption and claims meet starting claims, no borrowing, positive consumption and the budget [hF].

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

#### `Feasible`

##### Defines the plan being compared

- Compared claims start at zero [Feasible.start].
- Compared claims are never negative [Feasible.nonneg].
- Compared consumption is positive before the horizon [Feasible.cons_pos].
- Compared consumption plus next claims equals income plus return on claims before the horizon [Feasible.budget].
