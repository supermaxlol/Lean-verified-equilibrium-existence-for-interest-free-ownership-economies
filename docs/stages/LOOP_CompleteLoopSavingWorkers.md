# Saving workers on the production path

Module: `CompleteLoopSavingWorkers.lean`. Label: **PROVED** (full depreciation). Author: Shehzad Ahmed.

Every household has log patience, starting claims and a labour share. It values its future net
wages at the coming returns (human wealth) and saves out of claims plus human wealth. Output is the
rationed output of `CompleteLoopRationed`, so the compute market clears at every capital level. The
return changes every date. The levy share follows the institution's funding, which a cost surge
raises.

With full depreciation capital income is the share `a_t = α/(1-γ-λ_t)` of the resources left to
households. The economy then splits. Wealth shares move by patience alone, and the ratio of
resources to wealth has a closed form. Only the starting shares depend on human wealth, through one
linear equation with one root.

| Result | Content |
| --- | --- |
| `log_plan_optimal` | A log saver whose wealth grows at patience times the return does at least as well, up to `β^T/(1-β)`, as any plan with no borrowing, under any changing return. |
| `humanWealth_fixed_point` | Gate D: the starting ratio `v_0` is the unique fixed point of the map that human wealth induces. |
| `saving_workers_close` | `SavingProps`: capital positive; claims clear and start at `x0_j K0`; budgets; consumption `(1-β_j)` of wealth; wealth grows at `β_j R_{t+1}`; human wealth is the value of net wages and nonnegative; optimality at every horizon; goods balance with the levy and compute at the market price; no borrowing under `PatientLabour` with a levy share that never falls. |
| `saving_chain_closes` | `SavingChain` at every date: events, evidence, recognition, escrow by ownership share, levy financing, compute clearing with its rent, positive net wages, budgets, optimality, claims clear and never negative, the institution in K_I, goods balance. |
| `lamI_mono` | The levy share never falls along the institution's path: a cost surge only raises administrative cost. |
| `saving_witness` | `witY`, levy rate `1/3200`, no cost surge, all labour with patience `1/2`: `SavingProps` and `SavingChain` hold, `v_0 = 15/17`, and the worker's claims rise from 32 to `112/3` at date 1. |
| `impatient_worker_borrows_NEGATIVE` | Drop `PatientLabour` (labour with patience `1/8`): the optimal plan holds negative claims at date 2. |

Not built: depreciation below one, and the mixed case where impatient workers sit at the
no-borrowing limit while others save.

## Assumptions

### `log_plan_optimal`

#### Primitives

- Patience is a real number [β].
- Patience is positive [hβ].
- Patience is below one [hβ1].
- The horizon is a natural number [T].

#### Supplied, not derived

- The return on claims at every date is supplied to the theorem [R].
- Income at every date is supplied to the theorem [y].
- The return on claims is positive at every date [hR].

#### Defines the plan being compared

- The household plan has total wealth at every date, and its consumption is `(1 - β) * Om t` [Om].
- The household plan claims at every date are given [Fs].
- Total wealth is positive at every date [hOm].
- Total wealth next date equals patience times next return times total wealth [hgrow].
- Consumption `(1 - β) * Om t` plus next claims equals return on claims plus income [hbs].
- Return on claims never exceeds total wealth [hcap].
- Compared consumption at every date is given [c].
- Compared claims at every date are given [F].
- Compared claims start at the log plan starting claims [hF0].
- Compared claims are never negative, so the plan does not borrow [hFn].
- Compared consumption is positive before the horizon [hc].
- Before the horizon, compared consumption plus next claims equals return on claims plus income [hb].

### `humanWealth_fixed_point`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Labour shares are given for each household [ℓ].
- The human wealth value being tested is a real number [v].

#### Supplied, not derived

- The levy share at every date is supplied as one path [lam].

#### Bundle, see its fields below

- The saving worker regularity, depreciation, labour and levy conditions hold [h].

### `saving_workers_close`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Labour shares are given for each household [ℓ].

#### Supplied, not derived

- The levy share at every date is supplied as one path [lam].

#### Bundle, see its fields below

- The saving worker regularity, depreciation, labour and levy conditions hold [h].

### `saving_chain_closes`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Labour shares are given for each household [ℓ].
- The starting institutional state is given [x0].
- The levy budget unit share is nonnegative [hu].
- The starting institution is viable [hx0].

#### Supplied, not derived

- The levy budget unit share is a real number [u].
- The disturbance at every date is supplied as one path [d].
- Labour sits only with most patient households [hPL].

#### Bundle, see its fields below

- The saving worker regularity, depreciation, labour and levy conditions hold [h].

### Bundled fields

#### `PatientLabour`

##### Supplied, not derived

- Every household with labour is most patient, `∀ j, 0 < ℓ j → ∀ k, P.β k ≤ P.β j` [PatientLabour P ℓ].

#### `SHyp`

##### Primitives

- Regular primitives hold, expanded under Regular [SHyp.reg].
- Every patience is below one [SHyp.β_lt_one].
- Labour shares are nonnegative [SHyp.ℓ_nonneg].
- Labour shares sum to one [SHyp.ℓ_sum].

##### Conditions on size

- Levy share is nonnegative at every date [SHyp.lam_nonneg].
- Capital, compute and levy shares sum below one at every date [SHyp.lam_lt].

##### Supplied, not derived

- Depreciation is full [SHyp.δ_one].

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
