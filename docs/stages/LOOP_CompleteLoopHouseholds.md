# Patient workers who save: the joint fixed point (reversal 5, second part)

Module: `CompleteLoopHouseholds.lean`. Label: **PROVED** when labour sits with the most patient
households; the mixed constrained case is not built. Author: Shehzad Ahmed.

Households have patience `β_j`, labour share `ℓ_j` and starting claims `x0_j K0`. They are log
savers who value their future net wages (human wealth). Human wealth depends on the capital path,
which depends on everyone's saving: a joint fixed point.

| Result | Content |
| --- | --- |
| `humanWealth_fixed_point` | Gate D for this economy: the value of the capital path solves `s = ∑ (g x0_j K0 + ℓ_j ω s)/den_j` uniquely. |
| `household_optimal` | Each household's plan beats every no-borrowing plan up to `β^T/(1-β)` at every horizon. |
| `patient_labour_no_borrowing` | If every household with labour is a most patient household, claims are never negative. |
| `households_close` | Capital from `K0`, positive, at most `K0`; claims clear; budgets; saving equals investment; goods balance with the levy; price clears; institution in K_I; consumption positive; optimality; no borrowing under `PatientLabour`. |
| `household_witness` | Worker with patience `9/10` and all the labour: claims rise from 1000 to `40500/19`. |
| `fails_without_patient_labour` | Patiences swapped: the worker borrows (claims `-3650` at date 1). |

## Assumptions

### `humanWealth_fixed_point`

#### Primitives

- There is at least one H index [Nonempty H].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Labour shares are given for each household [ℓ].
- The starting institutional state is given [s0].

#### Supplied, not derived

- The levy budget unit share is a real number [u].

#### Bundle, see its fields below

- The household regularity and levy conditions hold [h].

### `household_optimal`

#### Primitives

- There is at least one H index [Nonempty H].
- The household being compared is one household in the index type [j].
- The horizon is a natural number [T].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Labour shares are given for each household [ℓ].
- The starting institutional state is given [s0].

#### Supplied, not derived

- The levy budget unit share is a real number [u].

#### Defines the plan being compared

- Compared consumption at every date is given [c].
- Compared claims at every date are given [F].
- Compared claims start at household starting claims [hF0].
- Compared claims are never negative, so the plan does not borrow [hFn].
- Compared consumption is positive before the horizon [hc].
- Before the horizon, compared consumption plus next claims equals grown claims plus household net wage [hb].

#### Bundle, see its fields below

- The household regularity and levy conditions hold [h].

### `households_close`

#### Primitives

- There is at least one H index [Nonempty H].
- The starting institution is viable [hs0].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Labour shares are given for each household [ℓ].
- The starting institutional state is given [s0].

#### Conditions on size

- Every household discounted growth factor is at most one [hgb].
- Compute demand at unit cost at starting capital fits total compute capacity [hCap].

#### Supplied, not derived

- The levy budget unit share is a real number [u].

#### Bundle, see its fields below

- The household regularity and levy conditions hold [h].

### Bundled fields

#### `HReg`

##### Primitives

- Regular primitives hold, expanded under Regular [HReg.reg].
- Every patience is below one [HReg.β_lt_one].
- Labour shares are nonnegative [HReg.ℓ_nonneg].
- Labour shares sum to one [HReg.ℓ_sum].

##### Conditions on size

- Levy funding at the starting institution fits below the wage share, `u * phi s0 < 1 - P.α` [HReg.levy].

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
