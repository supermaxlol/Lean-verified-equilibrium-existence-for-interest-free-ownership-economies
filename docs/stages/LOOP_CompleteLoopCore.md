# The complete loop core (model change)

Module: `CompleteLoopCore.lean` (`formal/`). Label: **PROVED** on this core.
Built beside the 1771 core; `EndogenousLoopClosure`, `EndogenousLoopGaps` and
`EndogenousLoopKappa` are unchanged and stay as the record. Author: Shehzad Ahmed.

## Reversed modelling choices

| # | Old choice | Replaced by | Why it blocked a complete core | Old version's NEGATIVE |
| --- | --- | --- | --- | --- |
| 1 | Saving rate `β/(1+β)` of dividends (Stage 1786, 17 Dec) | Pinned rate `κ*` | New saving never equals investment under unequal patience | `adopted_kappa_not_pinned_NEGATIVE`, `adopted_kappa_underfunds`, `settlement_forces_equal_patience_NEGATIVE` |
| 2 | Existing claims valued at the dividend pool in the share update (Stage 1791) | Book value `(1 - δ) K` | Individual ownership was not the owners' optimal plan | `successor_optimal_iff_equal_patience` |
| 3 | Institution funded by a retained rate on owners' dividends | Levy on wages set each date to the maintenance funding | A dividend levy lowers the owners' return, so the capital law is not the after-levy optimum | `dividend_levy_capital_law_NEGATIVE` |
| 4 | One budget unit read as one unit of output (fixed amounts) | One budget unit is the share `u` of current output | With fixed capacity and a positive funding floor the knife edge was forced | `knife_edge_forced_any_policy`, `loop_fails_without_indexed_funding`, `gaps_force_knife_edge` |

Further reversals in their own modules: 5 workers may own claims (`CompleteLoopWorkers`),
6 CRRA owners (`CompleteLoopCRRA`), 7 output from the price leg's production (`CompleteLoopProduction`).

## The core

Shares follow the Stage 1181 step at patience (`compX`, reusing `sharePath`); capital the 1771
law (`compK`). Every other coordinate is read off (`compState`): dividends, wage, unit-cost
price, ballot, saving rate `κ*`, levy equal to real funding.

## Results

- `loop_closes_complete` (PROVED): from regular primitives with patience below one, the fixed-capacity
  price condition `PriceCapacity`, a viable institutional start and the levy bound
  `u f_t ≤ 1 - α`, one path satisfies every link; the price clears; new saving equals investment;
  goods balance; workers' net consumption is nonnegative; every owner consumes `(1 - β_i) W_i`,
  attains the log saver's value and moves to `g β_i W_i`; the share update is issuance at book
  value (`issuance_at_book_value`); ownership concentrates on a uniquely most patient type.
  No knife edge.
- `loop_closes_quantities` (PROVED): every conclusion above except the price holds with no
  `PriceCapacity`; `loop_closes_complete` is this plus `compPath_price`. Dated prices when
  capacity binds are in `CompleteLoopJoins` (B1).
- `joint_fixed_point` (PROVED, Gate D on this core): the joint map has exactly one fixed point,
  and it satisfies the whole conclusion. No kernel selection, no supplied outcome field.

## Witness and NEGATIVEs

- `complete_witness`: `shrinkPar`, `u = 1/1000`, the canonical institution drawing 400 units
  every date. Every type has `β g < 1`, capital at most `10000 (1/2)^t`, unique fixed point,
  loop closes.
- `complete_fails_without_levy_bound` (drops the levy bound): `u = 1`; workers' net consumption
  is negative at date zero.
- `complete_fails_without_capacity` (drops `PriceCapacity`): capacity `1/2`; the price fails at
  date zero.
- `free_map_not_unique_NEGATIVE` (drops the anchor at the primitives): two distinct fixed points.

## Assumptions

### `loop_closes_quantities`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- Every owner patience is below one [hβ1].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].

#### Conditions on size

- At every date, levy funding fits inside the share left after capital, `u * funding ≤ 1 - P.α` [hLevy].

#### Supplied, not derived

- The levy budget unit share is a real number [u].
- The disturbance at every date is supplied as one path [d].

### `loop_closes_complete`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- Every owner patience is below one [hβ1].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].

#### Conditions on size

- Compute demand and discounted growth conditions hold, with fields listed under PriceCapacity [hCap].
- At every date, levy funding fits inside the share left after capital, `u * funding ≤ 1 - P.α` [hLevy].

#### Supplied, not derived

- The levy budget unit share is a real number [u].
- The disturbance at every date is supplied as one path [d].

### `joint_fixed_point`

#### Primitives

- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- Every owner patience is below one [hβ1].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].

#### Conditions on size

- Compute demand and discounted growth conditions hold, with fields listed under PriceCapacity [hCap].
- At every date, levy funding fits inside the share left after capital, `u * funding ≤ 1 - P.α` [hLevy].

#### Supplied, not derived

- The levy budget unit share is a real number [u].
- The disturbance at every date is supplied as one path [d].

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
