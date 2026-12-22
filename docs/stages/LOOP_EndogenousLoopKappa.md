# Loop gaps on the 1771 core: kappa level, household optimality, fixed capacity

Module: `EndogenousLoopKappa.lean` (`formal/`). Builds on `EndogenousLoopGaps.lean`
and `EndogenousLoopClosure.lean`, both unchanged. Author: Shehzad Ahmed.

## One root

The 1771 capital law `K' = x̄β g K`, read owner by owner, is the infinite-horizon
log optimum: owner `i` holds wealth `W_i = x_i g K` and keeps `β_i` of it
(Stage 258 `saver_bellman_eq`, Stage 1257 `weights_derived_log`). The 1771
ownership update saves `β/(1+β)` of dividends, the two-period optimum (Stage 1786).
The two disagree under unequal patience. The settlement draw per unit of capital
of each type is exactly `α A (κ*_i - β_i/(1+β_i))` (`typeDraw_eq_wedge`).

## Summary

| Gap | Result on the 1771 core | Label |
| --- | --- | --- |
| Kappa level | `κ*_i = (β_i g - (1 - δ))/(α A)` is the one rate profile making new saving equal investment at every capital and interior distribution (`settlement_exact_iff_pinned`). | PROVED |
| Adopted level `β/(1+β)` | Differs from `κ*` for every type when `δ = 1` (`adopted_kappa_not_pinned_NEGATIVE`); new saving falls strictly short of investment at every date (`adopted_kappa_underfunds`). | NEGATIVE |
| Household optimality, aggregate | Next capital is the sum of log-optimal savings `β_i W_i` at any `δ ≤ 1` (`capital_law_sums_optimal_saving`); each owner's choice attains the log saver's value at return `g` (`owner_bellman`). | PROVED |
| Household optimality, individual | The 1771 successor equals the optimal shares `saveStep β x` exactly under equal patience (`successor_optimal_iff_equal_patience`, `optimal_path_iff`). | NEGATIVE under unequal patience |
| Fixed-capacity settlement, fixed costs | With a funding floor of one unit and fixed capacity, no dated retention policy avoids the knife edge (`policy_stock_fails_when_shrinking`, `knife_edge_forced_any_policy`). | NEGATIVE |
| Fixed-capacity settlement, indexed funding | With funding at most `φ` of the dividend pool and `RetentionCovers`, the loop closes with fixed capacity, off the knife edge (`settlement_of_indexed_funding`, `loop_closes_fixed_capacity_indexed`). | PROVED under an event condition |

## Witnesses and NEGATIVEs

- `shrinkPar`: patience `1/4` and `1/2`, `A = 2`, `α = 1/2`, `δ = 1` (`g = 1`), capacity one.
- `kappa_household_witness`: pinned rates `1/4, 1/2`; adopted `1/5, 1/3`; exact settlement at
  the pinned profile; saving short of investment at every date; the capital law is the sum of
  optimal savings; the successor is not the optimal step.
- `indexed_witness`: every type has `β g < 1`, capital at most `10000 (1/2)^t`, a zero-cost
  institution, and the fixed-capacity loop closes.
- `loop_fails_without_indexed_funding` (drops indexed funding only): the canonical institution
  draws 400 units every date and the loop fails from every start stock and buffer.

## Honest reading

On the Stage 1862 institution funding is `4 * adminCost`, a fixed amount. With positive costs
the indexed condition holds only where capital stays bounded below, which with fixed capacity is
the knife edge. Indexing costs to output is a model change, made in `CompleteLoopCore`.
Workers hold no claims on this core; Stage 1131's NEGATIVE stands.

## Assumptions

### `settlement_exact_iff_pinned`

#### Primitives

- There is at least one I index [Nonempty I].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- Saving rate out of dividends is given for each owner [k].

### `capital_law_sums_optimal_saving`

#### Primitives

- There is at least one I index [Nonempty I].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- The date is a natural number [t].

### `owner_bellman`

#### Primitives

- There is at least one I index [Nonempty I].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- Every owner patience is below one [hβ1].
- The date is a natural number [t].
- The owner being tested is one owner in the index type [i].

### `successor_optimal_iff_equal_patience`

#### Primitives

- There is at least one I index [Nonempty I].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- Capital is a real number [K].
- Capital is positive [hK].
- Ownership shares are given for each owner [x].
- Every ownership share is positive [hx].
- Ownership shares sum to one [hxsum].

### `knife_edge_forced_any_policy`

#### Primitives

- There is at least one I index [Nonempty I].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- The owner being tested is one owner in the index type [i].
- The retention share at every date is given [r].
- The funding multiple at every date is given [f].
- Starting retained stock is a real number [R0].

#### Conditions on size

- Every other household is less patient than the tested owner [hmax].
- Retention never exceeds one [hr].
- The funding multiple is at least one at every date [hfloor].
- The dated price has slack capacity [hPrice].


#### Supplied, not derived

- Policy stock is never negative [hstock].
### `loop_closes_fixed_capacity_indexed`

#### Primitives

- There is at least one I index [Nonempty I].
- Economy primitives are given, including patience, technology, shares, starting capital and starting ownership [P].
- Economy primitives meet the regularity conditions listed under Regular [hP].
- Starting retained stock and its capacity bound are real numbers [R0 B].
- Starting retained stock is nonnegative [hR0].
- Starting retained stock fits its capacity bound [hR0B].
- The starting institutional state is given [x0].
- The starting institution is viable [hx0].
- The indexed funding share is a real number [φ].

#### Conditions on size

- Retention covers each draw plus the indexed share per dividend unit [hcov].

- Compute demand and discounted growth conditions hold, with fields listed under PriceCapacity [hCap].
- Saving stays within investment [hD].

#### Supplied, not derived

- The disturbance at every date is supplied as one path [d].
- Funding at every date is at most the indexed share times the dividend pool [hidx].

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
