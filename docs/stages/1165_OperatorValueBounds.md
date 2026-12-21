# Stage 1165: Operator value bounds

Module: `formal/OperatorValueBounds.lean`
Namespace: `OperatorValueBounds`
Status: **PARTIAL** (aligned to the formal header; no upgrade).
Backfill witness/NEGATIVE below are not compiled and no CI verdict
is in evidence for them.

## Question

Stage 1138 priced one obsolescence shock to one stock; Stage 1148's register
tracks serviceable units by operator but not vintage composition; Stage 1153
gave operators distinct unit costs without capitalising them. What is an
operator worth when its stock mixes technology vintages, and what does a
technology wave do to that value?

## Model

Serviceable stock split by vintage `v`: stock `KcV v t`, running cost `u v`.
Unit value is Stage 1138's `V (u v) δ ρ p = (p - u v) / (δ + ρ)`; operator
value `Val t p = ∑ v, V (u v) δ ρ p * KcV v t`. Floored value
`ValFloor` floors each vintage at scrap value zero.

Supplied: vintage composition, running costs, `δ`, `ρ`, wave prices.
Derived: value bounds, wave-loss decomposition, scrapped-vintage exit,
book-value overstatement.

## Results (14 audited declarations)

- `value_bounds`: least/greatest vintage unit value times total stock bound
  operator value; composition moves value only inside the bounds.
- `value_eq_of_concentrated`, `value_recovers_single_vintage`: concentrated
  stock attains its vintage's bound; at the pre-shock competitive price value
  is `q * totalStock`, recovering Stage 1138 `value_before`.
- `cheaper_vintage_worth_more`: unit value antitone in running cost; scarcity
  gap between vintages is the cost gap capitalised, `(u w - u v) / (δ + ρ)`.
- `wave_loss_decomposition`, `wave_loss_pos`: wave loss is the sum of
  per-vintage losses and collapses to `totalStock * (p - p') / (δ + ρ)` —
  `V` has the same price slope for every vintage, so composition decides
  which units scrap, not the loss on units that keep running.
- `scrapped_vintage_exits`: post-wave price below running cost ⇒ floored unit
  value zero, zero contribution, book overstatement `q * KcV v t` (Stage 1138
  `negative_running_value_at_zero_scrap`, joining Stage 1148 `scrapped_units_must_retire`).
- `book_value_overstates_after_wave` (NEGATIVE): pre-wave book claims
  overstate post-wave value by exactly the wave loss; owners bear it by share
  (Stage 1126 `claims_conserve`); no reserve restores book value (Stage 1138
  `reserve_not_insurance`, cited).
- `diversification_cannot_zero_loss` (NEGATIVE): positive serviceable stock
  plus a price-cutting wave ⇒ strictly positive loss for every composition.
- `price_rise_no_wave_loss_NEGATIVE` (NEGATIVE): dropping the
  price-cut hypothesis `p' < p` reverses the sign. The same value
  difference is strictly negative. Positive loss fails.
- `register_value_bounds`: vintage split refining Stage 1148's register
  states the bounds on `Kreg t` directly.
- `valFloor_ge_val`: floored value is raw value plus scrapped vintages'
  negative running values written back.
- `witness1165_value_bounds` — concrete witness (two vintages, running
  costs `1` and `2`, stock `2` each, `δ = ρ = 1/4`, price `3`)
  applying `value_bounds` by name.
- `negative1165_dropping_hK` (NEGATIVE) — dropping named hypothesis
  `hK` (`∀ v, 0 ≤ KcV v t`): vintage stocks `-10` and `1`, total
  stock `-9`, value `-38`, lower bound fails.

## Limits

PARTIAL: composition, costs and wave prices supplied, not derived from entry
or dispatch; no priced obsolescence risk before arrival; replacement choice
after a wave is Stages 1150/1161. `HeterogeneousComputeOperators` is imported
for the unit-cost reading of `u v` but no 1153 name is cited in proofs —
drop in the integrated library if lint flags the unused import.
