# Stage 352: ownership neutrality follows from utility maximisation

Status: PROVED

Lean 4.35 + Mathlib. 14 declarations with qualified `#print axioms` lines (12 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification). Mathlib-only. The stage-250 definitions and the stage-252 lemmas are inlined.

Setting: households with labour income `L h`, ownership share `θ h` of profit `π` and positive wealth; common log (Cobb–Douglas) utility `∑ α s log (x s)` with `α s > 0`, `∑ α = 1`, prices `p s > 0`. A household's choice is any **best** bundle (`IsBest`): strictly positive, affordable, and at least as good as every strictly positive affordable bundle. No demand rule is assumed.

## Results
- `cd_isBest`: the Cobb–Douglas bundle `α s w / p s` is a best choice.
- `best_eq`: every best choice equals that bundle.
- `optimal_aggregate`: aggregate optimal demand is the Cobb–Douglas demand of total wealth `∑ L + π`.
- `optimal_demand_ownership_neutral`, `optimal_clearing_neutral`: aggregate optimal demand, and so every market-clearing price, is the same under any two ownership distributions.
- `optimal_consumption_share`: each household's optimal consumption is its wealth share of aggregate consumption.

Reading: stage 250's "the market passes the ownership distribution through unchanged" now rests on utility maximisation, not on a posited demand rule.

## Limits
- Common weights `α` across households; with heterogeneous weights prices do depend on the distribution.
- Wealth must be strictly positive for every household, and choices are over strictly positive bundles (log utility).
- Static, one firm; profit `π` is taken as given.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage352_witness_optimal_demand_ownership_neutral` applies the headline `optimal_demand_ownership_neutral` to a concrete two-household, two-good instance (`α = ![1/2, 1/2]`, `p = ![1, 1]`, `L = ![1, 1]`, `π = 2`, `θ = ![1, 0]`, `θ' = ![0, 1]`, each household choosing its Cobb–Douglas bundle, a best choice by `cd_isBest`) and concludes aggregate optimal demand is the same under both ownership distributions for every good.
* NEGATIVE: `stage352_negative_drop_hθ'` drops the named hypothesis `hθ' : ∑ h, θ' h = 1` in the same model with `θ' = ![0, 0]`: every other hypothesis holds, and the conclusion fails for good `0`, where aggregate optimal demand is `2` under `θ` and `1` under `θ'`.
* Hollow test: the witness conclusion is the equality of aggregate optimal demands at the stated values, not a supplied hypothesis; the NEGATIVE computes both aggregates at the stated values.
* Composition: OPEN. The module is Mathlib-only and the stage-250 definitions and stage-252 lemmas are inlined, so composition with earlier stages as separate modules is not claimed. Label unchanged: PROVED, with the limits above.
