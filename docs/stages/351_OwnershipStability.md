# Stage 351: the benchmark ownership economy has a unique, globally stable equilibrium

Status: PARTIAL

Scope check: Title says globally stable, but Lean assumes the path exists and stays bounded away from zero. The claims below are limited to what the Lean states.


Lean 4.35 + Mathlib. 17 declarations with qualified `#print axioms` lines (15 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification). Mathlib-only. The stage-259 convergence proof is inlined and localised to a closed region.

Setting: households share Cobb–Douglas (log) weights `α s > 0` with `∑ α = 1` (the demand derived in stage 252, assumed in stage 250); the aggregate endowment is `ω s > 0`. Aggregate excess demand is `z q s = α s (∑ q ω) / q s − ω s`. Price adjustment is tâtonnement, `dp/dt = z p`.

## Results
- `cd_walras`: Walras' law at every price with nonzero coordinates.
- `cd_equilibrium`: `p* s = κ α s / ω s` clears every market, for every `κ > 0`.
- `lagrange`: the Lagrange identity behind Cauchy–Schwarz.
- `value_formula`, `cd_value_pos`: on the sphere through `p*`, at every positive price other than `p*`, the equilibrium price values excess demand strictly positively: `p*·z(q) = κ((∑ q ω)(∑ α²/(q ω)) − 1) > 0`.
- `ray_eq`, `cd_unique`: `p*` is the only positive equilibrium on its sphere.
- `norm_conserved_on`, `converges_on`: stage 259's convergence theorem, needing continuity and Walras' law only on the closed region where the path stays.
- `cd_stable` (capstone): every tâtonnement path that starts on the sphere through `p*` and keeps prices at least `δ > 0` converges to `p*`.

Reading: with common Cobb–Douglas preferences, the ownership economy's equilibrium is unique and globally stable under price adjustment, whatever the ownership distribution (ownership enters only through the aggregate endowment). The positivity used is the stage-255 value condition, proved directly from Cauchy–Schwarz rather than assumed.

## Limits
- Common weights `α` across households. With heterogeneous weights aggregate demand falls under Sonnenschein–Mantel–Debreu, where uniqueness and stability can fail.
- The price path is assumed to exist for all time and to stay above some `δ > 0`; existence of solutions and the floor are not proved.
- Pure exchange with the aggregate endowment fixed; production and dynamics are not included.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage351_witness_cd_stable` applies the headline `cd_stable` to a concrete two-good instance (`α = ![1/2, 1/2]`, `ω = ![1, 1]`, `κ = 1`, `δ = 1/2`, constant path `p t = ![1/2, 1/2]`, at which excess demand vanishes) and concludes convergence of the path to `pstar α ω κ`.
* NEGATIVE: `stage351_negative_drop_hκ` drops the named hypothesis `hκ : 0 < κ` in the same model with `κ = -1`, so `pstar α ω κ = ![-1/2, -1/2]`: every other hypothesis holds, and the conclusion fails since the constant path tends to `![1/2, 1/2]`, not to `![-1/2, -1/2]`.
* Hollow test: the witness conclusion is the convergence statement itself at the stated values, not a supplied hypothesis; the NEGATIVE uses uniqueness of limits for the constant path.
* Composition: OPEN. The module is Mathlib-only, the stage-259 convergence proof is inlined, and existence of the price path and of the floor `δ` is assumed, not proved. Label unchanged: PARTIAL, with the limits above.
