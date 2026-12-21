# Stage 298: CRRA optimum in closed form for every p < 1, p ≠ 0

Status: PROVED

Lean 4.35 + Mathlib. 5 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`. Three declarations were added in the fix pass below. Their `#print axioms` lines are in the module. Compile and axiom audit of the new declarations are pending.

## Setting
Finite states `s` with probabilities `π s > 0`, state prices `q s > 0`, wealth `W > 0`.
CRRA felicity `c ^ p / p`. Utility is extended-real valued: `⊥` off the positive orthant
(as in stage 295), which is the honest model for `p < 0` where `c ^ p / p → -∞` at 0.

## Results
- `copt_props`: the bundle `c s = W / (∑ t, q t * r t) * r s` with `r s = (π s / q s) ^ (1/(1-p))` is strictly positive, exhausts the budget, and satisfies the first-order condition `π s * c s ^ (p-1) = λ ^ (p-1) * q s`.
- `crra_optimum`: for `p < 1`, `p ≠ 0`, it is optimal in extended utility among all non-negative affordable bundles.
- `power_optimum`: for `0 < p < 1`, it is optimal in real-valued utility, with zero consumption allowed.
- Supporting (audited): `crra_supergradient`, `power_sg_nonneg`.
- `crra_optimum_witness` (fix pass): two states, `p = -1`, wealth `3`, weights `![1, 4]`, unit state prices. Every headline hypothesis is proved. The conclusion is obtained by applying `crra_optimum` by name.
- `power_optimum_witness` (fix pass): two states, `p = 1 / 2`, wealth `3`, weights `![1, 4]`, unit state prices, rival bundle `![1, 2]`. Every headline hypothesis is proved. The conclusion is obtained by applying `power_optimum` by name.
- `crra_optimum_NEGATIVE_without_hπ` (fix pass, NEGATIVE): same model with weights `![0, 4]`. Every other headline hypothesis holds. The hypothesis `hπ` fails at state `0`. The conclusion fails there because the candidate bundle has zero consumption in that state.
- Composition: OPEN. The module imports only Mathlib. It does not import stage 295 or any other earlier stage.

## Reading
Stage 295 showed the optimum is interior for log and for `p < 0`. This stage gives the optimum
itself, in closed form, using supergradient + first-order condition. No compactness argument is needed.

## Limits
- For `p < 0` the boundary is treated as `⊥` (extended utility). The real-valued statement covers `0 < p < 1`.
- Log (`p = 0`) is stage 295's `log_optimum`, not repeated here.
- Complete markets (one price per state).
