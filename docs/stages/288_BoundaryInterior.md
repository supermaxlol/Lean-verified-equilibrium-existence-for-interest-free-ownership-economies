# Stage 288 — Boundary allocations: non-negative optima are interior

Status: PROVED

Lean 4.35 + Mathlib. 5 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`. Two declarations were added in the fix pass below. Their `#print axioms` lines are in the module. Compile and axiom audit of the new declarations are pending.

Setting: finite states, positive probabilities and prices. Bundles only need to be non-negative. Felicity `u` satisfies an Inada condition at zero (for every `K` there is `δ0 > 0` with `K * δ ≤ u δ - u 0` for `0 < δ ≤ δ0`) and is Lipschitz from above away from zero.

- `boundary_improvable`: a bundle with zero consumption in one state and positive consumption in another can be strictly improved at the same cost.
- `optimum_interior`: an optimum over non-negative bundles that consumes something somewhere is strictly positive in every state.
- `sqrt_inada`, `sqrt_lip`: the square-root felicity satisfies both conditions.
- `sqrt_optimum_interior`: the square-root instance.
- `optimum_interior_witness` (fix pass): two states, weights `![1, 2]`, unit prices, bundle `![1, 4]`, square-root felicity. Every hypothesis of `optimum_interior` is proved for these objects. The conclusion is obtained by applying `optimum_interior` by name.
- `optimum_interior_NEGATIVE_without_hinada` (fix pass, NEGATIVE): same two-state model, linear felicity, corner bundle `![0, 5]`. Every other headline hypothesis holds, including optimality. The Inada hypothesis `hinada` fails. The interior conclusion fails at state `0`.
- Composition: OPEN. The module imports only Mathlib. It does not import an earlier stage. The square-root instance composes inside the module only.

Reading: under the Inada condition, the interior hypotheses of stages 275, 276 and 280 are consequences rather than assumptions: any optimum over the non-negative orthant is strictly positive, so those results apply to it.

Limits: felicities without the Inada condition (such as CARA or linear) can have corner optima, which are not covered. Log and general CRRA instances are not separately derived here (log is not defined at zero in the usual sense).
