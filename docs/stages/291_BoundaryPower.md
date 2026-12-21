# Stage 291 — Boundary allocations: every power utility, and a corner without Inada

Status: PROVED

Lean 4.35 + Mathlib. 9 new audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. (The file inlines stage 288.)

- `power_inada`, `crra_sg`, `power_lip`: `c ^ p` with `0 < p < 1` satisfies the Inada and Lipschitz hypotheses of stage 288.
- `power_optimum_interior`: for every such power, an optimum over non-negative bundles that consumes something is strictly positive in every state.
- `cara_not_inada`: exponential utility `-exp(-c)` fails the Inada condition.
- `cara_sg`: its supergradient inequality.
- `cara_corner_optimal`: two equally likely states, prices `1` and `2e`, wealth `1`: the bundle `(1, 0)` with nothing in the second state is optimal over non-negative bundles.

Reading: the interior hypotheses of stages 275, 276 and 280 are consequences for every power utility with `0 < p < 1`. For CRRA with `p ≤ 0` (including log) utility is minus infinity at zero, so optima are interior by definition. Without the Inada condition the result is false: exponential utility has corner optima.

Limits: the `p ≤ 0` and log cases rest on the extended-value convention and are not formalised (Lean assigns junk finite values at zero). The corner example is one explicit economy.

Four tests: `power_optimum_interior_witness` constructs two equally likely states, prices ![1, 1], power 1/2, bundle ![1, 1], proved optimal over non-negative bundles costing at most 2, satisfying every hypothesis, then applies `power_optimum_interior`. `power_optimum_interior_NEGATIVE` drops the named hypothesis `hp1 : p < 1` in the same model: power 2 and bundle ![2, 0] is optimal yet consumes nothing in state 1, so interiority fails. Composition: stage 288 is inlined, not imported, so composition with earlier stages remains OPEN; inside the module the headline uses `optimum_interior`. Hollow: interiority is derived from the Inada and Lipschitz legs, not supplied; optimality of the bundle is a hypothesis of the headline, as stated. No statement changed.
