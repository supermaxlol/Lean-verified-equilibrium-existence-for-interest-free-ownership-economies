# Stage 335: unique demand for Debreu's consumer with slowly varying weights

Status: PARTIAL

Lean 4.35 + Mathlib. 29 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

## Results
- `key_upper`: at the trade `dx w k p = w p·(e_k − p_k p)`, the affine Afriat piece attached to `q` lies at most `‖p − q‖²` above `−p_k`. This uses the stage-334 condition `4κ ≤ ε`.
- `arc`, `arc_unit`, `arc_dot_p`, `arc_dot_z`: explicit great-circle arcs leaving a unit price `p` in a tangent direction `z` (`p·z = 0`).
- `rich_open`: the open set of unit prices with all coordinates `> ε` contains these arcs for small `t`. So the richness condition below is not vacuous.
- `debreu_variable_unique`: assume the stage-334 hypotheses, and that `P` is *rich*, meaning that for every `p ∈ P` and tangent `z`, `arc p z t ∈ P` for all small `t > 0`. Then one continuous, concave, strictly monotone utility makes `dx w k p` the **unique** maximiser on the budget `{y | p·y ≤ 0}` for every `p ∈ P`.

## Proof idea
- A cheaper bundle (`p·y < 0`) is strictly dominated by strict monotonicity.
- For a budget-exhausting `y ≠ dx`, set `z = y − dx`. The affine piece at a nearby price `q` on the arc towards `−z` lies strictly below `u(dx)` at `y`. The `‖p − q‖²` error from `key_upper` is second order; the first-order gain is linear in `t`.

## Limits
- Uniqueness is shown only at relatively interior (rich) prices. Boundary prices of a closed `P` are not covered.
- It still needs the small relative Lipschitz constant `κ ≤ ε/4`. Debreu's weights `α_k = Z_k + A p_k` are not of this kind.
- Continuous Mantel/Debreu on `S_ε` is not proved.

Four tests: `debreu_variable_unique_witness` constructs the open cap of unit prices with both coordinates above `1/2` (rich by `rich_open`), `ε = 1/2`, `κ = 1/8`, `cmin = cmax = 1`, constant weight `w = 1`, `k = 0`, satisfying every hypothesis, then applies `debreu_variable_unique`. `variable_afriat_NEGATIVE` drops the named weight-bound hypothesis `hw` in the same model with `w = 0` (relative variation still holds): the Afriat multiplier bound of `variable_afriat` then requires `min (1/2) (1/1) ≤ 1 / w q = 0`, so that conclusion fails; whether uniqueness itself survives without `hw` is OPEN. Composition: the module imports only Mathlib and reproduces stages 330/334 internally, so composition with earlier stages remains OPEN; inside the module `debreu_variable_unique` uses `variable_afriat`, `continuum_afriat` and `key_upper`, and the witness uses `rich_open`. Hollow: the utility is constructed, not supplied. No statement changed.
