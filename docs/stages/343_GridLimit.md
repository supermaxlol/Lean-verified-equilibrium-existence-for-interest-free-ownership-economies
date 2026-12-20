# Stage 343: optimal trades are stable under locally uniform limits (the grid route)

Status: PARTIAL

Lean 4.35 + Mathlib. 6 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

## Results
- `uniform_limit_optimal`: let utilities `u_n` converge locally uniformly to a continuous `U`, let `x_n` be optimal for `u_n` on the budget at price `q_n`, and let `q_n → p > 0` and `x_n → z`. Then `z` is on the budget at `p` and optimal for `U`.
- `aggregate_limit`: if the consumers' trades add up to `Z(q_n)` at every grid price and `Z` is continuous, the limit trades add up to `Z(p)` exactly.
- `grid_limit`: the two combined, for finitely many consumers.

## Meaning
This is the estimate-free half of the grid route. Rationalise `Z` exactly on finer and finer finite grids (finite Mantel), extract limits, and the aggregate stays exact while each limit trade stays optimal.

## Limits (what a grid theorem still needs)
1. **Grid-independent bounds** on the finite Afriat numbers, so that the grid utilities are uniformly Lipschitz and the trades bounded. Not proved; the finite bounds of stages 323–333 are not shown to be uniform in the grid.
2. **A compactness step** (Arzelà–Ascoli and a diagonal argument) to obtain the convergent subsequences. Standard, but not formalised here.
3. **Uniqueness is lost in the limit.** The result can only give a *selection* from each consumer's demand correspondence, never unique demand (compare `no_unique_of_jump`, stage 334).

Four tests: `grid_limit_witness` constructs two consumers, constant grid prices `q n = ![1, 1]`, utilities `u i n = U i = fun y => y 0 + y 1` (constant in `n`, hence locally uniformly convergent), trades `x i n = 0`, excess demand `Z = 0`, limit price `p = ![1, 1]` and limit trades `z i = 0`, satisfying every hypothesis, then applies `grid_limit`. `grid_limit_NEGATIVE` drops the named optimality hypothesis `hopt` in the same model with utilities `u i n = U i = fun y => -(y 0 + y 1)`: local uniform convergence, budgets, aggregation and the limits still hold, yet ![-1, -1] is on the budget with utility `2 > 0`, so the limit trade is not optimal and the conclusion fails. Composition: the module imports only Mathlib and the finite-grid rationalisation it would compose with is not imported here, so composition with earlier stages remains OPEN; inside the module `grid_limit` uses `uniform_limit_optimal` and `aggregate_limit`. Hollow: the limit utilities and trades are concrete, not supplied. No statement changed.
