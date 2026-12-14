# Stage 952: SolowConverge (partial depreciation: convergence from any start)

Status: PROVED

File: [`formal/SolowConverge.lean`](../../formal/SolowConverge.lean) (4 audited declarations; imports Mathlib, `SolowStep`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Iterate the map of Stage 951, `K_{t+1} = s A K_t^α + (1 - δ) K_t`, from any `K_0 > 0`.

* `up`: from below the rest stock, the path rises and stays below it.
* `down`: from above, the path falls and stays above it.
* `converges`: from every `K_0 > 0`, `K_t → K_s = (s A / δ)^(1/(1-α))`.

The proof is monotone and bounded, then the limit is a rest point, and `K_s` is the only positive
rest point (Stage 951, `grow` and `shrink`).

## Not claimed

That the fixed share `s` is optimal. With `δ < 1` the optimal policy has no closed form; its convergence is open. With `s = α β` and `δ = 1` this is the optimal path of Stages 945 to 948.
