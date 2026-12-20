# Stage 334: Debreu's consumer with price-dependent weights (exploratory)

Status: PARTIAL

Lean 4.35 + Mathlib. 26 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

## Results
- `debreu_variable_weight`: Debreu's consumer `x q = w q·(e_k − q_k q)` is rationalised on the whole continuum `P` by a continuous, concave, strictly monotone utility under these conditions:
  - prices are unit vectors whose coordinates are at least `ε`;
  - the weight satisfies `w ∈ [cmin, cmax]`;
  - the weight is relatively Lipschitz with a small constant: `|w p − w q| ≤ κ·w q·‖p − q‖` with `4κ ≤ ε`.

  Each `x p` is a maximiser. Uniqueness is not shown.
- `debreu_piecewise`: the special case of weights that are constant on pieces with these properties:
  - the pieces are separated by `η` in Euclidean distance;
  - the piece values differ by at most `κ·c_j·η`.
- `revealed_sign_invariant` and `debreu_warp`: revealed preference between Debreu trades does not depend on the weights. The sign of `q·x p` is the sign of `q_k − p_k(q·p)`. WARP holds for every positive weight function: if each trade is affordable at the other's price, the prices are equal.
- `limit_optimal`: under a continuous utility, a limit of optimal trades is optimal at the limit price.
- `no_unique_of_jump` and `debreu_jump` (the obstruction): suppose prices `q_n ∈ P` with weight `c'` converge to `p ∈ P`, with `w p ≠ c'` and `e_k − p_k p ≠ 0`. Then no continuous utility rationalises the consumer on `P` with a unique maximiser at `p`.

## Reading
The weights never affect revealed preference. So any obstruction to a continuous rationalisation is quantitative (uniform bounds on Afriat numbers), not a revealed-preference failure.
Weights can depend on price if they change slowly enough relative to how far apart prices are. When the weight jumps between pieces that touch, unique demand is impossible for any continuous utility. So the separation hypothesis in `debreu_piecewise` cannot be dropped if demand is to be unique.

## Limits
- The relative Lipschitz constant must be small (`κ ≤ ε/4`). Debreu's weights `α_k(p) = Z_k(p) + A·p_k` have a relative Lipschitz constant of order at least `1` (the `A·p_k` part alone gives about `1/p_k`). So this theorem, with `V q = −q_k` and `λ = 1/w`, does not cover them.
- Continuous Mantel/Debreu on `S_ε` is not proved. See `essays/CONTINUOUS_MANTEL_OBSTRUCTION.md` for an honest account of where the construction stops.

Four tests: `debreu_piecewise_witness` constructs two unit prices ![3/5, 4/5] and ![4/5, 3/5] in different pieces (according as the first coordinate is below the second) with piece weights 1 and 51/50, `ε = 1/2`, `κ = 1/8`, `η = 1/4`, `cmin = 1`, `cmax = 51/50`, `k = 0`, satisfying every hypothesis (separation `2/25 ≥ 1/16`, weight difference `1/50` within `κ·c_j·η`), then applies `debreu_piecewise`. `debreu_piecewise_NEGATIVE` drops the named unit-price hypothesis `hP` in the same model with the second price scaled to ![8/5, 6/5] (squared length 4): coordinates, separation and weight closeness still hold, but the trade at that price costs `(51/50)·(-24/5) ≠ 0`, so the budget clause of the conclusion fails for every utility. Composition: the module imports only Mathlib and reproduces stage 330 internally, so composition with earlier stages remains OPEN; inside the module `debreu_piecewise` uses `debreu_variable_weight`. Hollow: the utility is constructed, not supplied. No statement changed.
