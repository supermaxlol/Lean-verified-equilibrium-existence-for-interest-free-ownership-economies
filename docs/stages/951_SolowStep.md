# Stage 951: SolowStep (partial depreciation: the one-step map)

Status: PROVED

File: [`formal/SolowStep.lean`](../../formal/SolowStep.lean) (6 audited declarations; imports Mathlib). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stages 945 to 948 needed full depreciation. Here `0 < δ ≤ 1`. Reinvest a fixed share `s` of
output:

  `F(K) = s A K^α + (1 - δ) K`.

* `kss_pos`, `kss_pow`: the rest stock `K_s = (s A / δ)^(1/(1-α))` is positive and
  `K_s^(1-α) = s A / δ`.
* `fixed`: `F(K_s) = K_s`.
* `mono`: `F` is increasing.
* `grow`: below `K_s` the stock rises, `K < F(K)`.
* `shrink`: above `K_s` it falls, `F(K) < K`.

## Not claimed

The saving share `s` is fixed, not chosen. Convergence is Stage 952.
