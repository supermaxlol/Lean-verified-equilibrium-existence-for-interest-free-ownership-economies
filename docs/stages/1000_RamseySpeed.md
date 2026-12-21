# Stage 1000: RamseySpeed (comparative statics of the stationary stock and the speed of convergence)

Status: PARTIAL

File: [`formal/RamseySpeed.lean`](../../formal/RamseySpeed.lean) (25 audited declarations; imports Mathlib, `RamseyConverge`, `RamseyStationary`). Not compiled in this backfill round; no CI verdict in evidence.

Setting of Stage 980: resources `f(K) = A K^α + (1-δ)K`, log utility, `0 < β < 1`,
`K*_δ = (α β A / (1 - β(1-δ)))^(1/(1-α))`.

## Comparative statics of `K*_δ`

| Parameter | Result | Status |
|---|---|---|
| Productivity `A` | `kstar_d_mono_A`: higher `A` raises `K*_δ` | PROVED |
| Patience `β` | `kstar_d_mono_beta`: higher `β` raises `K*_δ` | PROVED |
| Depreciation `δ` | `kstar_d_anti_delta`: higher `δ` lowers `K*_δ` (Stage 922) | PROVED |
| Capital share `α` | `kstar_d_mono_alpha`: higher `α` raises `K*_δ` if `α β A / (1 - β(1-δ)) ≥ 1` at the lower share | PROVED under the condition |
| Capital share `α` | `kstar_alpha_not_mono`: `A = 1`, `β = 1/2`, `δ = 1`: `α = 1/2` gives `K* = 1/16`, `α = 2/3` gives `K* = 1/27` | NEGATIVE without the condition |

A higher `α` raises the base `α β A / D` but also raises the exponent `1/(1-α)`; when the
base is below one the second effect can win.

## Speed with full depreciation and log utility (exact, global)

Along the optimal path `k_{t+1} = α β A k_t^α` (Stages 945-948):

* `log_gap_abs`: `|log k_t - log K*| = α^t |log K_0 - log K*|`.
* `log_gap_ratio`: for `K_0 ≠ K*`, `(log k_t - log K*)/(log K_0 - log K*) = α^t`. The speed
  depends on `α` alone, not on patience, productivity or the starting stock.
* `slower_with_curvature`: a larger `α` never shrinks the gap faster.
* `path_order`: a larger `K_0` gives a strictly larger stock at every date (with Stage 999,
  paths from below stay below paths from above).

## The linearised rate for every `δ`

Linearise `c_{t+1} = β R(k_{t+1}) c_t` and `k_{t+1} = f(k_t) - c_t` at `(K*_δ, c*)`. Since
`f'(K*) = R(K*) = 1/β`, and with `q = -c* R'(K*)`, deviations evolve by
`M = [[1/β, -1], [-q, 1 + β q]]`.

* `rgross_hasDerivAt`: `R'(K) = α A (α - 1) K^(α - 2)`, so `q > 0` (`qlin_pos`).
* `lin_char`: the characteristic polynomial of `M` is `λ² - b λ + 1/β`, `b = 1 + 1/β + β q`.
* `lin_b_gt`, `disc_pos`: `b > 1 + 1/β`, so the roots are real.
* `stable_root_eq`, `stable_root_pos`, `stable_root_lt_one`: `λ_s = (b - √(b² - 4/β))/2`
  lies in `(0, 1)`.
* `root_unique`: it is the only root below one; the other is `1/(β λ_s) > 1` (saddle).
* `stable_root_delta`: these hold for every `δ ≥ 0`.
* `faster_with_b`: a larger `b` (more curvature relative to consumption) gives a smaller
  `λ_s`, so faster local convergence.
* `q_one`, `alpha_root`, `delta_one_rate`: with `δ = 1`, `q = (1-αβ)(1-α)/(αβ²)` and
  `λ_s = α`, the exact global rate above. This cross-checks the linearisation.

Status: speed is **PROVED** exactly and globally for `δ = 1` with log utility. For `δ < 1`
the linearised stable root is identified and shown to lie in `(0, 1)`. That the optimal
path converges at this rate is **OPEN** here.

## Not claimed

That the optimal path for `δ < 1` follows the stable root (needs a stable-manifold theorem
and an optimal policy for `δ < 1`, neither formalised). The sign of the change of `λ_s` with
`β`, `A` or `δ` when `δ < 1`. Comparative statics of the whole transition path for `δ < 1`.

## Backfill audit

Witness: `log_gap_ratio_witness` applies `log_gap_ratio` by name at
`α = 1 / 2`, `A = 4`, `β = 1 / 2`, `K0 = 1 / 4`, `t = 2`, where the
stationary stock is `1`, so the relative log gap is exactly
`(1 / 2) ^ 2`. NEGATIVE: `log_gap_ratio_NEGATIVE` drops the single
named hypothesis `hne` (starting away from the stationary stock) in
the same model; starting at `K0 = 1` both log gaps at date `0` are
`0`, so the ratio is `0`, not `1`, and the conclusion fails without
`hne`. The pre-existing `kstar_alpha_not_mono` NEGATIVE for
`kstar_d_mono_alpha` without its base condition is separate.
Label: PARTIAL, retained as the summary of the formal header's mixed
PROVED / NEGATIVE / OPEN status (no single header label), not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
