# Stage 1001: RamseyLimits (boundary cases of the stationary stock, and the full-depreciation bridge)

File: [`formal/RamseyLimits.lean`](../../formal/RamseyLimits.lean) (20 audited declarations; imports Mathlib, `RamseySpeed`, `GoldenCompare`, `TransitionValue`, `TransitionWorkersSave`). Not compiled in this backfill round; no CI verdict in evidence.

Setting: resources `f(K) = A K^α + (1-δ)K`, log utility, `0 < α < 1`,
`K*_δ = (α β A / (1 - β(1-δ)))^(1/(1-α))`.

## Limits of `K*_δ`

| Limit | Result | Theorem |
|---|---|---|
| `δ → 1` | `K*_δ → (α β A)^(1/(1-α))`, the stock of Stage 945 | `limit_delta_one` |
| `δ → 0` | `K*_δ → K*`, the stock of Stage 916 | `limit_delta_zero` |
| `β → 1`, `δ > 0` | `K*_δ → (α A/δ)^(1/(1-α))`, the golden-rule stock of Stage 982 | `patience_limit_golden` |
| `β → 0` | `K*_δ → 0` | `patience_limit_zero` |
| `β → 1⁻`, `δ = 0` | `K*_0 → ∞` (no golden-rule stock without wear) | `no_wear_unbounded`, `no_wear_diverges` |
| `A → 0` | `K*_δ → 0` | `productivity_limit_zero` |
| `A → ∞` | `K*_δ → ∞` | `productivity_diverges` |

The finite limits come from continuity of `K*_δ` in `δ`, `β` and `A` wherever
`1 - β(1-δ) ≠ 0` (`kstar_d_continuousAt_delta`, `_beta`, `_A`). The patience limit with
`δ > 0` pairs with Stage 982: `K*_δ` is strictly below the golden-rule stock for every
`β < 1` and reaches it only in the limit. The divergence without wear uses the patience
monotonicity of Stage 1000.

## Full depreciation reconnects Stages 945-950

With `δ = 1` the partial-depreciation problem of Stages 979-981 is the problem of Stages
945-950:

* `fK_one`, `rgross_one`: `f(K) = A K^α` and `R(K)` is the marginal product.
* `cons_one_path`: on the path of Stage 945, Stage 980's consumption `f(k_t) - k_{t+1}` is
  Stage 946's `(1 - αβ) A k_t^α`.
* `euler_one_path`, `tvc_one_path`: that path meets Stage 980's Euler equation and
  transversality condition.
* `optimal_one`: Stage 980's sufficiency theorem therefore reproves the optimality of Stage
  948 by a separate route.
* `workers_save_one`: Stage 950 restated with Stage 980's return: from low enough `K_0`, any
  patience `b > 0` gives `b R(k_1) > 1`. This marks the limit of the one-household
  decentralisation of Stage 1002.

Convergence and speed for `δ = 1` are Stages 999 and 1000.

Status: **PROVED** as stated.

## Not claimed

Limits of the optimal path itself, as opposed to its rest point, when `δ`, `β` or `A`
moves. Uniform convergence of paths. Limits in `α`.

## Backfill audit

Witness: `productivity_diverges_witness` applies
`productivity_diverges` by name at `α = 1 / 2`, `β = 1 / 2`, `δ = 1`,
so the stationary stock tends to infinity as `A` tends to infinity.
NEGATIVE: `productivity_diverges_NEGATIVE` drops the single named
hypothesis `hα` (a positive capital share) in the same model; with
`α = 0` the stationary stock is `0` at every `A`, so the conclusion
fails without `hα`.
Label: PROVED, aligned with the formal header, not upgraded. Not
compiled in this backfill round; no CI verdict in evidence.
