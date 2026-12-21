# Stage 999: RamseyConverge (convergence to the stationary stock from below and from above)

File: [`formal/RamseyConverge.lean`](../../formal/RamseyConverge.lean) (26 audited declarations; imports Mathlib, `TransitionPath`, `EulerDirection`). Not compiled in this backfill round; no CI verdict in evidence.

Result: **PARTIAL.** The general convergence theorem is proved for any policy with the
properties below. Those properties are proved for the optimal policy only with `δ = 1` and
log utility.

Setting of Stage 980: resources `f(K) = A K^α + (1-δ)K`, log utility, `0 < β < 1`, `K*_δ` the
stationary stock of Stage 922.

**A monotone policy converges from either side.** Let `k_{t+1} = g(k_t)` with `g`
nondecreasing and continuous on `(0, ∞)`, `g(K*) = K*`, `g(K) > K` for `0 < K < K*` and
`g(K) < K` for `K > K*`.

* `step_up`, `step_down`, `below_invariant`, `above_invariant`: the path stays on the side of
  `K*` where it started.
* `converge_below`: from `0 < k_0 ≤ K*` the path is nondecreasing and tends to `K*`.
* `converge_above`: from `k_0 ≥ K*` the path is nonincreasing and tends to `K*`.
* `converge`: so it tends to `K*` from every `k_0 > 0`.

The limit exists by monotone convergence; it is a rest point of `g` by continuity, and the
sign conditions leave `K*` as the only positive rest point.

**The only interior limit of an Euler path is `K*_δ`, for every `δ ≥ 0`.**

* `rest_point_unique`: a constant Euler path with positive consumption sits at `K*_δ`.
* `limit_is_kstar`: a path that satisfies the Euler equation of Stage 980 with positive
  consumption, and converges to `L > 0` with `f(L) - L > 0`, has `L = K*_δ`.

So if the optimal path converges to an interior point, that point is `K*_δ`; this holds for
partial depreciation too.

**Full depreciation, log utility.** The optimal policy is `g(K) = α β A K^α` (Stages 945-948).

* `g1_fix`, `g1_mono`, `g1_strict`, `g1_up`, `g1_down`, `g1_cont`: it has every property
  above with `K* = K*_1`. The sign conditions come from Stage 983: `β R(K) > 1` exactly
  below `K*`.
* `log_converge_below`, `log_converge_above`: the optimal path tends to `K*_1`,
  monotonically, from below and from above.
* `log_strict_below`, `log_strict_above`: from `K_0 ≠ K*_1` the motion is strict and the
  path never reaches or crosses `K*_1`.

Stage 945 already proved convergence for `δ = 1` through the log gap. What is new here is
the monotone, one-sided form, the general theorem for monotone policies, and the
identification of the limit for every `δ`.

## Not claimed

That the optimal policy for `δ < 1` exists, is nondecreasing or is continuous. This library
has infinite-horizon existence only for bounded utility (Stage 996) and the Euler equation
only at interior dates of a finite horizon (Stage 997). The usual route, monotonicity of the
policy from concavity of `f` and supermodularity of the Bellman objective, needs a Bellman
equation for the unbounded log problem, which is not formalised. Convergence of an Euler path
from a given `K_0` with `δ < 1` (the saddle path) and convergence for other utility functions
are also open.

## Backfill audit

Witness: `log_converge_below_witness` applies `log_converge_below` by
name at `α = 1 / 2`, `A = 4`, `β = 1 / 2`, `K0 = 1 / 4`, where the
stationary stock is `1`, so the path rises monotonically, stays at or
below `1`, and tends to `1`. NEGATIVE: `log_converge_below_NEGATIVE`
drops the single named hypothesis `hK0s` (starting at or below the
stationary stock) in the same model; starting at `K0 = 4` the path is
already above the stationary stock at date `0`, so the conclusion
fails without `hK0s`.
Label: PARTIAL, aligned with the formal header, not upgraded. Not
compiled in this backfill round; no CI verdict in evidence.
