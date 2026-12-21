# Stage 997: RamseyEuler (the Euler equation is necessary at an interior date of a finite-horizon optimum)

File: [`formal/RamseyEuler.lean`](../../formal/RamseyEuler.lean) (6 audited declarations; imports Mathlib, `RamseyFinite`). Not compiled in this backfill round; no CI verdict in evidence. Label: **PROVED** for the claims above.

Setting of Stage 995: resources `f(K) = A K^α + (1-δ)K`, plans `k_0, ..., k_T` from `K_0`
with `0 ≤ k_{t+1} ≤ f(k_t)`, consumption `c_t = f(k_t) - k_{t+1}`, and value
`Σ_{t<T} β^t u(c_t)`. Take two consecutive dates `s` and `s' = s + 1` below the horizon. The
capital stock `k_{s+1}` appears in two terms of the value only: it lowers `c_s` and raises
`c_{s+1}` through `f(k_{s+1})`.

* `fK_hasDerivAt`: for `K > 0` the slope of `f` at `K` is the gross return
  `R(K) = 1 - δ + α A K^(α-1)` of Stage 979.
* `value_update`: replacing `k_{s+1}` by `x` changes the value only through the two terms at
  dates `s` and `s+1`.
* `update_feasible`: the replaced plan is feasible when `0 ≤ x ≤ f(k_s)` and
  `k_{s+2} ≤ f(x)`.
* `euler`: let a plan be optimal, with `0 < k_{s+1} < f(k_s)` and `k_{s+2} < f(k_{s+1})`. Let
  `u` have derivative `u'` at `c_s` and at `c_{s+1}`, and let `0 ≤ α` and `β > 0`. Then
  `u'(c_s) = β u'(c_{s+1}) R(k_{s+1})`.

The proof moves `k_{s+1}` alone. Near its optimal value the moved plan stays feasible, so the
value, seen as a function of `k_{s+1}`, has a local maximum there, and its derivative is zero.

## Not claimed

Any condition at a corner, where `k_{s+1} = 0`, `k_{s+1} = f(k_s)` or
`k_{s+2} = f(k_{s+1})`. At `K = 0` with `0 < α < 1` the slope of `f` is infinite, and
Mathlib's value of `0^(α-1)` does not represent it, so no one-sided inequality is stated. Any
condition on the last date, which Stage 995 settles by `terminal_zero`. Any claim that the
Euler equation with these conditions is sufficient for optimality in the finite-horizon
problem.

## Backfill audit

Witness: `euler_witness` applies `euler` by name at `α = 0`, `A = 1`,
`δ = 1 / 2`, `β = 2`, `K0 = 2`, `T = 2`, `u = id`, `u' = fun _ => 1`,
plan `![2, 1, 0]`, dates `s = 0`, `s' = 1`; the plan is optimal and
interior at date `1`, and the Euler equation `1 = 2 * 1 * R(1)` holds.
NEGATIVE: `euler_NEGATIVE` drops the single named hypothesis `hlt`
(interiority at the earlier date) in the same production and utility
model with `β = 4` and the corner plan `![2, 2, 0]`, which is feasible
and optimal and satisfies the remaining hypotheses, but
`k_1 = 2 = f(k_0)` and the Euler conclusion `1 = 4 * 1 * R(2)` fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
