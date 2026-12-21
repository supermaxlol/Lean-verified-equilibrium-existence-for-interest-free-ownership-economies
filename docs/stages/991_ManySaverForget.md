# Stage 991: ManySaverForget (many savers with saving fractions that change over time: paths forget where they started)

Status: PROVED

File: [`formal/ManySaverForget.lean`](../../formal/ManySaverForget.lean) (10 audited declarations; imports Mathlib, `ManySaverConverge`). Not compiled in this backfill round; no CI verdict in evidence.

Setting of Stages 984 to 990, except that the saving fractions may change from date to date:
`κ_t : I → ℝ`, with `0 < κmin ≤ κ_{t,i} ≤ κmax` at every date. There may be no stationary split at
all. The question is whether two paths that face the same fractions forget their starting splits.

* `pair_step`: one step of the map with any positive fractions. If two splits `x`, `y` on the
  simplex satisfy `lo y_i ≤ x_i ≤ hi y_i`, the next splits satisfy such bounds with
  `hi'/lo' - 1 ≤ (1 - η)(hi/lo - 1)`, for any `η` in `[0, 1]` that bounds the weight on a
  household's own share.
* `eta_uniform`: the number `η = c κmin / ((1 + λγ) κmax + c κmin)`, with `c = (1 - λ)γ/n`, works
  for every split on the simplex and every date. It lies in `(0, 1)` when `γ > 0` and `λ < 1`.
* `path_simplex`: the path stays on the simplex with changing fractions.
* `pair_path`: from bounds at a date `t0`, the bounds at date `t0 + t` satisfy
  `hi/lo - 1 ≤ (1 - η)^t` times the starting value.
* `forget_rate`: for any two starting splits on the simplex,
  `|x_{t+1,i} - y_{t+1,i}| ≤ (1 - η)^t (1/f^2 - 1)` with `f = c/(1 + γ)`.
* `forget`: so the gap between the two paths tends to zero in every share.

So with bounded saving fractions the distribution of ownership forgets its starting point at a
geometric rate, even when the fractions keep moving and no stationary split exists. With constant
fractions this gives back the convergence of Stage 988.

## Not claimed

Convergence of each path to a limit when the fractions do not settle down. Fractions that tend to
zero or grow without bound. Saving fractions chosen by households (Stage 992).

## Builds on

Stage 988 (`ManySaverConverge`, imported) and Stages 984 to 990.

## Backfill audit

Witness: `forget_witness` applies `forget` by name at two households
saving `1` at every date, `γ = 1`, `λ = 0`, starting splits `![1, 0]`
and `![0, 1]`, household `0`: the share gap tends to zero. NEGATIVE:
`forget_NEGATIVE` drops the named hypothesis `hl1` (`lam < 1`) in the
same model with `λ = 1`; each path stays at its starting split, the
gap stays `1`, and the conclusion fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
