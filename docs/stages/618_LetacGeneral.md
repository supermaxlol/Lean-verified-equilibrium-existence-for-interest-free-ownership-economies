# Stage 618 — LetacGeneral

Status: PROVED

File: [`formal/LetacGeneral.lean`](../../formal/LetacGeneral.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 6 linter warnings, not errors).

General Letac principle for an i.i.d. random map `T : A → Y → Y` on a complete metric space `Y`.
Hypotheses (`Contracting T K C κ`): `K` closed, each `T a` maps `K` into `K` and is continuous on `K`,
`0 ≤ κ < 1`, and backward compositions satisfy `dist(Zb n ω x, Zb n ω y) ≤ C κⁿ` for `x, y ∈ K`.

Results:
- `Zb_cauchy`, `Zlim`, `Zlim_indep`: backward compositions converge to a limit that does not depend on the start in `K`.
- `stationary`: the law of the limit is stationary.
- `unique`: it is the only stationary law carried by `K`.
- `converge`: the forward chain converges in law to it from every start in `K`.

Stages 613–615 are the special case `T a x = next x (g a) (e a)`. Stage 619 uses the general form.
