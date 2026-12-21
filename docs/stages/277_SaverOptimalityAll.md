# Stage 277 — The saving rule is optimal with no tail condition

Status: PROVED

Lean 4.35 / Mathlib, 4 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. The stage-264 source is inlined.

Setting: stage 264 — log saver, discount `0 < β < 1`, gross return `R > 0`, wealth
`W (t + 1) = R * (W t - c t)`, consumption `0 < c t < W t`.

- `step_bound` — `S (T + 1) - β * S T ≤ (1 - β) * (saverValue (W 0) - β ^ T * valueConst)`,
  where `S T` is discounted utility up to `T`.
- `rule_optimal_all` — if the discounted utility of a feasible plan converges to `U`,
  then `U ≤ saverValue β R (W 0)`.

Reading: stage 264 assumed that the tail term `β ^ T * saverValue (W T)` has a
non-negative limit. That hypothesis is gone. Since `c t < W t`, the tail is bounded
below by the next term of the utility series, which tends to zero.

Limits: log utility, constant return, no labour income. Convergence of the plan's
discounted utility is still assumed; plans whose utility diverges to minus infinity are
trivially worse but are not covered by the statement.

Four tests: `witness_rule_optimal_all` constructs beta = 1/2, R = 1 and the
saving-rule plan c t = (1/2)^t, W t = 2 * (1/2)^t, with convergence from
the inlined stage-264 rule value, then applies the headline.
`rule_optimal_all_NEGATIVE` drops the named hypothesis `hcW` (c t < W t):
the plan c t = 1, W t = 1 - t satisfies the wealth law and its discounted
utility converges to 0, above saverValue (1/2) 1 1 = -4 * log 2, so the
conclusion fails. Composition with earlier stages remains OPEN: the
stage-264 source is inlined and this module does not import the stage-264
module. Hollow test: the bound is derived through the step bound and the
truncated optimality inequality, not supplied. No statement changed.
