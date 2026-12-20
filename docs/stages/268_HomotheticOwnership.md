# Stage 268 — Ownership implements the complete-markets equilibrium for homothetic utility

Status: PROVED

Lean 4.35 / Mathlib, 6 audited declarations, all `[propext, Classical.choice, Quot.sound]`,
no errors, no warnings.

Setting: as in stage 266, but with any felicity `u` that has a marginal-utility function
`m` which is a supergradient (`u a ≤ u b + m b * (a - b)` for positive `a`, `b`), strictly
positive, and homogeneous (`m (w * y) = h w * m y` with `h w ≥ 0`). State prices are
`π s * m (Y s)`.

- `share_optimal` — the share bundle `w * Y s` maximises expected utility among strictly
  positive bundles costing at most `w` times the value of output.
- `ownership_equilibrium` — there are shares `w i > 0` summing to one such that each share
  bundle costs exactly the household's endowment, is optimal in its budget set, and every
  state market clears with equality.
- `log_supergradient`, `log_homogeneous` — log utility satisfies the hypotheses with
  `m y = 1 / y`.

Reading: the stage-266 result does not depend on log utility; it needs identical
homothetic preferences and common probabilities.

Limits: the hypotheses are verified for log utility only; power utility is not checked.
Identical preferences and common probabilities are assumed. One good per state, one date.

Four tests: `witness_ownership_equilibrium` constructs log utility with
m y = 1 / y, probabilities 1/2, 1/2, output 2, 4 and endowments ![1, 1],
![1, 3] satisfying every hypothesis (using `log_supergradient` and
`log_homogeneous`), then applies the headline.
`ownership_equilibrium_NEGATIVE` drops the named hypothesis that endowments
sum to output (endowments doubled) in the same model and shows the
conclusion fails. Composition with earlier stages remains OPEN: this module
is Mathlib-only and does not import stage 266. No statement changed.
