# Stage 610 — IntermittentContrib

Status: PROVED

File: [`formal/IntermittentContrib.lean`](../../formal/IntermittentContrib.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

It imports stage 607.

Households that contribute only some of the time. Assume returns `g ≥ g_min > 0` and `∑ g + ∑ e ≤ D` each period.
Beyond these bounds the returns may be anything: random, correlated, or adversarial.

* `step_lower`: one period costs a share at most the factor `g_h / D`.
* `contrib_floor`: after a contribution of at least `ε`, the share is at least `ε / D`.
* `intermittent_floor`: if household `h` contributes at least `ε` in every window of `K` periods, then from period
  `K` on its share is at least `(ε / D)(g_min / D)^(K−1)`, on every path.

Bounded gaps between contributions therefore keep a household in. A household that never contributes vanishes
against a higher expected log return (607 iii).

Still OPEN: contribution gaps that grow without bound (the outcome depends on the growth rate); returns that are not
i.i.d. in 605/607 (needs an ergodic theorem, which is not in Mathlib); and the stationary law of 608 in Lean.
