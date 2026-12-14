# Stage 920: SpendDownGeometric (spending down over many dates)

Status: PARTIAL

File: [`formal/SpendDownGeometric.lean`](../../formal/SpendDownGeometric.lean) (3 audited declarations; imports Mathlib, `ConstrainedEuler`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 915 proved a one-date spend-down plan optimal. Here the household may save for any number
`n` of dates before it lives on its grant `y`, and `β R ≤ 1`.

* `budget`: for every plan, the present value of consumption to date `n` equals starting wealth
  plus the present value of grants to date `n`, minus the present value of what is still saved
  at `n`.
* `geometric_spend_down`: take a no-borrowing plan that saves nothing from date `n` on, whose
  consumption is `c0 (β R)^t` up to date `n` and `y` after. If `c0 (β R)^(n+1) ≤ y`, the plan
  beats every no-borrowing plan at every horizon from `n` on.
* `geometric_budget`: such a plan has `c0 (1 + β + ... + β^n) = W0 + y/R + ... + y/R^n`. So the
  first consumption `c0` is pinned down by wealth, grants and patience.

So the saving rule is derived for any length of spend-down: consumption falls at the factor
`β R` while the household runs its wealth down, then it lives on its grant and holds nothing.

## Not claimed

That a plan with nonnegative savings exists for every starting wealth
(it is assumed through the hypotheses on `b`), and the choice of `n` itself.
