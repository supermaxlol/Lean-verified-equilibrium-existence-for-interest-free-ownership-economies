# Stage 920: SpendDownGeometric (spending down over many dates)

Status: PARTIAL

File: [`formal/SpendDownGeometric.lean`](../../formal/SpendDownGeometric.lean) (5 audited declarations; imports Mathlib, `ConstrainedEuler`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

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

## Backfill witness and NEGATIVE

- `geometric_spend_down_witness` applies `geometric_spend_down` by name at `β = 1 / 2`, `R = 2`, `W0 = 1`, `y = 1`, `c0 = 1`, `n = 0`, `b = a = fun _ => 0`, `T = 1`.
- `geometric_spend_down_NEGATIVE` drops the single named hypothesis `hlast` in the same model with `W0 = c0 = 2` (so `hlast` reads `2 ≤ 1`); the saving plan `a 0 = 1 / 2`, `a t = 0` for `t ≥ 1` consumes `3 / 2` then `2` and beats the spend-down plan at `T = 1`.
- Audited count 3 → 5, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PARTIAL; the label is not upgraded. Not compiled in this evidence; no CI verdict.
