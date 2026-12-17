# Stage 765 — StepMultiple: Without the monotone ratio, the step need not be unique (NEGATIVE)

Status: NEGATIVE

File: [`formal/StepMultiple.lean`](../../formal/StepMultiple.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Lean module: `StepMultiple` (imports `SurplusUnique`). Addresses the open item of Stage 656
("uniqueness without the monotone ratio").

## Statement

In the Stage 654 problem a household with income `y` chooses saving `x ∈ [0, y)` to maximise
`log(y − x) + γ Σ_t π_t log(a_t(A) x + c_t(A))`, where `A` is the anticipated aggregate. Stage 656
proved the step (anticipated aggregate = aggregate saved) unique when `c_t/a_t` does not fall in `A`.

Without that condition uniqueness fails. Take one household, one state, `a = 1` and
`c(A) = γ y − (1 + γ) A`. Then for EVERY `A` with `0 < A < γ y/(1 + γ)`, saving `A` is optimal, so
every such `A` is a step: a continuum of steps.

## Proof

The first-order condition is `1/(y − x) = γ/(x + c(A))`, i.e. `x = (γ y − c(A))/(1 + γ)`, which equals
`A`. Optimality without derivatives: with `log t ≤ t − 1`,

`V(x') − V(A) ≤ (y − x')/(y − A) − 1 + γ((x' + c)/(A + c) − 1) = (x' − A)(γ/(A + c) − 1/(y − A)) = 0`,

since `A + c = γ (y − A)`.

Only `c/a` enters the household problem (`log(a x + c) = log a + log(x + c/a)`), so the same continuum
arises with a fixed lump sum and a return per unit `a(A) = 1/c(A)` that rises with the aggregate:
increasing returns to aggregate saving.

## Rates are not unique either

`opt_rate`, `rates_continuum`: give the return any positive value `α(A)` and set the lump sum to
`α(A)(γ y − (1 + γ) A)`. Then `log(α(x + c)) = log α + log(x + c)`, so `α` drops out of the comparison
and saving `A` is still optimal at every `A ∈ (0, γ y/(1 + γ))`. With `α(A) = 1 + A`, distinct steps
carry distinct return rates, so neither the step nor the equilibrium rate is unique without the
monotone ratio. This is the "uniqueness of rates" half of the open item, settled the same way
(NEGATIVE).

## Meaning

The monotone-ratio condition of 656 cannot simply be dropped. What remains OPEN is whether the
structural `a` and `c` of the 510/654 cycle (pooled returns and surplus shares) always satisfy it or
some weaker condition; this note only shows that the abstract statement is false.

## Status

PROVED (NEGATIVE result). `StepMultiple.lean` compiles clean on 2026-12-03: 0 errors, 0 warnings, no `sorryAx`; every audited declaration uses only `propext`, `Classical.choice`, `Quot.sound`.
