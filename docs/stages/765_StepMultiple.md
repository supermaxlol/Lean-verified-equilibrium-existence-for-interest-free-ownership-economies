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

## Witness / NEGATIVE backfill (check-first, this round)
The module itself is the NEGATIVE for Stage 656, but no concrete
witness/NEGATIVE pair for its headline `continuum` was present in
`formal/StepMultiple.lean`; added `StepMultiple.continuum_witness`
(`γ = 1`, `y = 2`; `continuum` applied by name, every `A ∈ Ioo 0 1` a
step) and `StepMultiple.continuum_without_gamma_pos_NEGATIVE` (same
`y = 2` with `γ = -2`, dropping the named hypothesis `hγ : 0 < γ`; the
interval is `Ioo 0 4` but the lump sum `B - 4` is monotone, so the
`¬ Monotone` component and hence the conclusion fail), each with a
qualified `#print axioms`. **Label mismatch flagged:** this note said
NEGATIVE / PROVED (NEGATIVE result) while the module header said
`Status: draft.`; the header has been aligned to
`Status: PROVED (NEGATIVE result).` so header and note agree (the note's
compiled/audit evidence above is for the pre-existing declarations).
Honest status of this round: the additions are **not compiled** (no local
compile run) and the new axiom audits are **not in evidence** until a
compile/CI verdict covers them.
