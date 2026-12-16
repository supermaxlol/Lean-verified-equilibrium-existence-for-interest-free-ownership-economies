# Stage 786 — LogContinuous: log saver with a continuous shock distribution

Status: PROVED

File: [`formal/LogContinuous.lean`](../../formal/LogContinuous.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 8 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

This is the γ = 1 companion of 770 (CRRA, continuous shocks).

## Setup
- Shock `ρ ~ μ`: any probability law with `ρ > 0` a.s. and `log ρ` integrable (lognormal, gamma, …).
- Reward `log((1−s)W)`, which is unbounded above and below.
- For log-homogeneous values `A + log W/(1−β)` the integral factors, so no measurable selection is needed.

## Results
- `obj_hom`: the objective has a closed form.
- `bound` and `T_hom`: the optimum is `s = β`.
- `bellman`: `A* = c₀/(1−β)`.
- `iterate_hom` and `coef_sub`: the error after n steps is `βⁿ(A₀−A*)` from ANY real `A₀`.
- `value_iteration`: value iteration converges.
- `unique_hom`: `v*` is the only log-homogeneous fixed point.

## Item 10 status
- Continuous shocks with a log reward in the homogeneous saver: CLOSED.
- 746's price-impact model with continuous shocks: OPEN. Its value is not log-homogeneous, so a measurable
  selection of maximisers is needed.
- General unbounded rewards (weighted-norm theory): OPEN.
