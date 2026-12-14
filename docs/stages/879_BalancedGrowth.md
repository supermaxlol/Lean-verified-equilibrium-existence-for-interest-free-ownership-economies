# Stage 879 — BalancedGrowth (growth at a positive rate)

Status: PROVED

File: [`formal/BalancedGrowth.lean`](../../formal/BalancedGrowth.lean) (4 audited declarations; imports Mathlib and Stage 876). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

## Why this stage

Stage 876 proved that a productive technology reproduces one stock forever. This stage proves that it can also grow. This is Step F of the plan.

## Proved

- **Balanced paths (`balanced_path_iff`)**: the path with stock `(1 + γ) ^ t x` and consumption `(1 + γ) ^ t c`, where date `t` supplies the inputs for date `t + 1`, is feasible at every date exactly when `x = (1 + γ) A x + c`.
- **A positive growth rate exists (`growth_rate_exists`)**: a productive `A` has some `γ > 0` and a strictly positive `x` with `(1 + γ) A x < x` in every good.
- **Positive balanced growth (`positive_balanced_growth`)**: so a productive technology supports a path that grows at a positive rate forever, with strictly positive stock and consumption in every good at every date.
- **Failure boundary (`no_balanced_growth`)**: if some `q` has `q ≤ (1 + γ) q A` and `q · c > 0`, no non-negative stock supports balanced growth at factor `1 + γ` with consumption `c`.

## Not claimed

- The largest growth rate (the Perron–Frobenius root of `A`) is not computed.
- Households, prices and labour are not in this module. For the path to be an equilibrium, labour must grow at the same rate, and that is not modelled.
