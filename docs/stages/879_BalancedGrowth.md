# Stage 879 — BalancedGrowth (growth at a positive rate)

Status: PROVED

File: [`formal/BalancedGrowth.lean`](../../formal/BalancedGrowth.lean) (6 audited declarations; imports Mathlib and Stage 876). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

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

## Witness and NEGATIVE (backfill)

- `positive_balanced_growth_witness` applies `positive_balanced_growth` by name at one good (`Unit`) with input coefficient `1 / 2`, proving productivity `hP` inline from the unit bundle.
- `positive_balanced_growth_NEGATIVE` drops the single named hypothesis `hP` (`Productive A`): the same one-good model with input coefficient `1`, where every bundle needs inputs equal to itself. The conclusion is false, since date-`0` feasibility would require `(1 + γ) * x + c = x` with `γ, x, c > 0`.
- Qualified `#print axioms` lines added for both (audited count 4 → 6). No existing statement was weakened or changed. Label: the formal header lists the results under "**Proved.**" but carries no explicit `Status:` label; the note label **PROVED** agrees with that list and is left unchanged, not upgraded.
