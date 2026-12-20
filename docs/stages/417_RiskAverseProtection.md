# Stage 417: optimal protection coverage for a risk-averse member

Status: PROVED

File: [`formal/RiskAverseProtection.lean`](../../formal/RiskAverseProtection.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 10 declarations with qualified `#print axioms` lines (8 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

## Question
Stage 411 used a risk-neutral member. How much coverage does a risk-averse member choose,
and how does that interact with the moral-hazard cap?

## Model
A loss `L` occurs with probability `p`. The member chooses coverage `α` and pays the
contribution `(1 + m) p α L`, where `m` is the loading. The member ranks outcomes by mean
minus `γ/2` times variance. Mean–variance stands in for general concave utility.

## Results
- `gap`: value(α*) − value(α) = γ/2 · L² p(1−p) · (α − α*)², with α* = 1 − m/(γL(1−p)).
- `optimal`, `unique`: α* is the unique optimal coverage.
- `full_at_fair`: with m = 0, full coverage is optimal (Mossin).
- `partial_if_loaded`: with m > 0, α* < 1.
- `constrained_optimal`: with a cap c ≤ α*, the cap is optimal among coverages at or below c.
- Example: p = 1/10, L = 10, γ = 1/5, m = 1/2 gives α* = 13/18. Stage 411's incentive cap
  of 1/2 binds.

## Not proved
- General (non mean–variance) concave utility.
- Correlated losses across members.
- That the loading equals the pool's actual cost.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_optimal` applies `optimal` and `constrained_optimal` at `p = 1/10`, `L = 10`, `γ = 1/5`, `m = 1/2`: `αstar = 13/18` dominates every coverage, the stage-411 cap `1/2` dominates every coverage below it, and the cap binds (`example_cap_binds`).
* NEGATIVE: `constrained_optimal_NEGATIVE` drops `hc : c ≤ αstar p L γ m` in the same parameters with cap `c = 1`: coverage `13/18 ≤ 1` is strictly better than `1` by the exact quadratic `gap`, so the constrained conclusion fails.
* Composition: The witness composes this stage's optimum with stage 411's incentive cap on the same numbers.
* Hollow test: Optimality is derived from the gap identity, not supplied. Label unchanged: PROVED.
