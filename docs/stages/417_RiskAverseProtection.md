# Stage 417: optimal protection coverage for a risk-averse member

Status: PROVED

File: [`formal/RiskAverseProtection.lean`](../../formal/RiskAverseProtection.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 8 clean audits).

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
