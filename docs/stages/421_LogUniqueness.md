# Stage 421: uniqueness of the log-household equilibria

Status: PROVED

File: [`formal/LogUniqueness.lean`](../../formal/LogUniqueness.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits).

## Results
- `revenue_strictMono`, `revenue_injective`: proceeds `q · min(θq, K)` strictly increase in the
  price for q > 0.
- `multi_log_unique`: the stage-414 log equilibrium is unique.
- `old_price_eq`: in stage 415 every equilibrium has secondary price Σβc / Σ(1−β)a.
- `secondary_log_unique`: the stage-415 log equilibrium is unique.

## Not claimed
- Uniqueness for general (non-log) demand.
