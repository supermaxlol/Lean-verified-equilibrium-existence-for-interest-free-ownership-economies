# Stage 693 — EZBest

Status: PROVED

File: [`formal/EZBest.lean`](../../formal/EZBest.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 7 linter warnings, not errors).

The best portfolio for 677's weighted certainty equivalent (677 open item).

## Results
1. `budget_compact`: the budget set is a closed subset of [0, 1/q]^J.
2. `best_exists`: a maximiser exists (compact argmax; homogeneity extends the bound to all z ≥ 0).
3. `best_weighted`: with G continuous, homogeneous and positive, a > 0, and one asset paying in every state, the best weighted value is attained and positive.
4. `hist_value`: 677's step with the certainty-equivalent factor m derived rather than assumed.

## Not claimed / OPEN
- A closed form for the maximiser outside log (only existence).
