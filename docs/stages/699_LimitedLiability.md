# Stage 699 — LimitedLiability

Status: PROVED

File: [`formal/LimitedLiability.lean`](../../formal/LimitedLiability.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 3 linter warnings, not errors).

Running costs committed before the state, with limited liability (690 open item).

## Results
1. `split`: owner max(n−f,0) + supplier min(n,f) = n.
2. `shortfall_eq`, `shortfall_pos_iff`: the supplier's shortfall is positive exactly when the unit does not cover the fee.
3. `fair_fee`: a break-even fee exists iff the cost is at most the unit's expected payoff; `fee_ge`: the fee exceeds the cost.
4. `ll_path`: the loop with committed fees is 690's with oc = f; one path for every sequence of states.

## Not claimed / OPEN
- The supplier's own household problem.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 720: supplier's own household problem.
- Nothing in this note stays OPEN.
