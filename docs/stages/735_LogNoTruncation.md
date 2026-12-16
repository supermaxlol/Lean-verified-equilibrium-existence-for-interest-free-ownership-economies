# 735 LogNoTruncation (D4: 708 log rewards without truncation)

Status: PROVED

File: [`formal/LogNoTruncation.lean`](../../formal/LogNoTruncation.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 2 linter warnings, not errors).

Maximise the product of consumptions instead of the sum of logs. The product is continuous on the full compact
action set (zero at the boundary), so 726's `plan_attains` applies to an augmented system that carries the running
product as a state (`raug = 0`, `faug`, `gaug`). `log_optimal`: the maximiser exists; if any feasible plan has a
positive product, the maximiser's product is positive and its sum of logs is at least that of every feasible plan
with positive product (plans with a zero product have log value −∞). No truncation of the log is needed.
Nothing in D4 stays OPEN.
