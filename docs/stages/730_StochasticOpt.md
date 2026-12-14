# Stage 730 — StochasticOpt

Status: PROVED

File: [`formal/StochasticOpt.lean`](../../formal/StochasticOpt.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 2 linter warnings, not errors).

Extends 726 to random transitions with finitely many shocks. The values are continuous (`V_cont`), no policy beats
V (`policy_le`), and the greedy policy attains V (`policy_attains`).

## OPEN
- Infinite horizon.
- Log rewards without truncation.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 735, 736, 739, 740, 744, 746: infinite horizon; log without truncation.
- Nothing in this note stays OPEN.
