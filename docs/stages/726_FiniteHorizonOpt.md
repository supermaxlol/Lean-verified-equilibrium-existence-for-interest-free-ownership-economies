# Stage 726 — FiniteHorizonOpt

Status: PROVED

File: [`formal/FiniteHorizonOpt.lean`](../../formal/FiniteHorizonOpt.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

Covers 708's open item (existence of optimal policies in size-reactive environments). Setup: deterministic
transitions, a fixed compact action set, continuous reward, transition and terminal value. Then:
- `V_cont`: the backward-induction values are continuous.
- `plan_le`: no feasible plan beats V.
- `plan_attains`: some plan attains V, so an optimal plan exists.

## Not claimed / OPEN
- Log rewards need the consumption rate truncated to [δ,1−δ], which is assumed here. Proving the optimum is interior is not done.
- Stochastic transitions and the infinite horizon are not covered.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 735, 736, 739, 740, 744: log without truncation; infinite horizon; stochastic.
- Nothing in this note stays OPEN.
