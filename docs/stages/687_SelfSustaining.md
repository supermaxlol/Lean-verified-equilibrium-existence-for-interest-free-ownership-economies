# Stage 687 — SelfSustaining

Status: PARTIAL

File: [`formal/SelfSustaining.lean`](../../formal/SelfSustaining.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

- `savings_floor`: if saving propensities are at least `a` and income is at least `α + g·ΣS` with `ag < 1`, then total savings stay at least `min(ΣS_0, aα/(1−ag))`. This is positive when `α > 0`.
- `savings_ceiling`: if propensities are at most `b`, income is at most `M + G·ΣS` and `bG < 1`, then total savings stay at most `max(ΣS_0, bM/(1−bG))`.
- `capacity_floor`: if equilibrium investment in `j` is at least `ι` and `0 < d ≤ 1`, then capacity stays at least `min(X_0, (1−d)ι/d)`.
- `floor_needed`: without the income floor, savings `(ag)^t x_0` satisfy the recursion and die out.

OPEN: deriving the income and investment floors from the 507 primitives. A positive surplus share with positive surplus is the candidate.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 709, 724: income and investment floors from primitives.
- Nothing in this note stays OPEN.
