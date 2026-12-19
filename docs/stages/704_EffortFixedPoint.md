# Stage 704 — EffortFixedPoint

Status: PARTIAL

Scope check: Says it closes 681's effort item, but uniqueness, closed graph and compact range are only argued on paper. The claims below are limited to what the Lean states.


File: [`formal/EffortFixedPoint.lean`](../../formal/EffortFixedPoint.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

Closes 681's within-period effort item: a contract value `m` consistent with the effort and equilibrium it induces.

## Results
1. `effort_fixed`: continuous valuation mapping a box into itself has a consistent `m` (Brouwer).
2. `effort_equilibrium`: continuity follows from unique period equilibria with closed graph and compact range (651's `cont_of_unique`).
3. `effort_unique`: valuation Lipschitz with constant < 1 ⇒ consistent `m` unique.

## Not claimed / OPEN
- Instance check (unique + closed graph + compact) for every 507 setup is PROVED ON PAPER only, as for 651.
- Uniqueness without the contraction condition (multiple self-fulfilling effort levels possible).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 714: effort selection (least/greatest consistent value).
- 714 assumes the valuation is monotone in m; 750 proves that only when control is fixed. The vote-reactive case stays OPEN.
