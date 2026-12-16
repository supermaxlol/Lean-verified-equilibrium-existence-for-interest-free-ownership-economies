# Stage 728 — IncomeMultiplier

Status: NEGATIVE

File: [`formal/IncomeMultiplier.lean`](../../formal/IncomeMultiplier.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

This is A3's exact obstruction. With reserve income y > 0, spending at the income-adjusted reservation prices is
S·φ, where φ = Σ π W/(W+y) < 1 (`spend_resvY`, `phi_lt_one`, `spend_lt`). The planner with fixed weights S_h
(the 492 route) therefore no longer decentralises. The right prices are reservation/φ (`spend_scaled`), so the
weights would have to be S_h/φ_h, which depend on the allocation. That is a Negishi fixed point.

## OPEN
- Equilibrium existence with reserve income (needs the Negishi weight fixed point). Storage (698) stays the proved route.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 748, 749: A3 equilibrium with reserve income.
- Nothing in this note stays OPEN.
