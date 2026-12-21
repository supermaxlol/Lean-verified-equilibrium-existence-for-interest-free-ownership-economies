# Stage 728 — IncomeMultiplier

Status: PARTIAL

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

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said NEGATIVE; mismatch flagged, no label upgrade).
`spend_lt_witness` applies `spend_lt` and `spend_scaled` by name to one state/project (`Fin 1`) with belief/payoff/holdings `1`, savings `S = 2`, income `y = 1`: `phi = 1 / 2`, spending at income-adjusted reservation prices is below `2`, and the `phi`-rescaled prices exhaust the budget.
`spend_lt_without_pos_income_NEGATIVE` drops the named hypothesis `hy : 0 < y` with `y = 0` in the same model; then `phi = 1` and by `spend_resvY` spending is exactly `2`, not below savings.
Added this round; no CI compile or axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
