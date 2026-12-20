# Stage 852 — OwnershipLiquidityEfficiency (secondary equity liquidity and the exact Pareto-efficiency boundary)

Status: **PARTIAL**. Liquid equilibrium existence is proved. Efficiency assumes spanning, interior holdings, supplied shadow weights, a valuation identity, enterprise optimality and exact clearing. Shadow weights are not derived from household optimality.

File: [`formal/OwnershipLiquidityEfficiency.lean`](../../formal/OwnershipLiquidityEfficiency.lean) (8 audited declarations; imports DynamicIntegratedEconomy). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Stage 847 (`DynamicIntegratedEconomy`) established that sequential date-by-date budgets without intertemporal
credit can fail Pareto efficiency (`integrated_date_budgets_inefficient`), and only proved Pareto efficiency
under an exogenous alignment assumption (`integrated_first_welfare`). Here we extend Stage 846's
`OwnershipEconomy` (without changing any of its fields) by allowing households to trade non-negative direct
enterprise equity `s i j ≥ 0` at date `d₀` at the endogenous equity price `v j` — pure secondary ownership
liquidity, with no short-selling, no borrowing, and no fixed interest rate, and state the exact conditional
conditions under which ownership liquidity restores Pareto efficiency and the exact conditions under which it
still fails.

## Proved

- **Liquid integrated ownership equilibrium (`liquid_bounded`, `liquid_ownership_equilibrium`)**:
  for any `OwnershipEconomy` with semistrictly quasi-concave utilities, a simultaneous Kakutani equilibrium
  `z = (pv, x, h, s, y, u)` exists with unbounded consumption `x i ≥ 0`, voluntary fund holdings `h i ≥ 0`,
  non-negative secondary direct equity holdings `s i j ≥ 0` (`∑ i, s i j + ∑ f, A f j ≤ 1`), enterprise value
  maximisation, fund acquisition/reserve/evidence optimality, strict solvency at every date, and clearing in
  all goods and ownership markets.
- **Individual rationality and exact clearing (`liquid_individually_rational`,
  `liquid_strict_monotone_clearing`)**:
  every household weakly beats keeping its founding shares (`h = 0, s = θ₀`), and under strict monotonicity
  every goods price is strictly positive, every date budget binds, date-`d₀` goods clear with exact equality,
  and equity satisfies complementary slackness `v j * (1 − ∑ i, s i j − ∑ f, A f j) = 0`.
- **Conditional first welfare theorem from pure ownership liquidity (`liquid_ownership_pareto_efficient`)**:
  when a subset of enterprises `spanJ` spans the later operating dates with strictly positive state weights
  `lw d > 0` (`lw d₀ = 1`, `v j = ∑_{d ≠ d₀} lw d * vd p d (y j)`), every household holds strictly interior
  equity `s i j > 0` for `j ∈ spanJ`, enterprises maximise intertemporal value `∑ d, lw d * vd p d (y j)`,
  and markets clear with equality (`h = 0`), then the liquid ownership equilibrium is **Pareto efficient** —
  the intertemporal shadow weights are supplied, not derived from household optimality,
  without debt or forward-sales contracts.
- **Capitalized interior Pareto-efficient witness (`capitalized_liquid_efficient_witness`)**:
  in `liquidEffEconomy` (2 households, 2 dates, aggregate resources `(10, 10)` with `8` date-1 units
  capitalized inside enterprise `()`), the explicit interior equilibrium (`p₀ = 1/9, v = 8/9, p₁ = 1`,
  `s false = 7/8 > 0`, `s true = 1/8 > 0`) strictly improves both households over autarky and is globally
  Pareto efficient via `liquid_ownership_pareto_efficient`.
- **Two sharp failure counterexamples (proved limits)**:
  1. *Inalienable future income (`inalienable_income_inefficient`):* in `inalienableEconomy` — same utility
     `logU` and same aggregate resources `(10, 10)` as `liquidEffEconomy`, but with the `8` date-1 units held
     as inalienable endowments (`Y = {0}`) — **every** liquid equilibrium is strictly Pareto-dominated by the
     feasible reallocation `inalienSwap` (`false ↦ (2, 9)`, `true ↦ (8, 1)`).
  2. *Incomplete state span (`incomplete_span_inefficient`):* in `incompleteSpanEconomy` (3 dates `0, 1, 2`
     and 1 enterprise paying identical output in states `1` and `2`), **every** liquid equilibrium gives both
     households utility `≤ 32`, strictly Pareto-dominated by `spanSwap` achieving `(49, 49)`.

## Not claimed

- Universal Pareto efficiency of liquid ownership equilibria: efficiency requires both capitalization of
  transferable future cash flows (interior non-shorted holdings) and state spanning across operating dates,
  as disproved directly by `inalienable_income_inefficient` and `incomplete_span_inefficient`.
- Short-selling of enterprise shares or credit borrowing against inalienable future endowments.

## Witness and NEGATIVE (backfill)

Witness and NEGATIVE were already present in the formal file, so no formal change was made in this round, and there is no separate `Witness852` module. The note label **PARTIAL** matches the formal header (`Status: PARTIAL. ...`); no label is upgraded. `capitalized_liquid_efficient_witness` is the concrete capitalized interior Pareto-efficient witness in `liquidEffEconomy` (via `liquid_ownership_pareto_efficient`), and `inalienable_income_inefficient` and `incomplete_span_inefficient` are the two sharp failure counterexamples (inalienable future income and incomplete state span).
