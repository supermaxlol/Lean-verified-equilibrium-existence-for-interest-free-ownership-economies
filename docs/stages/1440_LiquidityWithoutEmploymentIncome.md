# Stage 1440 — LiquidityWithoutEmploymentIncome

# Liquidity without employment income (Stage 1440)

Roadmap 1417--1466, Milestone 25 (1437--1441), Stage 1440: derive
household liquidity demand, payments and settlement without wage
dependency. Wages traditionally arrive on a schedule that payments are
timed around; ownership income arrives on its own schedule. This layer
separates solvency over a period from liquidity at a date: a household
can own claims worth more than its payments due and still fail to
settle if the dividend has not landed and the liquid buffer is too
small. The derived objects are the settlement gap, the minimum buffer
that closes it, and the exact condition under which zero-wage settlement
is feasible.

**Results.**

* `settlement_gap_formula`: the gap is payments due less buffer less
  dividends received by the settlement date.
* `settlement_feasible_iff`: settlement is feasible exactly when buffer
  plus received dividends covers payments due.
* `minimum_buffer`: the required buffer is payments due less received
  dividends, and holding exactly that buffer makes the gap zero.
* `buffer_monotone`: a larger buffer never worsens the gap; each extra
  unit of buffer cuts the gap by one unit.
* `liquidity_without_employment_income` (headline): gap formula,
  feasibility equivalence and minimum buffer jointly, at zero wages.
* `solvent_but_illiquid_NEGATIVE` (NEGATIVE): payments due `50`, buffer
  `10`, dividends received by the date `20`, but dividends due later in
  the period `60`. Period income covers payments; the settlement gap is
  still `20`. Solvency is not liquidity.
* `no_buffer_NEGATIVE` (NEGATIVE): payments due `50`, no buffer,
  dividends received `50` only after the date, so received by the date
  is `0` and the gap is the full `50`. Ownership income that arrives
  late settles nothing on time.
* `witness_concrete`: payments due `50`, buffer `20`, dividends
  received `40`, later dividends `10`: gap `-10`, settlement feasible
  with `10` to spare, minimum buffer `10`, at zero wages.

**Supplied:** payments due at the date, the liquid buffer, dividends
received by the date and dividends due later. No payment system,
credit line, overdraft price or dividend calendar is supplied.
**Derived:** the settlement gap, feasibility, the minimum buffer,
buffer monotonicity and both NEGATIVEs.

**Built on.** `FinancingClaims` (Stage 1067), `AutomationOwnership`
(Stage 251), cited as proved there, not re-derived. Stages 1437--1439
are prose-cited only; the stages are integrated.

**Status: PARTIAL.** The one-date settlement arithmetic is complete as
stated. Not yet joined: many dates and dividend calendars, credit and
overdrafts, payment-system netting, buffer choice under uncertainty,
and joint equilibrium (1441).

**Not claimed.** No claim that any household holds these buffers, that
dividends arrive on any stated schedule in fact, or that settlement
systems would fail or succeed. No number about any real household,
bank or payment system.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`EndogenousLiquidityDemand.optimal_balance`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
