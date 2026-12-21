# Stage 1211: ComputeLiquidityCapitalCallEquilibrium

**Status: PARTIAL.** One project, one dated need at a time, supplied
commitment rule and stack ordering. Enforcement, appeals and governance
of the commitment rule are Waves 8/9.

## What this stage does

Through Stage 1210 the compute enterprise can be subscribed (Stage
1207), valued risk-adjusted (Stage 1210), reserved against (Stage 1199)
and pooled (Stage 1198), but a dated cash need: upkeep, replacement, a
shortfall state: has no financing leg of its own. This stage adds it:
owners under a prior commitment meet a pro-rata capital call, each
payment capped by that owner's liquid wealth in that state. The
liquidity stack is reserve first, pool payout second, capital call
last; non-payment dilutes at the issue price; failure states are
characterised statewise, not in expectation (Stage 1192 quantifier
discipline). Liquidity is not solvency: a solvent project with positive
value can fail at a date for want of cash, and no call schedule,
penalty or dilution threat extracts more than owners' liquid wealth in
that state. No debt instrument and no interest payment appears: a call
is equity paid in under prior commitment, and non-payment dilutes
rather than defaults.

## Results

- `call_clears_iff_liquid`: maximal capped pro-rata payments clear
  the call exactly when every owner's liquid wealth covers their share
  of the need. Shortfall is exactly the sum of binding liquidity caps,
  `∑ i, max (share i * need - liquid i) 0`, statewise. A
  zero-liquidity owner (the Stage 1183 hand-to-mouth case) pays
  nothing.
- `liquidity_equilibrium_exists`: an `OwnershipEconomy` with
  semistrictly quasi-concave utilities admits a liquid ownership
  equilibrium (`liquid_ownership_equilibrium`) that is individually
  rational against autarky (`liquid_individually_rational`). Exact
  clearing under strict monotonicity is
  `liquid_strict_monotone_clearing`, cited not restated (see
  corrections).
- `reserve_pool_call_stack`: residual need after reserve and pool
  layers is met exactly when it fits inside capped call capacity. An
  expected-cost-optimal reserve exists (Stage 1199
  `optimal_reserve_exists`) but with positive tail mass leaves
  positive insolvent mass, at most `κ`, and fails law-solvency
  (`expected_cost_optimum_not_solvent`); a pathwise reserve covering
  every state's loss leaves insolvent mass zero: the price of the
  quantifier. The pool layer pays at most premiums plus pool reserve
  in every state (Stage 1198 `Pool.hfund`).
- `nonpayment_dilutes`: call payments buy new units at the issue
  price: post-call shares sum to one, a non-payer with positive share
  is strictly diluted when anyone pays, share gains and losses sum to
  zero. Cash-bound forced issuance prices below the no-arbitrage price
  (`CashLimitedIssue.cash_short_price`), so the shortfall is issued at
  a discount to those who pay. Repeated issuance keeps shares on the
  simplex (Stage 1181 `share_dynamics`).
- `dilution_at_cash_limited_issue_price` (composition): Stage 1208
  `cash_limited_discount` gives the forced issue price, discount,
  subscriber gain and proceeds equal to cash. Call payments buy
  units at that price. Post-call shares sum to one. A non-payer
  with positive share is strictly diluted when anyone pays.
- `participation_in_commitment`: owners commit exactly when the
  commitment benefit covers the state-price value of the call
  obligation (Stage 1197 `priceOf`, additive over components); pool
  participation has the Stage 1198 premium-bound form
  (`participation_iff_premium_bound`); an uncommitted spot call is a
  voluntary subscription and does not clear above saving plus retained
  cash (Stage 1207 `subscriptions_cannot_exceed_saving`).
- `solvent_but_illiquid`: a budget solvent through the horizon in
  Stage 1149's cumulative sense (`solvent_iff_cumulative`), with
  strictly positive Stage 1210 equity value (`value_not_liquidity`),
  cannot meet a dated need above reserve plus pool plus callable
  capacity. Liquidity failure is a dated cash event, not a value
  event; free cash is cash less the reserve earmarking.
- `call_cannot_extract_beyond_liquid` (NEGATIVE): every payment
  schedule bounded by liquid wealth collects at most aggregate liquid
  wealth; a need above that bound is unmeetable by any schedule,
  penalty or dilution threat. Penalties reallocate shares, they do not
  create cash. Capped payments never exceed the need; capped capacity
  never exceeds aggregate liquid wealth.
- `calls_fail_together` (NEGATIVE): in a common-mode bad state where
  need is maximal and every owner's liquid wealth is minimal, callable
  capacity is minimal exactly when need is maximal, and a need above
  aggregate liquid wealth there fails under every payment schedule.
  The dispatch shortfall is likewise maximal in that state with
  positive shortfall mass (Stage 1202
  `pool_and_dispatch_fail_together`). Capital calls are not insurance
  against aggregate risk.

- Backfill witness/NEGATIVE (added in this round, not compiled here;
  CI confirmation pending): `call_clears_iff_liquid_witness` applies
  `call_clears_iff_liquid` by name to a one-owner call (share `1`, need
  `4`, liquid wealth `5`, capped payment `4`) with `hshare` and `hpaid`
  checked; `call_clears_iff_liquid_NEGATIVE_dropping_hshare` drops the
  named hypothesis `hshare` in the same model with share `2` and capped
  payment `5`, where `hpaid` still holds but the shortfall identity
  fails. Status stays PARTIAL; no label upgrade.

Definitions: `CapitalCall` (dated need, shares, statewise liquid
wealth, capped payments), `CallClears`, `cappedCapacity` (aggregate
capped pro-rata payments), `postCallShare` (dilution share formula).
15 declarations, each with `#print axioms`.

## Built on

`OwnershipLiquidityEfficiency` (`liquid_ownership_equilibrium`,
`liquid_individually_rational`, `liquid_strict_monotone_clearing`
cited), `IntegratedOwnershipEconomy` (`OwnershipEconomy`, `pg`),
`SequentialEconomy` (`vd`), Stage 1149 `ComputeFirmBudgetPath`
(`Budget.cash`, `Budget.reserve`, `Budget.freeCash`,
`solvent_iff_cumulative`), Stage 1199 `ComputeReserveOptimization`
(`optimal_reserve_exists`, `expected_cost_optimum_not_solvent`,
`reserveCost`), Stage 1198 `VoluntaryComputeRiskPool` (`Pool`,
`Participates`, `participation_iff_premium_bound`), Stage 1183
`NoBorrowingComputeEquilibrium` (hand-to-mouth owners as the
zero-liquidity case), `CashLimitedIssue` (`cash_short_price`),
`NoArbitrageIssue` (`pstar`), Stage 1208
`ComputeEquityIssueClearing` (`EquityIssue`, `issuePrice`,
`proceeds`, `cash_limited_discount`), Stage 1192
`StochasticComputeSolvency`
(`insolventMass`, `LawSolvent`), Stage 1202
`CommonModeComputeFailures` (`pool_and_dispatch_fail_together`,
`shortCommon`, `aggCommon`), Stage 1181 `UnequalPatienceComputeGE`
(`sharePath`, `share_dynamics`), Stage 1197
`StateContingentComputeClaims` (`priceOf`), Stage 1207
`EndogenousComputeSubscriptions`
(`subscriptions_cannot_exceed_saving`), Stage 1210
`RiskAdjustedComputeEquityValuation` (`equityValue`,
`value_not_liquidity`), `MarkovStationary` (`Law`), `LossReserve`
(`tailp`). All section-implicit citations supply named arguments.

## Supplied vs derived

Supplied: call commitment rule (pro-rata on shares), dated need,
owners' statewise liquid wealth, stack ordering, dilution issue price
and existing unit count, state prices, and the parameters of every
cited leg. Derived: clearing criterion and exact shortfall, liquidity
equilibrium with individual rationality, stack criterion with reserve
and pool legs priced, dilution accounting, participation bound,
illiquidity failure criterion, both NEGATIVE boundaries.

## Corrections to the design

- Stage 1208 `ComputeEquityIssueClearing` is imported. The forced
  issue price is bound in `dilution_at_cash_limited_issue_price`.
  The older `nonpayment_dilutes` leg still cites
  `CashLimitedIssue.cash_short_price` directly.
- The design's "strict monotone clearing pins the liquidity price" is
  not what `liquid_strict_monotone_clearing` proves: it gives exact
  clearing (positive prices, binding budgets, complementary
  slackness), not price uniqueness. Its conclusion is a let-bound
  conjunction, so it is cited in the module documentation rather than
  restated as a conjunct of `liquidity_equilibrium_exists`.
- The participation criterion is an accounting bound at supplied
  state prices (benefit against `priceOf` of the obligation), not a
  derived preference over commitment contracts; the pool form is
  Stage 1198's premium bound, cited.
- `solvent_but_illiquid` is stated against the stack capacity and
  Stage 1149 cumulative solvency rather than instantiating Stage
  1192 `failure_date_stochastic`, whose upkeep/clearing hypotheses
  belong to the viability path; the dated-cash-event content is the
  same separation of solvency, value and liquidity.

## Not claimed

That calls insure aggregate risk (opposite proved); that penalties or
dilution threats create cash (opposite proved); that solvency or
positive value implies liquidity (opposite proved); enforcement or
appeals for non-payment (Waves 8/9); governance of the commitment
rule (Wave 9); any almost-sure statement; any number about a real
enterprise.

Manifest, lakefile and axiom-log entries follow CI confirmation.
