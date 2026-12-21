# Stage 1197: State-contingent compute claims

Module: `formal/StateContingentComputeClaims.lean`
Namespace: `StateContingentComputeClaims`
Status: **PARTIAL**

Wave 6 (risk allocation, incomplete markets, viability). Stage 1194
characterised the transfers that would share compute-economy income
risk; this stage prices the instruments. Claims paying in specified
shock states are one object (`Claim S`), and the stage answers what a
claim costs at an interior optimum, which transfers trading can
implement, and where the boundary lies. Payoff, span and default
statements are *statewise*; price-versus-expected-payoff comparisons
are *in expectation* under a supplied law; no almost-sure claim is
made. Stage 1195's stationary law is integrated but no leg here needs it:
beliefs `π` and the law `μ` are supplied, and a stationary law can
instantiate them later without restatement.

**Supplied:** the traded claim set `d` and its prices, the income/wage
process, beliefs and law, utilities. **Derived:** state prices and
marginal-utility proportionality at claim level, the wage-insurance
premium and its positivity criterion, the span criterion, the
covariance sign of the price discount, the default-free criterion, and
the two NEGATIVE boundaries.

## Results

- `Claim`, `priceOf`, `Span`, `wageClaim`: payoff vector by state;
  price at state prices `ψ`; span of traded payoffs reusing
  `IncompleteNegishi.Mset` (not redefined); the one-sided wage-floor
  claim `max (F - w s) 0`.
- `state_prices_compute` (statewise): at an interior optimum over
  claims (Stage 643 `Optimum`, payoff matrix `R s j = d j s`), positive
  state prices represent every claim price, every portfolio costs the
  state-price value of its payoff, and each claim's marginal-utility
  value is proportional to its price with positive factor `lam`
  (Stage 643 `state_prices`, `m_prop`, `mv_pos`, named arguments
  throughout).
- `wage_income_process` (statewise): the wage bill to be insured is
  Stage 1193's, share `1 - α - γ` of output on every history
  (`clearing_every_history`).
- `wage_insurance_priced` (statewise + price): the floor claim lifts
  wage income to exactly `max (w s) F`; its premium is positive iff
  some positive-price state has wage below the floor: insurance is
  bought, not free. Necessity retained from Stage 1194: any transfer
  holding consumption constant across two states moves by minus the
  wage difference.
- `span_characterisation` (statewise): implementable by trading iff in
  `Span d`; spanned claims priced by portfolio cost
  (`IncompleteNegishi.cost_qp`). Statewise budget balance (Stage 1194
  `Balanced`) is separate from span membership, by counterexample in
  both directions: a balanced transfer outside the span of zero
  claims, and a spanned payoff that is not balanced.
- `complete_span_recovers_borch` (statewise + in expectation): with
  Arrow–Debreu span, Stage 1194's Borch allocation satisfies its
  first-order condition (`borch_compute_income`), is implementable and
  priced by portfolio cost; log households recover
  proportional-to-shares sharing (`log_benchmark`), the knife-edge.
- `claim_covariance_discount` (in expectation): at state prices
  `ψ s = μ s * g s` with `E_μ[g] = 1`, price is expected payoff plus
  `cov μ x g` (Stage 1189 `cov`): claims paying in high-income states
  are cheap relative to expected payoff, claims paying in low-income
  states dear. The full wage-insurance transfer covaries
  non-positively with the wage (Stage 1194), and in the two-state
  example with marginal utility high in the low-wage state the floor
  claim's price strictly exceeds its expected payoff.
- `default_free_claims` (statewise): default-free against income plus
  reserve iff covered statewise (Stage 853 `IsDefaultFree`); a floor
  within worst-state resources is delivered exactly (Stage 1194
  `floor_capacity`); a safe payoff above resources in one state is
  unbacked (Stage 853 `no_unbacked_safe_payoff_above_min`) and the
  reserve-backed floor falls strictly short there.
- `unspanned_wage_risk` (NEGATIVE, statewise + in expectation): linear
  equity claims span only payoffs proportional to output, so equal
  output in two states forces equal spanned payoff there while the
  wage-floor claim differs when the wage straddles the floor: the
  floor claim is outside the span, signed residual exactly the
  shortfall `F - w s₁ > 0`. Stage 1194's `linear_equity_not_insurance`
  restated as a span failure, with its covariance and gap-amplification
  legs.
- `state_prices_not_unique_incomplete` (NEGATIVE): adding any `η`
  pricing every traded claim at zero leaves claim prices unchanged.
  Exhibited: one safe claim on two states, proper span, two strictly
  positive state price vectors pricing the safe claim at `1` and the
  untraded low-state claim at `1 / 2` versus `1 / 4`. No-arbitrage
  does not pin the price of untraded risk.

## Design corrections / deviations

1. **Proportionality at claim level.** The design's "state prices
   proportional to marginal utility" is the construction inside Stage
   643's proof (`ψ s = π s * u' (c s) / lam`), not the stated
   conclusion of `IncompleteStatePrices.state_prices`, which is
   representation only. `state_prices_compute` therefore proves the
   exact claim-level form from `m_prop`/`mv_pos`: marginal-utility
   value of each claim `= lam * q j` with `lam > 0`.
2. **`price_cov_bridge` not cited directly.** Stage 1189's bridge is
   specialised to a single-asset CRRA price (`CorrelatedCRRA.priceC`
   on a product state space). The general-claim identity
   `price = expected payoff + cov` is proved directly from Stage
   1189's `cov` definition; same decomposition, general claim.
3. **Span obstruction stated algebraically.** The design's "wage and
   output not perfectly correlated" is replaced by the exact
   obstruction: two states with equal output and wage straddling the
   floor. Span failure is algebraic, not statistical; no correlation
   hypothesis is needed or used.
4. **Floor claim is one-sided.** `wageClaim` pays `max (F - w s) 0`,
   removing downside below `F`, unlike Stage 1194's full transfer
   `F - w s` which removes all wage variation. The necessity leg and
   the covariance leg cite the full transfer; the priced instrument is
   the floor claim. Flagged in the module doc.
5. **Stage 1195 integrated, not joined.** The design predates
   `StationaryDistributionComputeGE` landing in `formal/`. No leg of
   1197 needs a stationary law; `π`/`μ` remain supplied so 1195 can
   instantiate them later without restatement.
6. **Payoff conventions bridged explicitly.** Stage 643's
   `SpannedPortfolio.pay` uses `R s j * v j`; `IncompleteNegishi.pay`
   uses `θ j * d j s`. The optimum is stated with `R s j = d j s`, so
   both conventions describe the same portfolio payoff; `cost_qp`
   then prices spanned claims in claim notation.

## Limits

PARTIAL: prices at a given interior optimum and a given claim set.
Which claims trade is Stage 1198 (voluntary pool); equilibrium
formation of claim prices is Stage 1200. Beliefs and the law are
supplied. The Borch leg assumes the optimal contract, as in Stage
1194. Not claimed: dividends or linear equity insure wages (the
opposite is proved); state prices unique under incomplete markets
(the opposite is proved); aggregate risk priced or diversified away
inside the economy; any almost-sure statement; any number about a
real economy.

Imports: `IncompleteStatePrices`, `IncompleteNegishi`,
`ComputeIncomeRiskSharing`, `CorrelatedComputeShockLaw`,
`RiskSharingContracts`, `StochasticWorkerOwnerGEPartialDepreciation`.
Manifest, lakefile root and axiom-log entries follow CI confirmation.

## Backfill witness / NEGATIVE

Status remains **PARTIAL**; no label upgrade. The module now has
4 definitions + 11 theorems, each theorem with qualified
`#print axioms`. `wage_insurance_priced_witness` applies
`wage_insurance_priced` by name at wages `![0, 1]`, floor `2`,
constant state prices `1 / 2` and uniform law, with premium `3 / 2`.
`wage_insurance_priced_drop_hψ_NEGATIVE` keeps those wages and floor,
drops the named hypothesis `hψ` at `ψ = ![1, -10]`, and shows the
premium-positivity criterion then fails (premium `-8`). These
additions were not compiled in this backfill round; CI is the verdict.
