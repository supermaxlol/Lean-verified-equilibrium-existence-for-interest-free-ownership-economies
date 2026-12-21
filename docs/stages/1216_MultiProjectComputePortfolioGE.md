# Stage 1216: MultiProjectComputePortfolioGE: many projects, one saving pool


Status: **PARTIAL**. Clearing predicate has no price. Price existence and accounting assembly are separate. Clearing at clearing prices with price derived allocations is not proved.
**Status: PARTIAL.** Restricted-form multi-project clearing given
supplied demand forms, cash-flow processes, state prices and the
institutional rules of Stages 1207–1215. Integrated in v2.31, compiled in the library;
CI compiles the integrated library. This stage closes Wave 7 (endogenous
productive finance); the v2.34 release gate follows it and is not
executed here.

## What is proved

Many compute projects compete for the same household saving.
Issue prices clear jointly, household portfolios allocate across
projects, and the Stage 1173 funding identity holds project by
project and in aggregate. Channel discipline at system level:
primary subscriptions (1207/1208) and retained cash (1212) fund
investment; secondary trades (1213) move cash between households
and net to zero in aggregate funding; capital calls (1211) reach
the firm only under prior commitment and only up to liquid
wealth. Price, funding and physical capacity remain three
different objects. No debt instrument and no interest payment is
introduced as a financing leg; fixed and senior claims appear
only as boundary comparisons.

- `MultiProjectGE` / `Clears`: price per project, household
  allocations across projects, subscribed and sought funds,
  saving, retained cash, and the goods/compute investment legs.
  Clearing is subscribed equals sought per project, portfolios
  exhaust saving, subscribed equals allocated saving plus
  retained cash with the channels separate, and Stage 1173
  `Funding` holds per project.
- `multi_project_clearing_exists`: joint clearing prices under
  stated demand continuity and boundary conditions
  (`MultiIssueEquilibrium.multi_issue_exists`), explicitly in
  the log case (`log_exists`), uniquely in the CRRA case
  (`CRRAMultiIssue.crra_exists_unique`, curvature written `σ` at
  this boundary, not the compute exponent `γ`). The log prices
  assemble into a clearing `MultiProjectGE` with subscribed
  funds equal to price times log demand. Restricted existence
  only; general equilibrium existence with production is
  Wave 10 (Stage 1244).
- `aggregate_funding_identity`: aggregate goods plus compute
  investment equals aggregate saving plus aggregate retained
  cash; aggregate subscribed equals aggregate sought; secondary
  trades net to zero and no positive top-up to aggregate compute
  investment is funded by secondary volume (Stage 1213
  `secondary_creates_no_funding` at the aggregate identity).
- `relative_prices_risk_adjusted`: project value is expected
  owner cash flow plus covariance with aggregate income, the
  covariance leg being stock times price covariance (Stage 1210
  `covariance_discount_signed`). At equal expected cash flow the
  more negatively covarying project has strictly lower value
  and, subscribed at value, raises strictly less primary cash.
  Capital allocation is risk-priced, signed.
- `diversification_floor`: portfolio variance share is
  `ρ * σ2 + (1 - ρ) * σ2 / n`, floored at `ρ * σ2`, and at full
  correlation independent of project count (Stage 1202). The
  optimal allocation (`MultiFund.tau_opt`) sums to the fund
  total (`sum_tau`); clearing returns with strictly positive
  interior allocations exist (`MultiFund.multi_fund`) and are
  unique under the stated smallness condition
  (`MultiFundUnique.multi_fund_unique`).
- `acceptance_tests_wave7`: the nine wave legs bundled at their
  integrated forms (table below).
- `regressions`: one project recovers the Stage 1209
  `FundingClearing` object and identity; the Stage 1186 worked
  economy is recovered at its exact aggregates (K = 8, C = 4,
  Kc = 4, consumption 8, saving plus retained 6); zero saving
  and zero retained cash fund zero investment
  (`no_external_funds`).
- `worked_example_multi_project`: two projects, two households,
  aggregate saving plus retained 6 continuing the Stage 1186
  lineage. Prices 2 and 3, subscribed 3 per project, replacement
  of a stock of 4 at outflow rate `1 / 2` funded exactly per
  project, one discounted issue transfer of exactly `3 / 16` to
  subscribers, one liquidity call of 1 met exactly. All exact
  rational arithmetic.
- `boundaries_wave7` (NEGATIVE, bundled): subscriptions bounded
  by saving (1207), monopoly issuance bounded by budgets (1208),
  funding clearing is not physical capacity (1209), expected
  discounting biased by exactly the covariance term (1210),
  calls bounded by liquid wealth and failing together in common
  states (1211), full payout liquidates replacement (1212),
  secondary volume funds nothing (1213), senior fixed claims
  reintroduce default (1214), resolution shifts loss and never
  deletes it (1215), diversification floored by common mode
  (1202), state prices not unique under incomplete markets
  (1200). No complete endogenous-finance claim.

## Acceptance table (Wave 7)

| Leg | Stage | Theorem cited | What it establishes |
|---|---|---|---|
| Subscriptions | 1207 | `subscription_clearing_exists` | Clearing allocation rate exists iff sought funds lie between retained cash and retained plus saving; rate unique |
| Issue price | 1208 | `issue_clears_at_pstar` | Sufficient subscriber cash clears at the no-arbitrage price with zero subscriber gain |
| Funding clearing | 1209 | `replacement_funded_at_clearing` | Replacement fundable iff its cost fits saving plus retained less goods investment; gap priced as shortfall |
| Valuation | 1210 | `value_state_price` | Equity value is the state-price sum of owner cash flow, exhausted by shares |
| Liquidity | 1211 | `call_clears_iff_liquid` | A capital call clears iff every owner's liquid wealth covers their share; shortfall is the sum of binding caps |
| Retention | 1212 | `optimal_retention_exists` | Least retention holding the target fund exists, is unique, and maximises payout among feasible policies; retention below it misses the target for non-negative rates (`0 ≤ r`, matching Stage 1212's restatement) |
| Secondary market | 1213 | `secondary_creates_no_funding` | Secondary cash nets to zero; no top-up to investment is funded by trading at any volume |
| Loss priority | 1214 | `waterfall_exhausts` | Waterfall payments exhaust receipts up to total dues; shortfalls sum to the statewise shortfall |
| Resolution | 1215 | `limited_liability_accounting` | Owner loss capped at equity, excess is write-off, assets plus write-offs equal dues plus residual |

Regressions: one project recovers Stage 1209; Stage 1186 worked
aggregates recovered; zero saving plus zero retained recovers
`no_external_funds`.

## Supplied vs derived

Supplied: project set, cash-flow processes, demand forms, state
prices, and the rules of Stages 1207–1215 (rationing rule, call
commitment, retention objective, priority order, resolution
trigger). Derived: joint clearing in restricted forms, aggregate
identity, signed relative pricing, diversification floor,
acceptance, worked example.

## Corrections to design (flagged)

- Stages 1204–1206 (`ComputeSystemViability`,
  `PostShockComputeRecovery`, `ComputeResilienceWelfareBoundary`)
  are integrated since the design was written, contrary to the
  design's retained-open note. They are not imported or restated
  here; the system viability, recovery and resilience legs stand
  as their own modules and slot into a later assembly without
  restatement. The v2.34 gate condition "land 1204–1206 first"
  is therefore already met on that point; manifest and axiom-log
  sync, full build and publish remain gate work, not done here.
- Design theorem 4's "optimal portfolio interior iff project
  returns not perfectly correlated" is not a proved result in
  that form. Stated instead in proved form: interior allocations
  (`tau > 0`) under `MultiFund.multi_fund`'s stated return
  condition, and the correlation statement as the Stage 1202
  floor with full-correlation count-independence. No correlation
  threshold for interiority is claimed.
- Design theorem 3's "fund less at equal expected cash flow" is
  stated with the subscription-at-value hypothesis made explicit
  (`hsub`): value ordering is derived; the funding ordering
  follows only where subscribed funds are set at value.
- The one-state regression is stated as recovery of the Stage
  1186 worked economy and its aggregates, not as a leg-by-leg
  re-derivation of `acceptance_tests`.
- Direct imports added beyond the design list for names used in
  statements: `FirmComputeInvestmentFunding` (1173 `Funding`,
  `no_external_funds`), `ComputeReplacementPolicy` (`required`
  in the worked example), `StrategicIssuance` (`buyerGain`).
  Other cited names resolve through the listed imports, as
  elsewhere in the library.

## Limits

Restricted-form clearing: supplied demand continuity or log/CRRA
forms, supplied cash-flow processes and state prices, one date
of joint clearing. Retained opens: ESC evidence and recognition
endogeneity (Wave 8, 1217–1226), issuance and retention
governance across dates (Wave 9), general equilibrium existence
with production (Wave 10, Stage 1244), almost-sure ruin and
history measures. Ownership split across households is not
unique and is not claimed to be. Manifest, lakefile and
axiom-log entries follow CI confirmation at the wave boundary.


## Backfill witness/NEGATIVE (not compiled locally)

Check-first found no witness/NEGATIVE pair in the formal module or
this note. Added `aggregate_funding_identity_witness` (one
household, one project: allocation/saving/subscribed/sought `1`,
retained `0`, goods investment `0`, compute investment `1`,
zero-trade secondary market at price `2`; clearing and side
hypotheses checked, headline applied by name) and
`aggregate_funding_identity_NEGATIVE_dropping_hclear` (same model,
sought raised to `2`, dropping the named hypothesis
`hclear : Clears e`; other hypotheses retained,
subscribed-equals-sought leg fails), with qualified
`#print axioms` for both. Declaration count corrected to 12
(10 before, +2). Status remains PARTIAL; no label upgrade. These
additions were not compiled locally; CI is the verdict.
