# Stage 1222: ContingentComputePaymentRights: receipt rights as contingent claims

**Status: PARTIAL.** Pricing, default-freedom, span and waterfall
results given supplied state prices (or traded span), shares and
settled-receipts payoff process. Integrated in v2.31, compiled in the library; CI is the
integrated library build. No this stage is integrated and published in v2.33; the next gate is
v2.35 after Stage 1236.

## What is proved

A recognised payment right is a claim on settled receipts, and settled
receipts are state-contingent. This stage joins `FinancingClaims`
(triggered obligations become assignable claims totalling what the
book owes) with Stage 1197 (abstract state-contingent claims priced
at state prices, span characterised). `PaymentRight` is holder, share
and realised-settled-receipts payoff by state; `rightClaim` is the
share of that payoff as a Stage 1197 claim, `rightPrice` its
state-price value. Recognised, settled and cash remain three
different stocks throughout: the payoff is settled receipts, the
price is not cash, and recognition is not truth.

- `rights_from_obligations`: claims on a triggered book total exactly
  what the book owes (`FinancingClaims.claims_total`), each sourced
  in the book and first held by its payee (`claims_source`);
  assignment changes holder only (`assign_keeps`), selling any set of
  claims leaves the total owed unchanged
  (`EscTransition.payment_claims`), settlement discharges the same
  amount to the same payee (`EscPrimitives.settle_of`). Transfer
  neither creates nor destroys obligation.
- `contingent_right_priced`: price is linear in the share; at state
  prices `μ s * g s` it is the share of expected settled receipts
  plus the share of the covariance term, so rights paying in
  high-price states price above their expected payoff share when the
  covariance is non-negative (Stage 1197
  `claim_covariance_discount`); shares summing to one exhaust receipt
  value (`ComputeClaims.claims_conserve`); a full-share right on the
  Stage 1126 owner cash-flow claim recovers the Stage 1210
  state-price sum (`value_state_price`), and `rightPrice` is Stage
  1210 `equityValue` at the right.
- `contingent_never_defaults`: share in `[0, 1]` never promises more
  than realised settled receipts in any state, is default-free
  against those receipts (Stage 1197 `default_free_claims`), shortfall
  zero in every state; a fixed floor within worst-state receipts is
  delivered exactly. Contingency, not seniority, removes the default
  state.
- `span_and_residual`: a right in the span of traded claims is
  replicable and priced by portfolio cost (`span_characterisation`);
  price vectors agreeing on traded claims can disagree on unspanned
  receipt rights: wage-floor form (`unspanned_wage_risk`) and the
  exhibited low-state claim at `1 / 2` versus `1 / 4`
  (`state_prices_not_unique_incomplete`). Recognition risk is the
  unspanned component until Stages 1218–1221 shrink it.
- `waterfall_rights_form`: priority payment from a settlement pool
  pays `min pool total`, never overpays, seniors first, exhausts or
  pays all (`waterfall_sum`, `waterfall_le`, `senior_first`,
  `exhaustion`); par feasible iff reserves cover total
  (`reserved_par`), below par someone is below par (`par_trilemma`),
  pro rata pays out exactly the assets (`nav_total`).
- `delayed_rights_backlog`: no-loss accounting (`DelayedClaims.no_loss`,
  `fund_accounts`) and clearing once cumulative inflow covers claims,
  in explicit finite time under a surplus margin (`cleared`,
  `clear_by`). Delay is backlog, not default.
- `contingent_right_not_cash` (NEGATIVE): positively priced right,
  exactly zero receipts when settled amounts do not move (Stage B1
  `recognised_unsettled_not_cash`), zero cash funds no positive spend
  (Stage 1210 `value_not_liquidity`); sale is zero-sum
  (`sale_zero_sum`) and creates no funding: proceeds are the buyer's
  cash bounded by saving plus retained (Stage 1213
  `secondary_creates_no_funding`).
- `fixed_right_reintroduces_default` (NEGATIVE, headline): fixing the
  amount above realised receipts in some state reintroduces exactly
  the default state the contingent form eliminates: positive
  shortfall, state in the default set, some claimant unpaid (Stage
  1214 `senior_fixed_claim_reintroduces_default`), fixed claim not
  default-free: while the share form's shortfall there is zero.

- `ledger_right_never_defaults`: payoff in each state is Stage 1217
  ledger receipts in that state. At share in `[0, 1]` the right
  never defaults against those receipts. Cumulative receipts
  telescope to the settled stock change (`ledger_telescope`).
  Receivables stay non-negative at reachable records
  (`settled_le_owed_ledger`). Non-negative receipts are supplied.
- `share_above_one_defaults_NEGATIVE` (NEGATIVE): dropping
  `share ≤ 1` makes the claim exceed receipts. Default-freedom
  fails. The shortfall is positive.
- `headline_witness` (backfill witness, not compiled in this round,
  no CI verdict in evidence): `contingent_never_defaults` applied by
  name at share `1 / 2` on settled receipts `![4, 8]` over two
  states; never-above-receipts, default-free and zero-shortfall legs
  stated.
- `hpay_drop_NEGATIVE` (backfill NEGATIVE, not compiled in this
  round, no CI verdict in evidence): same holder and share, dropping
  the named hypothesis `hpay` (`∀ s, 0 ≤ r.payoff s`) at receipts
  `![4, -8]`; the never-above-receipts leg fails in the second state
  (claim `-4` against receipts `-8`). Fourth NEGATIVE boundary,
  after `contingent_right_not_cash`,
  `fixed_right_reintroduces_default` and
  `share_above_one_defaults_NEGATIVE`. Label remains **PARTIAL**,
  aligned with the formal header; manifest/axiom-log counts follow
  CI confirmation.

## Supplied versus derived

Supplied: state prices (or span), shares, settled-receipts payoff
process, pool and priority order, dated inflow and filings. Derived:
obligation-to-claim conversion with total preserved, pricing and
covariance sign, default-freedom of the contingent form, span
residual with non-unique price, waterfall incidence, backlog
clearing, the four boundaries.

## Corrections and adaptations to the design

- Stage 1217 is imported. The composition theorem constructs the
  payoff from `ledgerReceipts` by state. Other results still take a
  supplied payoff process.
- `contingent_never_defaults` states default-freedom against
  `r.payoff` directly; the Stage 1197 criterion is applied at zero
  reserve (`fun _ => 0`) and the `+ 0` simplified away, rather than
  carrying a reserve leg the design does not ask for. The fixed-floor
  leg takes `0 ≤ F` explicitly, since `default_free_claims` requires
  it and no state need exist.
- The design's "1104 `waterfall_total`" is `DynamicSettlement`'s
  restatement of `FinancingClaims.waterfall_sum`; the source theorem
  is cited directly and the extra import dropped.
- `contingent_right_priced` adds the full-share owner-claim
  regression (`value_state_price` at share `1`) so the Stage 1126 /
  1210 join is a theorem, not prose; `claim_bears_demand` is not
  restated, since the demand-shortfall leg already sits inside
  `value_state_price`.

## Not claimed

Endogenous price formation for rights (Stage 1200/1216 territory),
that a market clears at the state-price value, uniqueness of state
prices outside the span, or any number about a real economy.
Recognition is not truth: a right on receipts from false recognised
jobs prices exactly like a right on real ones. Rule choice: priority
order, gate list: is Wave 9.

Manifest, lakefile and axiom-log entries follow CI confirmation.
