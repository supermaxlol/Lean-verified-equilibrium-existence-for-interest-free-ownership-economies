# Stage 1208: Compute equity issue clearing

Module: `formal/ComputeEquityIssueClearing.lean`
Namespace: `ComputeEquityIssueClearing`
Status: **PARTIAL**

Stage 1207 cleared the subscription quantity: cash subscribed out of
derived saving plus the firm's retained leg. This stage prices the new
issue that cash buys. A compute firm worth `V0` before the issue (one
unit outstanding, Stage 887 normalisation) issues `gi` new units
relative to the existing unit, sells the fraction `lam` to subscribers
and grants the rest. The clearing price is Stage 894's cash-limited
price, `min (pstar, cash / (lam * gi))`.

This is the primary channel only: subscription cash reaches the firm as
proceeds. Retained cash never leaves it (Stage 1212), secondary trades
move cash between households and fund nothing at the firm (Stage 1213),
capital calls reach the firm under a prior commitment (Stage 1211). A
clearing price is not funding and funding is not real resources: the
price does not create saving (Stage 1173 `no_external_funds`, Stage 1207
`subscriptions_cannot_exceed_saving`) and does not create capacity
(Stage 1174). Dilution off the no-arbitrage price is a signed transfer
between existing owners and subscribers; a discount is partly a grant,
stated in money, never netted away.

**Supplied:** pre-issue value `V0` (supplied in Stage 1210, with instantiation OPEN,
which builds on this price leg, so `V0` is a parameter here), issue size
`gi`, sold fraction `lam`, subscriber cash and demand form, parameters.
Renames: issuance `γ` is `gi` here (not the Stage 1167 compute
exponent), sold fraction is `lam`, `CRRAMultiIssue` curvature is `σ`
(Stage 1178's curvature). **Derived:** clearing price, transfer signs
and magnitudes, cash-limited discount, demand-side and bid-aggregated
clearing, proceeds and their entry into the Stage 1149 budget and Stage
1173 funding identity.

## Results

- `EquityIssue`, `issuePrice`, `proceeds`: value, issue size, sold
  fraction, subscriber cash; clearing price is the cash-limited price;
  proceeds are price times units sold.
- `issue_clears_at_pstar`: sufficient subscriber cash clears at
  `pstar`, unit value preserved (`unitValue_pstar`), subscriber gain
  zero (`transfer_free_iff`), full-sale case recovers Stage 1144
  `fair_issue` at price `V0`.
- `off_price_transfer_signed`: below `pstar` subscribers gain
  (`below_profitable`), above it they lose and holders plus grantees
  gain exactly that amount (`above_transfers`); gains sum to zero at
  every price (`gains_sum_zero`); at `pstar` holders' loss equals the
  grant's value (`dilution_equals_grant`).
- `cash_limited_discount`: binding cash clears at `cash / (lam * gi) <
  pstar` (`cash_short_price`), subscribers gain strictly, existing
  units lose against `pstar`, proceeds equal the cash available. The
  Stage 1207 saving constraint appears as a price discount, not a
  quantity failure, when issue size is flexible.
- `demand_side_clearing`: log-demand subscribers clear at positive
  prices, demand equal to supply issue by issue (`log_exists`,
  `MultiJoint`); CRRA subscribers with curvature `σ` clear uniquely
  (`crra_exists_unique`). Correction to design: these demand modules
  clear against their supply schedule, not the Stage 887 unit model, so
  no literal one-project recovery of `issue_clears_at_pstar` is claimed
  from them.
- `voted_price_regression`: bid-aggregated `clearPrice` clears and is
  unique (`price_clears`, `price_unique`); fair bids totalling
  `lam * gi * pstar` recover `pstar` with zero subscriber gain;
  full-sale household transfers are all zero exactly at `p = V0`
  (`fair_unique_one`). Bidding-rule governance is Wave 9.
- `proceeds_le_cash`, `proceeds_identity`: proceeds never exceed
  subscriber cash; sold plus granted units exhaust the issue; proceeds
  enter Stage 1149's budget as finance-in (`budget_identity`) and Stage
  1173's identity as the subscribed leg (`Funding`); with subscriber
  cash identified as Stage 1207 allocated saving, proceeds plus
  retained cash fit inside subscribed funds, which fit inside saving
  plus retained (`subscriptions_cannot_exceed_saving`). The granted
  fraction raises no cash.
- `monopoly_issuer_bounded` (NEGATIVE): no best price against captive
  subscribers (`no_monopoly_optimum`); against budgets the
  budget-exhausting price raises exactly total bids in proceeds
  (`budget_monopoly`), value extraction positive exactly when budgets
  exceed `lam * gi * pstar` (`budget_extraction`). Pricing power over
  new equity is bounded by the saving that must pay for it.
- `issue_price_not_funding` (NEGATIVE): at fixed cash in the cash-short
  regime, a higher value mark leaves proceeds unchanged at exactly the
  cash available. Valuation marks do not fund capex.

## Built on

Stage 887 (`unitValue`, `pstar`, `below_profitable`, `unitValue_pstar`,
`dilution_equals_grant`), Stage 894 (`cashPrice`, `cash_enough`,
`cash_short_price`, `cash_short_buyers_gain`,
`cash_short_holders_lose`), Stage 1031 (`gains_sum_zero`,
`transfer_free_iff`, `above_transfers`, `no_monopoly_optimum`,
`budget_monopoly`, `budget_extraction`, `fair_unique_one`), Stage 884
(`PricedVote.clearPrice`, `price_clears`, `price_unique`: namespace is
`PricedVote`, not the module name), `MultiIssueEquilibrium`
(`logDemand`, `log_exists`, `MultiJoint`; supply schedule is
`JointProduction.supplyAt`), `CRRAMultiIssue` (`crra_exists_unique`;
demand/save forms are `BeyondLogUniqueness.sepDemand`/`crraSave`),
Stage 1207 (`SubscriptionMarket`, `subscribed`,
`subscriptions_cannot_exceed_saving`), Stage 1144 (`fair_issue`),
Stage 1149 (`Budget`, `budget_identity`), Stage 1173 (`Funding`).
Stages 1204–1206 are not cited. Note `buyerGain` exists in both Stage
894 and Stage 1031 with the same formula; each theorem here uses the
one its citation produces, named in full.

## Limits

PARTIAL: one issue, one date. `V0` supplied here, derived in Stage
1210; joint funding clearing against investment demand is Stage 1209;
repeated-issue price path (`PricedIssuance`, `NavPricedIssuance`) not
re-derived; recognition quality behind subscriber cash supplied
(Wave 8); bidding-rule governance Wave 9. No number about a real
economy. Manifest, lakefile and axiom log entries are integrated.

## Backfill audit

14 declarations (1 structure, 2 definitions, 11 theorems), each with
`#print axioms`. Witness: `issue_clears_at_pstar_witness` applies
`issue_clears_at_pstar` by name at value `3`, issue size `1`, sold
fraction `1 / 2`, subscriber cash `2`: the issue clears at the
no-arbitrage price `2` and proceeds are `1`. NEGATIVE:
`issue_clears_at_pstar_NEGATIVE` drops the single named hypothesis
`hcash` (cash covers the sold fraction at `pstar`) in the same model
with cash `1 / 2`; the clearing price is the cash-limited `1`, not
`2`. Both carry qualified `#print axioms`. Label: PARTIAL, retained,
not upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
