# Stage 1209 — Compute investment funding clearing

Module: `formal/ComputeInvestmentFundingClearing.lean`
Namespace: `ComputeInvestmentFundingClearing`
Status: **PARTIAL**

Stage 1207 cleared the subscription quantity and Stage 1208 priced the
new issue. This stage joins those legs to investment demand: investment
actually undertaken is a split of saving plus retained cash satisfying
the Stage 1173 funding identity, at Stage 1182 return equalisation,
with subscription quantity clearing and issue proceeds bounded by
subscriber cash. Replacement is funded at clearing exactly when its
bill fits the funds left after goods investment; otherwise the capacity
shortfall is priced in money (Stage 1150).

The channels stay separate: new subscriptions are primary cash reaching
the firm (Stages 1207/1208), retained cash never leaves it (Stage
1212), secondary trades move cash between households and fund nothing
at the firm (Stage 1213), capital calls reach the firm under a prior
commitment (Stage 1211). Retention and subscription are perfect
substitutes inside the funding identity and imperfect substitutes in
incidence. A clearing price is not funding and funding is not real
resources: funding clearing creates neither saving (Stage 1173) nor
capacity (Stage 1174).

**Supplied:** priority between goods and compute investment (both
residual-claimant forms stated), desired investment levels, Stage
1207/1208 market and issue terms, return equalisation at the Stage
1182 margin, parameters, demand forms behind the multi-issue template.
Renames: issuance issue-size `γ` is `gi` and sold fraction is `lam`
inside Stage 1208's `EquityIssue`; `γ` here is the Stage 1167 compute
exponent inside Stage 1177's `grossReturn`; Stage 1147's investment
share is `lam` at its citation. **Derived:** joint clearing split under
either priority, replacement funding status and priced shortfall,
frontier location, distribution margin and channel incidence,
stationary regression, maximal solvent investment.

## Results

- `FundingClearing`: goods investment, compute investment in money
  terms, saving, retained cash, and the Stage 1173 `Funding` identity
  joining them. No external-funds term.
- `funding_split_of_supplied_funds`: under either supplied priority a clearing
  split exists — priority leg at its desired level, other leg residual
  claimant on saving plus retained cash — with the Stage 1207 market
  clearing (`subscribed = sought`), Stage 1208 proceeds inside
  subscriber cash (`proceeds_le_cash`), and an interior portfolio
  optimum at return equalisation (Stage 1182 `portfolio_optimal`).
- `multi_issue_template`: joint clearing prices for several issues
  exist under the stated continuity, budget and boundary conditions
  (`MultiIssueEquilibrium.multi_issue_exists`), the fixed-point
  template for the Stage 1216 multi-project assembly.
- `replacement_funded_at_clearing`: capacity-preserving investment is
  fundable exactly when its bill fits funds left after goods investment
  (Stage 1173 `replacement_funded_iff`); the funds gap equals
  `q * shortfall` (Stage 1150); the stock is preserved exactly at
  required investment and declines exactly when the shortfall is
  positive (`trichotomy`). Underfunding shows up as declining compute
  capital, priced.
- `frontier_form`: a plan forms exactly when its cost fits price times
  supply (`FinanceabilityFrontier.exact_frontier`); at clearing funds
  the criterion is saving plus retained cash against the same bound;
  above the frontier no formation occurs however priced
  (`above_frontier_no_formation`). The frontier is a saving constraint,
  not a price.
- `distribution_margin`: raising distributions by `Δ` lowers retained
  cash and funded compute investment by exactly `Δ` (Stage 1173
  `distribution_crowds_out`); retention and subscription substitute
  exactly inside the funding identity; raising the retained leg raises
  subscribed funds by the same amount while creating no ownership
  share, whereas subscribed household cash creates a positive
  post-subscription share (Stage 1207 `post_subscription_shares`).
  Both halves of the substitution claim proved.
- `stationary_funding_regression`: exact replacement of both stocks
  funded from saving plus retained cash with explicit shares, dated
  replacement criterion and full-cost price criterion (Stage 1182
  `stationary_portfolio`), and the Stage 1186 aggregate funding
  identity at stationary values (`acceptance_tests`).
- `insolvency_boundary`: investment above clearing funds satisfies no
  funding identity, and capex above opening cash plus inflows makes
  the Stage 1149 budget insolvent at the next date (Stage 1173
  `unfunded_capex_insolvent`). Clearing is maximal solvent investment,
  not merely an equilibrium selection.
- `clearing_not_capacity` (NEGATIVE): with funding clearing in hand,
  demand above operator capacity allows no feasible dispatch at any
  price (Stage 1174 `price_cannot_clear_physical_shortage`), and joint
  goods-market clearing at zero saving funds nothing
  (`clearing_without_funding`). Finance clearing and physical clearing
  are separate constraints.
- `cheap_equity_not_cheap_capacity` (NEGATIVE): issuing below the
  no-arbitrage price transfers value to subscribers (Stage 1208
  `off_price_transfer_signed`) with proceeds bounded by subscriber
  cash, while the Stage 1147 split `q * inv + resourceCost = M` holds
  unchanged. The discount is a transfer between households; the real
  resource cost of capacity does not fall.

## Built on

Stage 1173 (`Funding`, `Fundable`, `replacement_funded_iff`,
`distribution_crowds_out`, `unfunded_capex_insolvent`), Stage 1207
(`SubscriptionMarket`, `subscribed`, `Clears`,
`post_subscription_shares`), Stage 1208 (`EquityIssue`, `proceeds`,
`proceeds_le_cash`, `off_price_transfer_signed`), Stage 1182
(`portfolio_optimal`, `stationary_portfolio`), Stage 1150 (`required`,
`shortfall`, `trichotomy`), Stage 1174 (`JointClearing`,
`clearing_without_funding`, `price_cannot_clear_physical_shortage`),
Stage 1147 (`inv`, `resourceCost`, `spending_split`), Stage 1186
(`ReproducingEconomy`, `acceptance_tests`), `MultiIssueEquilibrium`
(`MultiJoint`, `multi_issue_exists`), `FinanceabilityFrontier`
(`cost`, `Formed`, `exact_frontier`, `above_frontier_no_formation`).
Stages 1204–1206 are not cited.

## Limits

PARTIAL: one project at one date. Multi-project clearing is Stage 1216
in restricted form, Wave 10 in general. Return equalisation and the
Stage 1207/1208 legs are hypotheses at their stated margins, joined
here, not re-derived; the multi-issue existence result is cited as a
template, not specialised to compute demand; recognition quality
behind subscribed cash is supplied (Wave 8). No number about a real
economy.

## Batch F hollow audit

PARTIAL funding split. Saving, retained cash, subscription quantity and issue terms are supplied inputs to the split. Funding does not create saving or capacity. Endogenous fund supply is OPEN. Exact construction: residual investment leg is defined as savings plus retained minus the priority leg. Market clearing, proceeds and return legs are supplied on disconnected objects. Identification with subscribed funds and operator retained cash is OPEN.

## Backfill audit

12 declarations (1 structure, 11 theorems), each with
`#print axioms`. Witness: `funding_split_of_supplied_funds_witness`
applies `funding_split_of_supplied_funds` by name at `ι = Unit`,
saving `10` at allocation rate `1 / 2` plus retained `2` clearing
the amount sought `7`, issue value `3`, size `1`, sold fraction
`1 / 2`, cash `2`, savings `10` plus retained `2`: goods `5` with
compute residual `7`, or compute `4` with goods residual `8`, each
totalling `12`, at return equalisation with both returns `1`.
NEGATIVE: `funding_split_of_supplied_funds_NEGATIVE` drops the
single named hypothesis `hg0le` (desired goods investment fits
inside savings plus retained cash) in the same funds model at
desired goods investment `20` against total `12`; no funding
clearing then has nonnegative compute investment. Both carry
qualified `#print axioms`. Label: PARTIAL, retained, not upgraded.
Not compiled in this backfill round; no CI verdict in evidence.
