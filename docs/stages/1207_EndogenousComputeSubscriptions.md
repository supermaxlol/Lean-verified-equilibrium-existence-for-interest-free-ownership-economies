# Stage 1207: Endogenous compute subscriptions

Module: `formal/EndogenousComputeSubscriptions.lean`
Namespace: `EndogenousComputeSubscriptions`
Status: **PARTIAL**

Stage 1173 defined subscriptions as an identity: allocated household
saving plus retained reserve: and deferred the market. This stage
closes that deferral for one project at one date: households subscribe
out of saving whose expenditure leg is derived in Stage 1178 and whose
allocation to compute claims is derived in Stage 1182 at equalised
returns (corners characterised when one return dominates), the firm's
retained reserve is the firm-side leg, and the subscription market
clears when subscribed funds equal the issue size sought.

This is the primary channel only: new subscription cash reaches the
firm. Retained cash never leaves it (Stage 1212), secondary trades move
cash between households and fund nothing at the firm (Stage 1213), and
capital calls reach the firm under a prior commitment (Stage 1211).
Clearing here is quantity clearing at stated terms; the issue price is
Stage 1208, and neither clearing quantity nor clearing price creates
saving or capacity.

**Supplied:** issue size sought, rationing rule under oversubscription,
unit size (fractional or whole), prices behind the Stage 1182 returns,
parameters. `γ` is the Stage 1167 compute exponent inside Stage 1177's
`grossReturn`; `σ` is Stage 1178's CRRA curvature. **Derived:**
subscribed quantity, clearing terms and uniqueness, post-subscription
shares and entry into ownership, the financeability equivalence with
signed gap, rationing incidence, the access boundary.

## Results

- `SubscriptionMarket`, `subscribed`, `Clears`: saving, allocation
  shares, retained reserve, amount sought; subscribed funds are
  allocated saving plus retained reserve; clearing is equality with
  the amount sought.
- `subscriptions_endogenous`: subscribed funds are Stage 1173's derived
  `S` and solvency is exactly construction, outside option and buffer
  fitting inside them (`subscriptions_defined_from_supplied_parts`). An interior funded
  split forces return equalisation, exhausts saving plus retained with
  shares summing to one (Stage 1182 `allocation_derived`), and admits
  an interior optimum (`portfolio_optimal`); a strictly dominating
  compute return gives the zero-goods corner
  (`corner_characterisation`). Stage 1178 regression: CRRA demand
  exhausts the budget at the derived share (`crra_demand`), recovering
  share `θ` at `σ = 1` (`log_recovers`).
- `subscription_clearing_exists`: a common allocation rate in `[0, 1]`
  clears exactly when the amount sought lies between retained cash and
  retained cash plus aggregate saving; the clearing rate is unique at
  positive aggregate saving. Abstract saving-share regression:
  `HeterogeneousIssuance.clearing_exists`/`clearing_unique`, clearing
  issue `b * D / (1 - b)` at aggregate rate `b < 1` against existing
  value `D`.
- `post_subscription_shares`: post shares are the
  `HeterogeneousIssuance.post` simplex (`post_sum`); share times
  aggregate household subscriptions returns each household's subscribed
  amount; positive post share exactly when the subscription is
  positive: entry into ownership through subscription, quantified
  (compare Stage A2 `no_wage_only_type`).
- `financeable_iff_subscribed`: financeable (Stage 1140
  `financeable_iff`) exactly when subscribed funds cover construction,
  outside option and buffer; signed gap decomposed into gap against
  the amount sought plus undersubscription; clearing form against the
  amount sought; Stage B2 `financeable_from_activity` recognised-
  receipts form at the same subscribed total.
- `rationing_rule_incidence`: pro-rata and priority-to-existing-owners
  both allocate exactly the household cap in total, but a subscribing
  non-owner gets a positive pro-rata allocation and zero under
  priority, so post shares differ at equal total subscribed. Pro-rata
  preserves relative shares among subscribers. Rule supplied,
  incidence derived.
- `fractional_access_leg`: fractional units let every positive saving
  subscribe positively, spending exactly its saving
  (`fractional_access`); a whole-unit minimum above saving excludes
  the household (`whole_unit_excludes`) unless pooled, pooled shares
  summing to one (`pooled_access`).
- `subscriptions_cannot_exceed_saving` (NEGATIVE): subscribed funds
  never exceed aggregate saving plus retained cash at allocation
  shares at most one; no terms clear an issue above that bound;
  funded investment obeys the same bound (Stage 1173
  `no_external_funds`, `unfunded_investment_impossible`). Pledges
  without saving fund nothing.
- `supplied_S_overstates` (NEGATIVE): a supplied `S` covering the
  financeability requirement while subscribed funds fall short makes
  the project financeable at `S` and not at subscribed funds;
  overstatement at least the signed shortfall; at clearing the amount
  sought itself is below the requirement.

## Built on

Stage 1173 (`Funding`, `subscriptions_defined_from_supplied_parts`, `no_external_funds`,
`unfunded_investment_impossible`), Stage 1182 (`allocation_derived`,
`portfolio_optimal`, `corner_characterisation`), Stage 1178
(`crra_demand`, `log_recovers`), Stage 1140 (`financeable_iff`),
Stage B2 (`financeable_from_activity`), `HeterogeneousIssuance`
(`clearing_exists`, `clearing_unique`, `post`, `post_sum`),
`AccessFinance` (`fractional_access`, `whole_unit_excludes`,
`pooled_access`). Stages 1204–1206 are not cited; nothing here depends
on system viability, recovery, or the resilience frontier.

## Limits

PARTIAL: one project, one date. Issue price is Stage 1208, joint
funding clearing Stage 1209, multi-project subscription competition
Stage 1216, repeated subscription rounds named open. Allocation
optimality is a hypothesis at the Stage 1182 margin, not re-derived;
recognition quality behind the B2 leg is supplied (Wave 8). No
equilibrium beyond the stated clearing is claimed, and no number about
a real economy.

## Backfill audit

13 declarations (1 structure, 2 definitions, 10 theorems), each with
`#print axioms`. Witness: `subscription_clearing_exists_witness`
applies `subscription_clearing_exists` by name at `ι = Unit`,
saving `10`, retained cash `2`, amount sought `7`: a common
allocation rate in `[0, 1]` clears the issue. NEGATIVE:
`subscription_clearing_exists_NEGATIVE` drops the single named
hypothesis `hagg` (positive aggregate saving) in the same model with
saving `0`; subscribed funds stay at the retained `2`, so no rate in
`[0, 1]` clears `7`. Both carry qualified `#print axioms`. Label:
PARTIAL, retained, not upgraded. Not compiled in this backfill
round; no CI verdict in evidence.
