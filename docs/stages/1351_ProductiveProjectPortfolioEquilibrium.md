# Stage 1351: Productive project portfolio equilibrium

**Status: PARTIAL.** Milestone 7 (general productive economy).
Map row: partial — 1216 multi-project portfolio, 1207–1209
subscription/issue/funding clearing; gap is projects competing
for savings in the canonical economy. This stage formalises
projects competing for a supplied savings pool, with exhaustion,
crowding out, pro-rata and priority rationing, payoff bounds,
and the subscription, issue-proceeds and multi-project clearing
legs joined at the pool. The canonical-economy join remains
open: the pool is supplied, not derived from canonical saving,
goods and labour clearing, and the project set does not form
endogenously. Draft only, integrated in v2.32.

## Model

Projects `J`; project `j` seeks gross funds `sought j`, holds
retained cash `retained j`, and so seeks net funds
`sought j - retained j` from a common savings pool `savings`.
Gross return `returnRate j` less supplied risk premium
`riskPremium j` is the risk-adjusted return on funded capital
(allocation plus retained cash). A `PortfolioEquilibrium`
allocation is nonnegative, never exceeds net demand project by
project, and exhausts whichever binds first: the pool or
aggregate net demand. Shortfall is gross sought less funded
capital.

## Results

- `equilibrium_exhaustion`: aggregate net demand fitting the
  pool funds every project in full with zero shortfalls; a
  binding pool is exhausted exactly with total shortfall equal
  to excess net demand. Total shortfall is always the positive
  part of excess net demand; no shortfall is negative.
- `crowding_out`: at a fixed pool, one project's strictly
  larger allocation is paid for one-for-one by the others in
  aggregate, and some other project is strictly worse funded.
- `prorata_equilibrium`: pro-rata rationing always clears the
  pool, preserves relative net demands under oversubscription,
  and funds in full under undersubscription.
- `priority_equilibrium`: priority rationing to a class `A`
  clears the pool when priority demand covers it (Stage 1207
  `rationing_rule_incidence` cited); a positive-demand
  non-priority project gets nothing under priority and a
  positive amount under pro-rata, at the same pool total. The
  rule is supplied, the incidence derived.
- `payoff_bounds`: risk-adjusted returns in `[rmin, rmax]`
  bound payoff between those multiples of total funded
  capital: exhausted pool (or aggregate net demand) plus
  retained cash. Risk premia are supplied deductions, not
  covariance-derived; Stage 1216 covariance pricing is not
  merged into this leg.
- `issue_proceeds_compete`: subscriber cash identified with
  pool allocation, Stage 1208 `proceeds_le_cash` bounds
  proceeds by allocation project by project and aggregate
  proceeds by the exhausted pool; cash-limited at every
  project (Stage 1208 `cash_limited_discount`), proceeds equal
  allocation and aggregate proceeds exhaust the pool.
- `subscription_competition`: household allocation shares
  across projects summing to at most one bound aggregate
  subscribed funds by aggregate saving plus aggregate retained
  cash, however shares split; per project this is Stage 1207
  `subscriptions_cannot_exceed_saving`. Gross sought beyond
  saving plus retained leaves some subscription market
  uncleared. The aggregate bound is proved directly from share
  adding-up, because Stage 1207 states its bound for one
  project at a time.
- `multi_project_clearing_full_funding`: Stage 1216 clearing
  is the full-funding boundary — household allocations form an
  equilibrium allocation of aggregate saving against net
  sought, gross sought sums to saving plus retained, aggregate
  investment obeys Stage 1216 `aggregate_funding_identity`,
  secondary trades add nothing, no funded positive top-up.
  Rationing begins exactly where that clearing fails.
- `cited_base_legs`: Stage 1208 `issue_price_not_funding` and
  Stage 1209 `replacement_funded_at_clearing`, cited whole.

## NEGATIVE

- `individual_feasibility_not_joint_NEGATIVE`: every project
  individually fitting inside the pool does not imply joint
  fundability. With aggregate net demand above the pool, every
  pool-bounded allocation leaves some project strictly short,
  and every equilibrium has positive total shortfall equal to
  excess net demand. Project-by-project checking overstates
  what the pool can fund.
- `priority_starves_higher_return_NEGATIVE`: priority
  rationing is not return-maximising. Two projects each seeking
  the whole pool `S`, priority project with lower risk-adjusted
  return: funding either project in full is an equilibrium
  exhausting the pool, priority leaves the higher-return
  project with nothing against net demand `S`, and priority
  payoff `rk * S` is strictly below `rl * S`. Which project
  the pool funds is an institutional choice, not an equilibrium
  implication.

## Witness (two competing projects)

Pool `2`; gross sought `3, 2`; retained `1, 0`, so net sought
`2, 2` — each individually fits the pool, jointly they exceed
it; gross returns `2, 3` less risk premia `1, 1`, risk-adjusted
returns `1, 2`. Pro-rata allocates `1, 1`, total shortfall `2`,
payoff `4`. Priority to project 0 allocates `2, 0`, payoff
`3`, starving the higher-return project 1. Issue proceeds
against pro-rata cash fit inside the pool bound `2`. One
household with saving `2` splitting shares equally subscribes
`3` in total with retained cash, exactly aggregate saving plus
retained. `witness_two_projects` exhibits all of it, with all
headline hypotheses discharged at these numbers.

## Supplied vs derived

| Supplied | Derived |
|---|---|
| Savings pool; gross sought and retained cash per project | Exhaustion and exact total shortfall in both regimes |
| Gross returns and risk premia | Payoff bounds from funded capital |
| Rationing rule and priority class | Pro-rata/priority equilibrium existence and incidence |
| Issue terms; subscriber cash as allocation | Proceeds bounded by, and in cash-limited regime equal to, allocation |
| Household saving and allocation shares | Aggregate subscription bound; some market uncleared beyond it |
| Stage 1216 clearing economy (in that leg) | Full-funding boundary form; secondary trades add nothing |
| Priority order between two projects | Priority payoff strictly below higher-return funding (NEGATIVE) |

## Built on / gaps / not claimed

Built on Stage 1207 (`EndogenousComputeSubscriptions`:
`SubscriptionMarket`, `subscribed`, `Clears`,
`rationing_rule_incidence`,
`subscriptions_cannot_exceed_saving`), Stage 1208
(`ComputeEquityIssueClearing`: `EquityIssue`, `proceeds`,
`proceeds_le_cash`, `cash_limited_discount`,
`issue_price_not_funding`), Stage 1209
(`ComputeInvestmentFundingClearing`: `FundingClearing`,
`replacement_funded_at_clearing`), Stage 1216
(`MultiProjectComputePortfolioGE`: `MultiProjectGE`, `Clears`,
`aggregate_funding_identity`), cited as proved there with named
arguments where section-implicit parameters exist.

Gaps and open joins: the canonical-economy join (pool derived
from canonical saving with goods/labour clearing) remains open,
as the map states; no endogenous project entry, exit or
formation; no equilibrium price of pool funds — rationing
clears quantity at stated terms, as in Stage 1207; risk premia
supplied, Stage 1216 covariance pricing not merged; no
fairness floor for non-priority projects.

Not claimed: canonical join, derived pool, return-maximising or
welfare ranking of rationing rules, derived priority order,
amounts sought, retained cash or returns, empirical validity,
or any number about a real project portfolio.

CI risk: stage is integrated, integrated in v2.32; no local oleans,
so the integration build and axiom harvest are the first full
compiler check. Main risks are the cited-bundle restatement in
`cited_base_legs` matching its sources exactly, the
`Fin.forall_fin_two` / matrix-evaluation steps in the NEGATIVE
and witness, and sum-manipulation lemma names
(`Finset.sum_lt_sum`, `Finset.sum_le_sum_of_subset_of_nonneg`,
`div_le_iff₀`) at their Mathlib forms.

## Priority 1 and 3 audit

`witness_two_projects` already applies the pro rata, priority and exhaustion results at the two project portfolio. Both NEGATIVE results use the same portfolio model. No Lean change was needed.

## Backfill audit (2026-12-21)

Pair already present, so no Lean change in this round and no
`Witness1351` module exists or was added.
`witness_two_projects` applies `prorata_equilibrium`,
`equilibrium_exhaustion`, `priority_equilibrium`,
`issue_proceeds_compete` and `subscription_competition` by name
at `witnessPortfolio`; the same-model NEGATIVEs are
`individual_feasibility_not_joint_NEGATIVE` (individual fit
without joint fundability) and
`priority_starves_higher_return_NEGATIVE` (priority funding
without return maximality). Label checked: PARTIAL in both the
formal header and this note, retained and not upgraded.
Count by plain read: 24 declarations, each with a qualified
`#print axioms` line. Not compiled in this round; this audit is
a plain-read check only and the CI/lane verdict remains the
compiler verdict.
