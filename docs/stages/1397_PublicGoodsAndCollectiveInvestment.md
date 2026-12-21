# Stage 1397: Public goods and collective investment

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 17
(1397–1401), Stage 1397, milestone opener: public
infrastructure, shared productive assets, collective
investment decisions. Landed base: levy-funded transfers
keep total income and shrink gaps, levy share funds common
infrastructure exactly (`TaxRedistribution.post_total`,
`post_gap`, `infrastructure_budget`, Stage 1087); pro-rata
and equal payouts each pay the total, pro-rata rewards
stake, equal split does not (`GovernanceWelfare`, 432);
productive technology serves non-negative demand, one-good
steady stock (`SelfReproduction`, 872–877) — grep-verified
in `formal/`. stage integrated in v2.32 only; integrated in v2.32, no repo
edits or commits. Neighbours 1396, 1398–1401 prose-cited
only, not imported.

## Model

One shared project, two contributors, one public stock.
Total contribution/benefit sum the two; funding gap =
max (cost − total) 0; social surplus = total benefit −
cost; net benefit = benefit − contribution. Next public
stock = (1 − depreciation) · stock + collective
investment; replacement need = depreciation · stock.
Gross service = coefficient · stock; net service = gross
− congestion rate · users. Matched funds = (1 + matching
rate) · contributions. Collective funds = contributions +
external grant; residual after investment and upkeep.
Provision threshold, maintenance reserve, capacity,
minimum service, population for per-capita amounts.

## Results

- `provision_threshold`: gap zero iff contributions cover
  cost, positive iff not; short ⇒ contributions + gap =
  cost; extra contribution cuts gap by at most extra.
- `samuelson_condition`: total benefit ≥ cost iff surplus
  ≥ 0, strict version; each benefit < cost with sum >
  cost ⇒ worthwhile, neither gains funding alone.
- `free_rider_and_pivotality`: pivotal iff other alone
  short and total covers; non-contributor gains when other
  funds it; extra contribution moves total/net benefit by
  exactly that amount.
- `public_capital_reproduction`: next − stock =
  investment − need; non-declining iff investment ≥ need,
  equal iff equality, below by exact shortfall.
- `service_and_congestion`: gross monotone in stock; net
  positive / meets minimum iff stated bounds; extra user
  lowers net by exactly congestion rate.
- `collective_budget`: funds = contributions + grant;
  cover investment + upkeep iff residual ≥ 0; allocation
  identity; funded reproduction needs no inflow beyond
  grant exactly there.
- `matching_grant`: matched funds cover cost iff
  contributions ≥ cost/(1 + rate); positive rate strictly
  lowers needed contribution; matching never reduces funds.
- `threshold_provision`: provision iff contributions reach
  threshold; below, exact shortfall; threshold ≥ cost ⇒
  threshold provision implies full funding, gap zero.
- `benefit_incidence`: net benefits sum to total benefit
  − total contribution; equal contributions leave gap =
  benefit gap; benefit-proportional shares leave common
  fraction of benefit.
- `maintenance_reserve`: reserve after shock ≥ 0 iff
  shock ≤ reserve; one replenishment restores iff shock
  ≤ flow; shock within reserve and residual absorbed by
  either.
- `nonrivalry_and_scale`: same flow to each user, twice
  jointly at unchanged stock; per-capita cost falls with
  population; per-capita stock × population = stock;
  headroom ≥ 0 iff within capacity.
- `public_goods_and_collective_investment` (headline):
  funding, surplus, reproduction, matching threshold,
  threshold provision, reserve, minimum service, budget
  residual in one statement.

## NEGATIVE

- `free_rider_NEGATIVE`: benefits 70+70 > cost 100,
  surplus 40, yet contributions 30+30 leave gap 40;
  neither benefit alone covers cost. Worthwhile provision
  fails voluntarily.
- `congestion_NEGATIVE`: stock 400, coefficient 1/2,
  gross 200; congestion 1/4, users 80 ⇒ net 180, users
  900 ⇒ net −25. Non-rival becomes rival.
- `unfunded_maintenance_NEGATIVE`: stock 400, need 40,
  investment 25 ⇒ next 385, short exactly 15. Building
  is not maintaining.
- `nonpivotal_contribution_NEGATIVE`: other contribution
  120 > cost 100; own 10 leaves gap zero either way, net
  benefit falls by exactly 10.

## Witness (concrete)

Population 100. Contributions 60/50, total 110, cost 100,
gap 0. Benefits 80/70, total 150, surplus 50, net
benefits 20 each. Stock 400, depreciation 1/10, need 40,
investment 50, next 410. Upkeep 30, grant 20, funds 130,
residual 50. Coefficient 1/2, gross 200, congestion 1/4,
users 80, net 180 ≥ minimum 150. Matching 1/4, matched
275/2. Threshold 100. Reserve 90, shock 50, after 40.
Capacity 500, headroom 100. Per-capita cost 1, stock 4.
20 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Contributions, benefits, cost | Totals, gap, surplus, net benefits, pivotality |
| Stock, depreciation, investment, upkeep | Next stock, need, residual |
| Coefficient, congestion, users | Gross/net service, minimum bound |
| Matching rate, threshold, grant | Matched funds, lowered threshold, funds |
| Reserve, shock, capacity, population | Reserve after, headroom, per-capita amounts |

## Built on / not claimed / honest gaps

Built on `TaxRedistribution` (1087), `GovernanceWelfare`
(432), `SelfReproduction` (872–877), cited as proved
there. Not claimed / gaps: benefits/contributions are
supplied, not measured valuations or predicted behaviour;
Samuelson test is two-beneficiary accounting, not an
optimality theorem; matching/thresholds are funding
arithmetic, not elicitation evidence; many heterogeneous
contributors and their game; endogenous valuation;
optimal provision/Lindahl pricing; voting/constitutional
choice; congestion as function of stock; externalities
(1399), ecological stocks (1400), intergenerational
incidence (1401), funding fiscal system (1398); join to
landed GE; no real numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain on this host, so no compile claim — first full
check is integration build + axiom harvest. Main risks:
`norm_num` unfolding witness projections and max in
funding gap; `div_lt_div_iff₀`/`div_le_iff₀` forms;
tuple indices in headline; named-argument citations
(`TaxRedistribution.post_total` implicit ι,
`GovernanceWelfare.pro_rata_incentive` implicit T/x/x'/i,
`SelfReproduction.leontief_solution` implicit A/c);
import weight of `GovernanceWelfare` (pulls
`CycleGovernance`); `noncomputable section` placement.
Audit: 1029 lines, 38 declarations, 38 qualified
`#print axioms`, fields one per line, clean token audit
(no sorry/admit, no lambda, no tool mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
Composition OPEN: `cited_collective_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill check (2026-12-21): witness/NEGATIVE pair already present
in formal — `headline_witness` applies the headline theorem by
name at `witnessSystem`, with `free_rider_NEGATIVE`, `congestion_NEGATIVE`, `unfunded_maintenance_NEGATIVE`, `nonpivotal_contribution_NEGATIVE` (4 NEGATIVEs).
No formal edit made in this round. Label PARTIAL aligns formal
and note; not upgraded. Not compiled locally in this round;
no compile claim — CI/lane verdict remains the check.
