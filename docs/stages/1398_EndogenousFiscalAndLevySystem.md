# Stage 1398: Endogenous fiscal and levy system

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 17
(1397–1401), Stage 1398: taxation, levies, transfers,
public budgets, fiscal governance. Landed base: flat levy
+ equal transfer keeps total income, shrinks gaps, keeps
order below unit rate, levy share funds infrastructure
exactly (`TaxRedistribution.post_total`, `post_gap`,
`post_rank`, `infrastructure_budget`, Stage 1087); estate
levy moves shares toward equal share at exact geometric
rate, total one, zero levy persists (`Inheritance`, 1086);
mixed pro-rata/equal payout pays total with floor
(`GovernanceComparison.mix_total`, `mix_floor`, 1088) —
grep-verified in `formal/`. stage integrated in v2.32 only; not
integrated. Neighbours 1397,
1399–1401 prose-cited only, not imported.

## Model

One levy base, one public budget, two incomes. Gross
revenue = rate · base; collected = compliance · gross;
net = (1 − collection-cost rate) · collected. Spending =
transfers + infrastructure + upkeep; balance = net −
spending; next reserve = reserve + balance, no interest
term. Levy due = rate · max (income − exemption) 0.
Surcharge on second base, spending cap share of output,
shock, base-erosion rate, reserve target/minimum,
transfer commitment.

## Results

- `levy_revenue_threshold`: revenue covers need iff rate
  ≥ spending/base at positive base; required rate raises
  exactly the need; monotone in rate and base.
- `budget_balance_identity`: balance = net − transfers −
  infrastructure − upkeep; balanced/surplus/deficit iff
  the three net-vs-spending comparisons.
- `endogenous_rate_adjustment`: rate + deficit/base raises
  revenue by exactly deficit; adjusted rate funds spending
  exactly; adjustment zero iff already balanced.
- `reserve_dynamics`: next reserve ≥ 0 iff deficit within
  reserve; target reached iff balance covers target gap;
  shock within reserve + balance absorbed.
- `progressive_levy_incidence`: at/below exemption pays
  0; above pays rate · excess; monotone in income;
  post-levy gap = (1 − rate) · pre-levy gap above
  exemption.
- `transfers_and_redistribution`: net positions sum to
  transfers − levy due; net recipient/contributor signs;
  transfers within net revenue leave exact remainder.
- `compliance_and_collection`: net = (1 − cost rate) ·
  compliance · rate · base; positive at positive factors;
  compliance raises, collection cost lowers net revenue.
- `fiscal_stabilisation`: spending increase lowers balance
  by exactly that amount; rate increase at full compliance
  raises net by increase · base; shock absorption.
- `levy_base_erosion`: eroded revenue short by exactly
  rate · erosion · base; required rate on eroded base;
  full erosion raises nothing at any rate.
- `intertemporal_budget`: reserve after two periods =
  reserve + both balances, no interest; solvency iff
  cumulative balance ≥ −reserve.
- `fiscal_governance_cap`: spending within cap share of
  output iff stated bound; rate within maximum raises at
  most maximum · base; cap funding bound.
- `endogenous_fiscal_and_levy_system` (headline):
  required rate, non-negative balance, deficit adjustment,
  reserve solvency, exemption, cap, shock absorption,
  balance identity in one statement.

## NEGATIVE

- `deficit_beyond_reserve_NEGATIVE`: net 120 vs spending
  180, deficit 60; reserve 40 falls to −20.
- `base_erosion_NEGATIVE`: rate 1/10 on base 2000 raises
  200; rate 3/20 on eroded base 1000 raises 150. Higher
  rate, less revenue — arithmetic, no behavioural claim.
- `unfunded_transfer_NEGATIVE`: commitment 260 vs net 162
  + reserve 90 = 252, exceeds by 8; paying it drives
  reserve to −8.
- `zero_base_NEGATIVE`: base 0 ⇒ every rate raises 0;
  positive spending unfunded at every rate, no required
  rate exists.

## Witness (concrete)

Base 2000, rate 1/10, gross 200. Compliance 9/10,
collected 180; collection cost 1/10, net 162. Transfers
80, infrastructure 50, upkeep 20, spending 150, balance
12. Reserve 100, next 112, target 160, gap 60. Incomes
500/200, exemption 100, levies 40/10, post-levy 460/190,
gap 270. Surcharge base 400, rate 1/20, revenue 20, total
gross 220. Output 5000, cap rate 1/20, cap 250. Shock 80.
Erosion 1/4, eroded base 1500, revenue 150. Minimum
reserve 50. Transfer commitment 80. 20 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Base, rate, compliance, collection cost | Gross/collected/net revenue, required rate |
| Transfers, infrastructure, upkeep | Spending, balance, adjustment |
| Reserve, target, shock | Next reserve, target gap, absorption |
| Incomes, exemption | Levy due, post-levy incomes, net positions |
| Surcharge, output, cap, erosion | Total gross, cap bound, eroded revenue |

## Built on / not claimed / honest gaps

Built on `TaxRedistribution` (1087), `Inheritance`
(1086), `GovernanceComparison` (1088), cited as proved
there. Not claimed / gaps: erosion NEGATIVE is supplied-
number arithmetic, not a behavioural revenue curve;
compliance/collection supplied, not measured; balanced
budget is accounting, not welfare/legitimacy; endogenous
base response beyond supplied erosion; optimal levy and
deadweight loss; many households, GE incidence; fiscal
voting/constitutional rules; debt dynamics; externalities
(1399), ecological stocks (1400), intergenerational
incidence (1401), collective investment funded (1397);
join to landed GE; no real numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain on this host, so no compile claim — first full
check is integration build + axiom harvest. Main risks:
`norm_num` unfolding witness projections and max in levy
due; `div_le_iff₀`/`div_mul_cancel₀`/`div_eq_zero_iff`
forms; tuple indices in headline; named-argument citations
(`TaxRedistribution.post_rank` implicit τ/y/i/j,
`Inheritance.levy_total` implicit ι/x,
`GovernanceComparison.mix_floor` implicit μ/T/x); import
weight of `Inheritance`/`GovernanceComparison`;
`noncomputable section` placement.
Audit: 951 lines, 36 declarations, 36 qualified
`#print axioms`, fields one per line, clean token audit
(no sorry/admit, no lambda, no tool mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
Composition OPEN: `cited_fiscal_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill check (2026-12-21): witness/NEGATIVE pair already present
in formal — `headline_witness` applies the headline theorem by
name at `witnessSystem`, with `deficit_beyond_reserve_NEGATIVE`, `base_erosion_NEGATIVE`, `unfunded_transfer_NEGATIVE`, `zero_base_NEGATIVE` (4 NEGATIVEs).
No formal edit made in this round. Label PARTIAL aligns formal
and note; not upgraded. Not compiled locally in this round;
no compile claim — CI/lane verdict remains the check.
