# Stage 1399: Externalities and common resources

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 17
(1397–1401), Stage 1399: pollution, congestion,
common-property resources, externality internalisation.
Landed base: flat levy + equal transfer keeps total income,
shrinks gaps, levy share funds infrastructure exactly
(`TaxRedistribution.post_total`, `post_gap`,
`infrastructure_budget`, Stage 1087); pro-rata/equal payout
each pay total, pro-rata rewards larger stake
(`GovernanceWelfare.proRata_sum`, `equalRule_sum`,
`pro_rata_incentive`, 432); bottleneck quantity ≤ each
input, more of non-binding input leaves it unchanged
(`EnergyAllocation.q_le`, `more_energy_useless`, 815) —
grep-verified in `formal/`. stage integrated in v2.32 only; not
integrated. Neighbours 1397,
1398, 1400, 1401 prose-cited only, not imported.

## Model

Two emitters, one common stock, one congestible facility.
Damage = damage/unit · emissions; net emissions = gross −
abatement; levy due = levy rate · net emissions. Next stock
= stock + sustainable yield − total harvest, no interest
term. Congestion excess = max (users − capacity) 0; cost =
cost/user · excess. Quota split by supplied share;
restoration + monitoring are claims on levy revenue; fine =
fine rate · violation vs supplied gain.

## Results

- `externality_damage_accounting`: total damage splits
  exactly between emitters; monotone in emissions at
  non-negative rate; positive at positive rate/emissions.
- `abatement_and_net_emissions`: net = gross − abatement
  in total; full abatement ⇒ zero net; extra abatement
  lowers net by exactly extra; cost = cost/unit · total.
- `pigouvian_internalisation`: levy rate = damage/unit ⇒
  levy = net damage exactly; below, shortfall = rate gap ·
  net emissions; zero rate collects 0.
- `common_stock_dynamics`: next ≥ 0 iff harvest ≤ stock +
  yield; next = stock iff harvest = yield; net change exact.
- `sustainable_harvest_threshold`: stock non-falling iff
  harvest ≤ yield; rising iff harvest < yield; split-yield
  harvesters keep total within yield.
- `congestion_cost`: users ≤ capacity ⇒ excess/cost 0;
  above, excess = users − capacity; monotone in users.
- `quota_allocation`: quotas sum to total; harvest within
  quota + quota ≤ yield ⇒ stock non-falling.
- `monitoring_and_enforcement`: fine = rate · violation;
  deterrence (stated sense) iff gain < fine; monitoring
  within levy leaves exact remainder.
- `compensation_and_restoration`: residual ≥ 0 iff
  restoration + monitoring ≤ levy; at damage rate iff ≤
  net damage.
- `two_emitter_incidence`: levy splits exactly; levy gap =
  rate · net-emission gap; net positions sum exactly.
- `externality_stabilisation`: extra emissions raise damage
  exactly; extra abatement at damage rate lowers levy
  exactly; harvest shock within bound absorbed.
- `externalities_and_common_resources` (headline): levy =
  net damage at damage rate, sustainable harvest/quota,
  zero congestion within capacity, non-negative residual,
  stock identity, quota sum, net-emission identity.

## NEGATIVE

- `zero_levy_NEGATIVE`: net 90, damage/unit 2, damage 180;
  zero rate collects 0, whole 180 uninternalised.
- `overharvest_NEGATIVE`: stock 1000, yield 120, harvest
  1200 ⇒ next −80; exceeds stock + yield by 80.
- `congestion_NEGATIVE`: 160 users vs capacity 100, excess
  60, cost 3/user ⇒ 180 > levy revenue 150 (stated
  comparison), by 30.
- `weak_enforcement_NEGATIVE`: gain 50, fine rate 4,
  violation 10 ⇒ fine 40 < gain by 10; no deterrence in
  stated sense.

## Witness (concrete)

Emissions 80/60, total 140, damage/unit 2, gross damage
280. Abatement 30/20, net 50/40, total net 90, net damage
180, abatement cost 50, levy rate 2, levy due 180. Stock
1000, yield 120, harvest 70/50 = 120, next stock 1000.
Users 130, capacity 100, excess 30, cost/user 3, congestion
cost 90. Quota 90, share 3/5, quotas 54/36. Monitoring 25,
restoration 60, residual 95. Violation 10, fine rate 4,
fine 40. 20 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Emissions, damage/unit, abatement, cost/unit | Total/net emissions, damage, abatement cost |
| Levy rate | Levy due, split, shortfall, residual |
| Stock, yield, harvests | Next stock, thresholds |
| Users, capacity, cost/user | Excess, congestion cost |
| Quota, share, monitoring, restoration | Quota split, residual |
| Fine rate, violation | Fine, deterrence margin |

## Built on / not claimed / honest gaps

Built on `TaxRedistribution` (1087), `GovernanceWelfare`
(432), `EnergyAllocation` (815), cited as proved there.
Not claimed / gaps: damage/unit, yield, congestion cost
supplied, not measured; levy = damage is accounting at
supplied numbers, not optimality/welfare; deterrence is
fine-vs-gain comparison, not behavioural; endogenous
emission/abatement response to levy; optimal levy beyond
supplied damage rate; many emitters, GE incidence;
stock-dependent regeneration/collapse; quota trading;
congestion pricing/capacity investment; collective
investment (1397), fiscal collection (1398), natural
capital (1400), intergenerational (1401); join to landed
GE; no real numbers.

CI risk: stage integrated, integrated in v2.32. No local compile claim: a /tmp Mathlib-import
variant timed out importing Mathlib on this host, so
first full check is integration build + axiom harvest.
Main risks: named-argument citations
(`GovernanceWelfare.pro_rata_incentive` implicit T/x/x'/i,
`EnergyAllocation.more_energy_useless` implicit inputs,
`TaxRedistribution.post_total/post_gap` implicit ι),
import weight of `TaxRedistribution`/`GovernanceWelfare`,
`norm_num` unfolding witness projections and max in
congestion excess, tuple indices in headline,
`noncomputable section` placement.
Audit: 967 lines, 40 declarations, 40 qualified
`#print axioms`, fields one per line, clean token audit
(no sorry/admit, no lambda, no tool mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
Composition OPEN: `cited_externality_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

Backfill check (2026-12-21): witness/NEGATIVE pair already present
in formal — `headline_witness` applies the headline theorem by
name at `witnessSystem`, with `zero_levy_NEGATIVE`, `overharvest_NEGATIVE`, `congestion_NEGATIVE`, `weak_enforcement_NEGATIVE` (4 NEGATIVEs).
No formal edit made in this round. Label PARTIAL aligns formal
and note; not upgraded. Not compiled locally in this round;
no compile claim — CI/lane verdict remains the check.
