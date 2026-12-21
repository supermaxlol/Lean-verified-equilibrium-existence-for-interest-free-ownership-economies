# Stage 1400: Natural capital and climate transition

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 17
(1397–1401), Stage 1400: natural-resource stocks,
environmental degradation, investment in transition.
Landed base: productive technology serves any non-negative
final demand, one-good steady stock reproduces itself
(`SelfReproduction.leontief_solution`, `one_good_stock`,
Stages 872–877); bottleneck quantity ≤ each input, more
of non-binding input leaves it unchanged
(`EnergyAllocation.q_le`, `more_energy_useless`, 815);
levy share funds infrastructure exactly
(`TaxRedistribution.infrastructure_budget`, 1087) —
grep-verified in `formal/`. stage integrated in v2.32 only; not
integrated. Neighbours
1397–1399, 1401 prose-cited only, not imported.

## Model

One natural stock, one carbon stock, clean/dirty produced
capital. Next natural stock = stock + regeneration +
restoration − extraction − degradation, no interest term.
Next carbon stock = stock + emissions − sequestration vs
supplied budget. Next clean = (1 − depreciation) · clean +
transition investment; next dirty = (1 − depreciation) ·
dirty − retirement. Net benefit (stated sense) = avoided
damage − transition cost. Critical/minimum stock thresholds;
shock vs minimum stock.

## Results

- `natural_stock_dynamics`: next = stock + net change;
  next ≥ 0 iff outflows ≤ stock + inflows; net change =
  inflows − outflows exactly.
- `regeneration_and_extraction_balance`: stock non-falling
  iff extraction + degradation ≤ regeneration +
  restoration; unchanged iff equality; extra extraction
  lowers next by exactly extra.
- `critical_stock_threshold`: margin = stock − critical;
  next ≥ critical iff net change covers shortfall.
- `carbon_stock_and_budget`: next carbon within budget iff
  net emissions ≤ headroom; headroom-after exact.
- `sequestration_requirement`: sequestration ≥ emissions −
  headroom iff within budget; sequestration = emissions ⇒
  carbon stock unchanged; extra sequestration exact.
- `clean_capital_transition`: clean non-falling iff
  transition investment ≥ depreciation · clean stock.
- `dirty_capital_retirement`: dirty falls iff retirement +
  depreciation · dirty > 0; clean−dirty gap and next total
  split exactly.
- `transition_investment_cost_benefit`: net benefit ≥ 0 iff
  cost ≤ avoided damage; fund remainder exact.
- `degradation_and_restoration`: restoration ≥ degradation
  offsets it exactly in net change; monotone in restoration.
- `adaptation_and_shock_resilience`: post-shock ≥ minimum
  iff shock ≤ next − minimum; adaptation adds exactly.
- `intertemporal_natural_capital`: two-period stock = stock
  + both net changes, no interest; solvency iff cumulative
  net change ≥ minimum − stock.
- `natural_capital_and_climate_transition` (headline):
  sustainable outflows, sequestration requirement, clean
  replacement, non-negative net benefit, both stock
  identities, critical threshold, shock absorption.

## NEGATIVE

- `extraction_beyond_regeneration_NEGATIVE`: stock 1000,
  regeneration 100, restoration 0, extraction 160,
  degradation 40 ⇒ next 900, fall = 100 excess.
- `carbon_budget_exceeded_NEGATIVE`: carbon 500, emissions
  120, sequestration 30 ⇒ next 590 vs budget 560, over by
  30; net 90 vs headroom 60.
- `critical_stock_breached_NEGATIVE`: stock 820, critical
  800, margin 20, net −50 ⇒ next 770, below critical by 30.
- `transition_underinvestment_NEGATIVE`: clean 300,
  depreciation 1/10, investment 10 ⇒ next clean 280, below
  by 20; replacement requires 30.

## Witness (concrete)

Natural stock 1000, regeneration 120, extraction 90,
degradation 30, restoration 20, net change 20, next 1020.
Critical 800, margin 200. Carbon 500, emissions 80,
sequestration 50, next carbon 530, budget 600, headroom
100, headroom-after 70. Clean 300, dirty 700, total 1000,
depreciation 1/10, transition investment 60, next clean
330, retirement 40, next dirty 590, next total 920, gap
−260. Cost 45, avoided damage 70, net benefit 25.
Adaptation 35, shock 90, minimum 850, post-shock 930.
20 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Stock, regeneration, extraction, degradation, restoration | Net change, next stock |
| Critical/minimum stock, shock, adaptation | Margin, post-shock stock |
| Carbon stock, emissions, sequestration, budget | Next carbon, headroom, required sequestration |
| Clean/dirty capital, depreciation, investment, retirement | Next clean/dirty, gap, replacement |
| Transition cost, avoided damage | Net benefit |

## Built on / not claimed / honest gaps

Built on `SelfReproduction` (872–877), `EnergyAllocation`
(815), `TaxRedistribution` (1087), cited as proved there.
Not claimed / gaps: regeneration, degradation, budget,
critical stock, avoided damage supplied, not measured;
within-budget is accounting, not climate safety; net
benefit at supplied numbers, not welfare/optimality;
endogenous extraction/emission/investment response;
stock-dependent regeneration, feedback, tipping; damage
functions/temperature; optimal paths/discounting;
stranded assets; many stocks, GE incidence; collective
investment (1397), fiscal funding (1398), internalisation
(1399), intergenerational (1401); join to landed GE; no
real numbers.

CI risk: stage integrated, integrated in v2.32. No local compile claim: a /tmp Mathlib-import
variant timed out importing Mathlib on this host, so
first full check is integration build + axiom harvest.
Main risks: `SelfReproduction.Productive`
/ `mulVec` names and implicit A/c in `leontief_solution`,
implicit a/c in `one_good_stock`, implicit inputs in
`EnergyAllocation.more_energy_useless`, import weight of
`TaxRedistribution`, `norm_num` unfolding witness
projections, tuple indices in headline, `noncomputable
section` placement.
Audit (recounted 2026-12-21, plain read only, not
compiled in this round): 38 declarations, 38 qualified
`#print axioms`, fields one per line. Earlier line count
removed as stale after the headline-witness addition.

## Headline witness fix

- `headline_witness` present, applying
  `natural_capital_and_climate_transition` by name at
  `witnessSystem` for its first leg only: the stated
  conjuncts are extraction + degradation ≤ regeneration
  + restoration, and the resulting non-falling stock.
  It does not state or discharge the hypotheses of the
  headline's other seven legs; the earlier claim that it
  satisfies every headline hypothesis was overstated and
  is corrected here. Four NEGATIVEs present as listed.
- Label stays PARTIAL, not upgraded. OPEN gaps stay as
  stated above. Not compiled in this round.
Composition OPEN: `cited_natural_capital_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
