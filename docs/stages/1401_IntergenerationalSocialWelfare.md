# Stage 1401: Intergenerational social welfare

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 17
(1397–1401), Stage 1401, Milestone 17 capstone:
distribution of costs, productive assets, public goods
and environmental resources across generations. Landed
base: estate division, estate levy moving shares toward
equal share at exact geometric rate, levy total one, zero
levy persists (`Inheritance.division_closed`,
`levy_closed`, `levy_total`, `no_levy_persists`, 1086);
flat levy + equal transfer keeps total, shrinks gaps,
levy share funds infrastructure exactly
(`TaxRedistribution.post_total`, `post_gap`,
`infrastructure_budget`, 1087); pro-rata/equal payout
totals, concave welfare bound and equalising attainment
(`GovernanceWelfare.proRata_sum`, `equalRule_sum`,
`utilitarian_bound`, `equalizing_attains`, 432) —
grep-verified in `formal/`. stage integrated in v2.32 only; not
integrated. Neighbours
1397–1400 and 1402 prose-cited only, not imported.

## Model

Two generations, three handed-over stocks. Weighted
welfare = present + discount factor · future; floor form
= min of the two; floor gap = max (minimum − future) 0.
Saving allocated to productive investment + bequest.
Productive/public stocks depreciate, topped up by
investment; environmental stock − use + regeneration
against a critical level. Transition costs split by
generation; populations give per-capita amounts.

## Results

- `discounted_welfare`: unit factor = plain sum, zero =
  present alone; monotone in future welfare at
  non-negative factor; below unit factor the shortfall
  is exactly (1 − factor) · future welfare.
- `maximin_and_floor`: smaller welfare ≤ each, equals
  future when future worse off; floor gap zero/positive
  iff future at-or-above/below minimum; future + gap =
  minimum in shortfall.
- `bequest_and_savings`: saving covers investment +
  bequest iff residual ≥ 0; allocation identity;
  per-capita bequest · future population = bequest;
  raising bequest lowers residual exactly; per-capita
  floor need costs need · population.
- `productive_asset_handover`: next − stock = investment
  − replacement; non-declining iff investment covers
  replacement; short by exactly the shortfall.
- `public_goods_handover`: same for public stock;
  combined handover moves by both net additions.
- `environmental_handover`: non-declining iff
  regeneration ≥ use; at/above critical iff net use
  within headroom; use cap = critical condition.
- `cost_incidence`: shares · total = each cost, shares
  sum to 1; shifting cost keeps total, moves present
  share by shift/total; equal costs, equal shares.
- `population_and_per_capita`: per-capita assets fall
  as future population rises; population · per-capita
  welfare returns totals; total comparison exact.
- `intergenerational_pareto`: neither generation worse
  off ⇒ weighted welfare ≥ baseline (strict if present
  strictly better); present gain covering discounted
  future loss keeps weighted welfare from falling —
  compensation arithmetic, payment not claimed.
- `discount_sensitivity`: factor increase raises
  weighted welfare by increase · future welfare; equal
  levels give (1 + factor) · level; factor in [0,1]
  bounds weighted welfare between present and plain sum.
- `sustainability_bundle`: three stocks non-declining
  iff three covering conditions; combined movement =
  three net additions; plus floor = four conditions —
  no stock condition substitutes for the floor.
- `intergenerational_social_welfare` (headline): unit
  factor sum, floor closure, savings residual, both
  depreciating stocks reproduced, environmental stock
  kept, Pareto baseline, critical-level condition.

## NEGATIVE

- `discount_erases_future_NEGATIVE`: factor 1/10, future
  loss 100 costs 10 weighted; present gain 15 raises
  weighted welfare 90 → 95 while smaller welfare falls
  80 → 0.
- `unfunded_handover_NEGATIVE`: stock 1000, depreciation
  1/10, replacement 100, investment 40 hands over 940,
  short 60, bequest 200 still paid.
- `environmental_debt_NEGATIVE`: stock 800, use 180,
  regeneration 50 → 670, below critical 700 by 30, while
  productive/public stocks non-declining.
- `floor_failure_NEGATIVE`: present 120, future 55,
  factor 4/5 ⇒ weighted 164 > 150, yet future below
  minimum 70, gap 15.

## Witness (concrete)

Populations 100/125. Welfare 80/75, factor 4/5,
weighted 140, plain sum 155, smaller 75, minimum 70,
gap 0. Saving 450, investment 250, bequest 200,
residual 0, per-capita bequest 8/5. Productive stock
1000, depreciation 1/10, replacement 100, next 1150,
per-capita next 46/5. Public stock 400, investment 50,
next 410. Environmental 800, use 60, regeneration 90,
next 830, critical 700, headroom 100. Costs 120/90,
total 210, shares 4/7 and 3/7. 20 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Populations, welfares, discount factor, minimum | Weighted/plain/smaller welfare, floor gap |
| Saving, bequest, productive investment | Residual, per-capita bequest |
| Three stocks, depreciation rates, public investment | Replacement needs, next stocks, combined handover |
| Environmental use, regeneration, critical level | Headroom, critical condition |
| Present/future transition costs | Total cost, cost shares |

## Built on / not claimed / honest gaps

Built on `Inheritance` (1086), `TaxRedistribution`
(1087), `GovernanceWelfare` (432), cited as proved
there. Not claimed / gaps: welfare indices, discount
factor and minimum supplied, not measured or ethically
derived; weighted vs floor form not adjudicated;
compensation arithmetic ≠ compensation paid;
non-declining stock total ≠ adequate composition or
distribution; many overlapping generations/demography,
endogenous saving/bequest motives, welfare as function
of consumption and stocks, optimal discounting,
public-goods provision (1397), fiscal funding (1398),
externality pricing (1399), climate dynamics (1400),
international incidence (1402), join to landed GE;
no real numbers.

CI risk: stage integrated, integrated in v2.32; local toolchain
exists but Mathlib import / dependency build timed out on
this host (280s), so no compile claim — first full check
is integration build + axiom harvest. Main risks:
`norm_num` unfolding witness projections and min/max in
smaller welfare/floor gap; `le_div_iff₀` form in
bequest floor need; tuple indices in headline and
sustainability bundle; named-argument citations
(`Inheritance.levy_total` implicit ι/x,
`GovernanceWelfare.utilitarian_bound`/`equalizing_attains`
implicit H/T); import weight of `Inheritance`;
`noncomputable section` placement.
Audit (recounted 2026-12-21, plain read only, not
compiled in this round): 36 declarations, 36 qualified
`#print axioms`, fields one per line. Earlier line count
removed as stale after the headline-witness addition.

## Headline witness fix

- `headline_witness` present, applying
  `intergenerational_social_welfare` by name at
  `witnessSystem` for its floor-gap leg only: the stated
  conjuncts are minimum future welfare ≤ future welfare,
  and the resulting floor gap = 0. It does not state or
  discharge the hypotheses of the headline's other legs;
  the earlier claim that it satisfies every headline
  hypothesis was overstated and is corrected here. Four
  NEGATIVEs present as listed.
- Label stays PARTIAL, not upgraded. OPEN gaps stay as
  stated above. Not compiled in this round.
Composition OPEN: `cited_intergenerational_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
