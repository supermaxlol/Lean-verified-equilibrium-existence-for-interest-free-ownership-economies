# Stage 1402: International trade and specialisation

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 18
(1402–1406), Stage 1402, opening the international /
open-economy milestone: trade, comparative advantage,
productive specialisation, cross-border supply chains.
Landed base: imported-hardware foreign-exchange surplus
falls with obsolescence/price, least foreign share,
home-retained surplus, net foreign-exchange condition
(`ImportedCapital.surplus_anti`, `share_star`,
`home_retained`, `nfx_pos_iff`, 814); productive
technology serves non-negative demand, one-good steady
stock (`SelfReproduction.leontief_solution`,
`one_good_stock`, 872–877); bottleneck ≤ each input,
non-binding input useless (`EnergyAllocation.q_le`,
`more_energy_useless`, 815) — grep-verified in
`formal/`. stage integrated in v2.32 only; integrated in v2.32, no repo
edits or commits. Neighbours 1401 and 1403–1406
prose-cited only, not imported.

## Model

Two economies, two goods. Labour endowments and unit
labour requirements per good; opportunity cost of good
X = unitX/unitY. Home specialises in X, foreign in Y;
exchange stated quantities at stated prices; consumption
= output − exports + imports. Transport per unit
exported, tariff levy on import value, imported
supply-chain share of export value, foreign-exchange
reserve absorbs deficit.

## Results

- `comparative_advantage`: home opportunity cost below
  foreign iff cross-product comparison; Y comparison
  reverses; lower requirements in both goods compatible
  with comparative advantage in only one.
- `specialisation_feasibility`: output feasible iff
  ≤ labour/unit requirement; full specialisation uses
  exactly the endowment in each economy.
- `autarky_vs_trade_home`: consumption X = output −
  exports, Y = imports; above autarky in both iff two
  bounds; gains sum exactly.
- `foreign_gains_and_mutual`: foreign consumption =
  imports X, output − exports Y; mutual gain = four
  bounds; world consumption of each good = world
  specialised output — trade creates no goods.
- `terms_of_trade`: export value = import value iff
  price ratio = imports/exports; per-unit gain bounds
  for each side stated exactly.
- `trade_balance_and_reserve`: balance = export −
  import value; balanced/surplus/deficit comparisons;
  next reserve ≥ 0 iff deficit within reserve.
- `transport_and_tariff`: net earnings = export value −
  transport, positive iff per-unit charge below export
  price; tariff revenue and inclusive import cost exact;
  higher rate raises revenue.
- `supply_chain_value_added`: imported cost + domestic
  value added = export value; value added positive iff
  imported share < 1; share increase lowers it exactly.
- `price_bounds_and_gains`: price ratio between the two
  opportunity costs beats home conversion for each side;
  outside, one comparison reverses; interval non-empty
  iff opportunity costs differ in stated direction.
- `scale_and_labour_growth`: maximum output rises with
  labour, falls with unit requirement; per-worker output
  = reciprocal requirement; doubling labour doubles max.
- `specialisation_concentration`: export/import shares
  exact; retained + export share = 1; losing full import
  quantity leaves Y consumption at domestic output (zero
  specialised); Y consumption entirely imported.
- `international_trade_and_specialisation` (headline):
  comparative advantage, feasible specialisation both
  economies, mutual gain over autarky, balanced trade at
  stated ratio, reserve solvency, positive value added,
  world consumption conservation.

## NEGATIVE

- `absolute_advantage_misread_NEGATIVE`: home units 1, 2
  vs foreign 4, 3 — lower in both — yet opportunity
  costs 1/2 vs 4/3 and 3/4 vs 2 split comparative
  advantage. Absolute advantage does not pick the pattern.
- `transport_erases_gains_NEGATIVE`: exports 40 at price
  3 earn 120; transport 2/unit costs 80; net 40 against
  import bill 120, shortfall 80.
- `trade_deficit_reserve_NEGATIVE`: export value 90 vs
  import 150, deficit 60; reserve 40 → −20.
- `terms_collapse_NEGATIVE`: exports 40, imports 30 at
  price 4; export price 3 → 1 cuts value 120 → 40,
  deficit 80, quantities unchanged.

## Witness (concrete)

Labour 100 each. Home units 1/2, foreign 4/2;
opportunity costs 1/2 and 2. Specialised outputs 100/50
use all labour. Exports 40, imports 30. Home consumption
60/30 vs autarky 40/20; foreign 40/20 vs autarky 10/10.
Prices 3/4, values 120 each, balance 0, terms 3/4.
Transport 1/10 per unit, cost 4, net 116. Tariff 1/10,
revenue 12, inclusive cost 132. Imported share 1/4,
input cost 30, value added 90. Reserve 200, next 200.
Export share 2/5. 20 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Labour endowments, unit requirements | Opportunity costs, max outputs, labour used |
| Specialised outputs, exports, imports | Consumption after trade, gains, world totals |
| Autarky quantities | Mutual-gain bounds |
| Prices, transport charge, tariff rate | Values, terms of trade, balance, net earnings, revenue |
| Imported share, reserve | Input cost, value added, next reserve |

## Built on / not claimed / honest gaps

Built on `ImportedCapital` (814), `SelfReproduction`
(872–877), `EnergyAllocation` (815), cited as proved
there. Not claimed / gaps: requirements, quantities,
prices supplied, not measured or predicted; more of both
goods than supplied autarky ≠ welfare theorem without
preferences; balanced trade at supplied prices ≠ market
clearing; tariff/transport arithmetic ≠ optimal policy;
many goods/economies/factors, endogenous prices/terms
(1403), cross-border ownership/settlement (1404),
sovereign/currency risk (1405), open-economy equilibrium
(1406), increasing returns, dynamics/learning, within-
economy distribution, intergenerational incidence
(1401), join to landed GE; no real numbers.

CI risk: stage integrated, integrated in v2.32; local toolchain
exists but Mathlib import / dependency build timed out on
this host (280s), so no compile claim — first full check
is integration build + axiom harvest. Main risks:
`div_lt_div_iff₀` cross-product forms in comparative
advantage/terms of trade; `nlinarith` monomial equalities
in balanced-trade ratio; `field_simp` in feasibility,
concentration shares and witness; tuple indices in
headline; named-argument citations
(`ImportedCapital.surplus_anti`/`share_star`/
`home_retained` implicits, `EnergyAllocation`
`more_energy_useless` implicits); import weight of
`SelfReproduction`; `noncomputable section` placement.
Audit (recounted 2026-12-21, plain read only, not
compiled in this round): 33 declarations, 33 qualified
`#print axioms`, fields one per line. Earlier line count
removed as stale after the headline-witness addition.
Flag: the formal header's witness prose says foreign
autarky is 10 and 20 with the second good equal, but
`witnessSystem.foreignAutarkyY = 10` (foreign consumption
20 is strictly above it), as this note states; the
formal prose is stale on that number.

## Headline witness fix

- `headline_witness` present, applying
  `international_trade_and_specialisation` by name at
  `witnessSystem` for its comparative-advantage leg only:
  the stated conjuncts are the two positive unit-labour
  hypotheses, the cross-product inequality, and the
  resulting opportunity-cost inequality. It does not state
  or discharge the hypotheses of the headline's other
  legs; the earlier claim that it satisfies every
  headline hypothesis was overstated and is corrected
  here. Four NEGATIVEs present as listed.
- Label stays PARTIAL, not upgraded. OPEN gaps stay as
  stated above. Not compiled in this round.
Composition OPEN: `cited_trade_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
