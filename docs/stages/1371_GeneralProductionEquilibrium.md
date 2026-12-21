# Stage 1371: General production equilibrium

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 11 (general
production theory), closing stage: existence and
characterisation of production equilibrium across the
specified technology classes. Stages 1367–1370 (general
technology, heterogeneous firms, substitution/complementarity,
endogenous innovation) are stages integrated in v2.32, prose-cited here;
importing them would break standalone compilation. The landed
base already proves multi-good production equilibrium
existence (`ProductionEconomy`, `CorrProductionEconomy`,
`ArrowDebreu.Economy`); this stage characterises the
equilibrium class by class in one scalar market — what pins
the price, who earns rent, how equilibrium moves with the
class and with productivity. stage integrated in v2.32 only; not
integrated, not compiled locally (no local oleans for the
landed modules).

## Model

`EquilibriumEconomy`: linear demand `a - b * p`, plus one
parameter per class — constant `unitCost` (CRS, Stage 1367),
quadratic-cost `curvature` (decreasing returns, supply
`p / curvature`), essential-input `capacity` (Leontief cap,
Stage 1369), `wage` with firm productivities
`prodLow < prodHigh` (Stage 1368), innovation `step` dividing
unit cost (Stage 1370).

## Results

- `existence_and_uniqueness`: continuous supply on
  `[0, pbar]` with excess demand nonnegative at 0,
  nonpositive at `pbar` ⇒ exactly clearing price exists
  (IVT); with `0 < b` and monotone supply the price is
  unique. Regularity ⇒ existence, strict monotonicity ⇒
  uniqueness.
- `complementary_equilibrium_exists`: continuity + upper
  boundary sign alone ⇒ `p ≥ 0`, excess ≤ 0,
  `p * excess = 0` (scalar shadow of landed clearing with
  zero price in excess supply).
- `crs_equilibrium`: price = unit cost, quantity = demand at
  unit cost, zero per-unit profit, positive quantity iff unit
  cost below choke price `a / b`, demand expansion raises
  quantity one-for-one at unchanged price.
- `drs_equilibrium`: closed form price
  `a * curvature / (1 + b * curvature)`, quantity
  `a / (1 + b * curvature)`, marginal cost = price, profit
  `price ^ 2 / (2 * curvature) > 0` (rent CRS competed
  away), price below choke, demand expansion raises both.
- `leontief_equilibrium`: quantity
  `min capacity (demand at unit cost)`, price
  `max unitCost ((a - capacity) / b)`, exact clearing both
  regimes, scarcity rent ≥ 0, zero iff cap non-binding,
  strictly positive when binding.
- `heterogeneous_selection`: cutoffs
  `wage / prodHigh < wage / prodLow`; exact active-set
  regimes by price; at the low cutoff marginal firm rent 0,
  high firm rent
  `wage * (prodHigh - prodLow) / (prodLow * prodHigh) > 0`.
- `innovation_shift`: step dividing unit cost lowers CRS
  price by `unitCost * (1 - 1 / step)`, raises quantity by
  `b * unitCost * (1 - 1 / step)`; but under a binding cap
  the price does not move and the whole saving is absorbed
  into scarcity rent (1369 × 1370 join).
- `equilibrium_package`: all of the above under one
  hypothesis set for the same demand curve.
- `cited_existence_legs_beside_headline`:
  `ProductionEconomy.equilibrium_exists`,
  `CorrProductionEconomy.equilibrium_exists`,
  `ArrowDebreu.Economy.competitive_equilibrium /
  dividends_exhaust_profit / dividend_nonneg` (with
  `GEOverlap.priceSimplex`, `MaximumTheorem.val`,
  `ArrowDebreu.budgetU` qualified, named arguments for
  section-implicit `I J S`), `FactorPrices.euler /
  prices_pos / homogeneous`, cited whole.

## NEGATIVE

- `discontinuous_supply_no_equilibrium_NEGATIVE`: step supply
  (0 below price 2, 10 at/above) vs demand `6 - p` — no
  clearing price, no complementary equilibrium. Existence
  fails without regularity/convexity.
- `flat_demand_not_unique_NEGATIVE`: zero demand slope ⇒
  demand price-independent; constant demand/supply 5 clears
  at every price (1 and 2 both equilibria). Uniqueness fails
  without strict monotonicity.
- `class_decides_equilibrium_NEGATIVE`: same demand `10 - p`,
  unit cost 2 ⇒ CRS price 2 quantity 8 vs binding-capacity-4
  price 6 quantity 4. Demand alone does not pin equilibrium.

## Witness (concrete)

Intercept 10, slope 1, unit cost 2, curvature 1/2, capacity
4, wage 6, productivities 2 and 3, step 2. CRS price 2
quantity 8, choke 10; DRS price 10/3, quantity 20/3, supply
20/3, marginal cost 10/3, profit 100/9; Leontief price 6,
quantity 4, rent 4; cutoffs 2 and 3, inframarginal rent 1;
innovation halves unit cost to 1, saving 1, quantity 9,
binding cap holds price 6 with rent rising to 5; excess
demand vs DRS supply 10 at price 0 and −20 at price 10,
discharging the existence interval hypotheses at numbers.
`witness_concrete` exhibits all of it.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Linear demand `a`, `b` | Scalar existence; complementary equilibrium |
| Unit cost, curvature, capacity | Uniqueness under strict monotonicity |
| Wage, two productivities, step | Closed-form equilibrium per class |
| Continuity + boundary signs (existence) | Rent per class: 0 CRS, > 0 DRS, scarcity, selection |
| Monotone supply (uniqueness) | Innovation comparative statics, both regimes |
| Landed multi-good existence/exhaustion | Three NEGATIVEs |

## Built on / not claimed

Built on `ProductionEconomy`, `ConvexValuedProduction`,
`ArrowDebreuGeneral`, `FactorPrices` (all landed,
grep-verified in `formal/`; `priceSimplex` in
`GEOverlap.lean`, `val` in `MaximumTheorem.lean`), cited as
proved there. Not claimed: class characterisation inside the
multi-good engines (existence only there); endogenous factor
prices feeding unit cost (wage/unit cost are parameters);
entry/exit dynamics; substitution changing the class as
relative prices move; innovation chosen inside equilibrium;
welfare ranking of classes; stability/tatonnement; any
empirical number.

CI risk: stage is integrated, integrated in v2.32; no local
oleans, so the integration build and axiom harvest are the
first full compiler check. Main risks: the cited-bundle
restatements in `cited_existence_legs_beside_headline` matching sources
exactly (especially `competitive_equilibrium` with qualified
`GEOverlap.priceSimplex` / `MaximumTheorem.val` /
`ArrowDebreu.budgetU (S := S)`), `intermediate_value_Icc'`
argument order and implicit value inference,
`div_lt_div_iff₀` (parallel to landed `div_le_div_iff₀`),
`field_simp`/`ring` closing the DRS and rent identities
(nonzero hypotheses supplied explicitly), `unfold ... at *`
in the Leontief price-case helpers, structure-update
projection reductions stated as `rfl` haves, and the witness
`norm_num` over `max`/`min` in the Leontief definitions.

Fix note. `headline_witness` applies `equilibrium_package` at the witness economy. `headline_NEGATIVE` drops the productivity gap. Status stays PARTIAL. OPEN: equilibrium selection across technology classes. Pair already present on re-check (2026-12-21 backfill): no formal change this round, note only. Corrected count: 4 NEGATIVE theorems in total (3 stage NEGATIVEs above plus `headline_NEGATIVE`); 29 declarations, each with a qualified `#print axioms`. Not compiled locally this round; no compile claim — CI verdict is the parent's to obtain. Label remains PARTIAL, not upgraded.
Composition OPEN: `cited_existence_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
