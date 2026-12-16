# Stage 1643 — EndogenousPriceClearingJoint

# Endogenous price clearing, joint (Stage 1643)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1643:
`EndogenousPriceClearingJoint`. stage integrated in v2.33; integrated in v2.33 into
the formal library and integrated in v2.33. Classified COMPOSE by the
overlap audit: goods, labour, capital-service and claim prices
clearing simultaneously at one tuple is the new joint statement,
beyond the unit-cost price pin. This file defines no price, market
or clearing object. The headline composes, inside its proof,
`JointGoodsLabourComputeClearing.joint_clearing_consistent`
(Stage 1174, in the slack regime),
`EndogenousFactorPriceClearing.clearing_price_unique` (Stage 1320,
uniqueness of the capital-service price, quantity and household
spending at fixed primitives) and
`EndogenousPriceDiscovery.clearing_existence_uniqueness`
(Stage 1388, the claim price), together with the Stage 1320
`clearing_identities` and `clearing_regimes` at the same tuple.
The claim leg is tied to the tuple, not placed beside it: the
supplied identification `clearingQty m = invG` makes the claim
market clear exactly the goods-investment quantity of the clearing
tuple, so claim demand and claim supply at the formed claim price
both equal `invG`.

**Pin boundary.** In the slack regime the capital-service price is
the unit-cost pin `p = unitCost q a`, Stage 1174 `JointClearing`
holds, and no price formation beyond the pin is claimed there.
Price formation beyond the pin is exactly the binding regime:
`unitCost q a < p`, every operator at capacity, quantity equal to
total capacity and strictly positive rent. The NEGATIVE proves the
pin does not clear a binding tuple and no second clearing price
exists at the same primitives, using
`JointGoodsLabourComputeClearing.price_unique_slack` (Stage 1174)
and `EndogenousFactorPriceClearing.clearing_price_unique`
(Stage 1320). Claiming genuine price formation from the slack pin
alone would overclaim; this file does not.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives `A`, `α`, `γ`, factor quantities `K`, `L`, input prices `q`, common requirements `a`, capacities `cap`, positivity and `0 < unitCost q a` | Supplied; labour supply `L` is fixed, chosen labour is not claimed; operator technology is identical, input prices are not derived |
| Clearing tuple `w r p C cons invG Mh x` with `FactorPriceClearing` | Supplied hypothesis `h`; its construction from primitives is Stage 1320 `endogenous_clearing_exists`, not reproved here |
| Claim schedules `m`, positive demand/supply slopes, price and quantity positivity thresholds | Supplied (Stage 1388 `PriceMarket` fields and hypotheses) |
| Identification `clearingQty m = invG`: claims clear the goods-investment quantity | Supplied hypothesis `hclaimQty`; deriving it from derived saving and issuance is Stages 1638/1646, not here |
| Wage `w = wageC …`, rent `r = rentC …`, both positive; goods exhaustion `cons + invG + resourceCostOf q a C = Y …` | Derived (tuple fields and Stage 1320 `clearing_identities`) |
| Euler exhaustion, household spending `Mh = γ * Y …`, split `cons + invG = w * L + r * K + (p - unitCost q a) * C`, marginal product `rC … = p` | Derived (Stage 1320 `clearing_identities`); spending is pinned, not supplied |
| Slack-or-binding regime; in slack, Stage 1174 `JointClearing`, factor incomes exhaust net output, split divides factor incomes, priced input bill equals `Mh` | Derived (Stage 1320 `clearing_regimes`; Stage 1174 `joint_clearing_consistent`) |
| Uniqueness of `p`, `C`, `Mh` against every other clearing tuple at the same primitives | Derived (Stage 1320 `clearing_price_unique`) |
| Claim excess zero at `clearingPrice m`, claim demand and supply there equal `invG`, claim price and quantity positive, no second claim clearing price | Derived (Stage 1388 `clearing_existence_uniqueness` at the supplied identification) |
| Derivation of `invG`/`Mh` from derived saving `s_t`, fractions or non-labour income; derivation of the claim identification; common fixed point | Not claimed; Stages 1631/1636/1638 and 1646 |

**NEGATIVE.** `binding_price_not_slack_pin_NEGATIVE`: at a binding
tuple, no Stage 1174 slack `JointClearing` holds at the same
coordinates and every other clearing tuple has the same price,
quantity and spending. The unit-cost pin is a regime boundary,
not a universal clearing price.

**Non-vacuity.** `witness_concrete` reuses Stage 1320
`witness_clearing`: the binding tuple at `A = 2`, `α = 1 / 4`,
`γ = 1 / 2`, `K = L = 1`, unit cost `1`, capacity `1 / 4`, price
`2`, quantity `1 / 4`, goods investment `1 / 4`, together with a
claim market whose clearing quantity is `1 / 4`, so the headline
hypotheses, including the claim identification, are inhabited at
stated numbers. The witness is binding, not the slack pin.

**Status: PARTIAL (COMPOSE).** Simultaneous clearing of the four
prices at one tuple, with the claim quantity identified with goods
investment, is proved as stated from the named base theorems. It
is not the joint fixed point: the clearing tuple and the claim
identification are supplied hypotheses, derived saving does not
yet feed `invG` inside this file, and chosen labour, heterogeneous
operator technology and derived input prices remain outside.
