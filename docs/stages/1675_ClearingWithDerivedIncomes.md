# Stage 1675 -- ClearingWithDerivedIncomes

# Clearing with derived incomes (Stage 1675)

Roadmap Closure 1667--1716, Milestone 46, Stage 1675:
`ClearingWithDerivedIncomes`. Integrated in v2.34. Classified COMPOSE by the overlap audit.

Stage 1643 joined price clearing at one tuple; Stage 1656 left
price at the unit-cost pin with clearing selection. This stage
states clearing with household income derived: at one Stage 1320
clearing tuple in the compute economy, goods exhaustion, wage and
rent at marginal products, factor exhaustion, household spending
pinned to compute's Euler share, the slack-or-binding regime
(Stage 1174 joint clearing in slack, scarcity rent in binding),
uniqueness of price/quantity/spending, and a claim price clearing
exactly the goods-investment quantity hold simultaneously
(`clearing_identities`, `clearing_regimes`,
`clearing_price_unique`, `joint_clearing_consistent`,
`clearing_existence_uniqueness`) -- and at the same state derived
dividend income aggregates to the capital share of output with
rent and wage positive (Stage 1248 `wage_rent_consistency`), so
the income feeding household spending in clearing is derived
from ownership, not supplied.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, state `s`, quantities `L, C`, factor/claim data, clearing tuple hypothesis | Supplied |
| Goods exhaustion; wage/rent at marginal products; factor exhaustion | Derived (Stage 1320) |
| Household spending `= γ * Y`; spending identity with scarcity term | Derived (Stage 1320) |
| Slack joint clearing or binding scarcity rent | Derived (Stages 1320/1174) |
| Uniqueness of price, quantity, spending | Derived (Stage 1320) |
| Claim price clearing goods-investment quantity, unique, positive | Derived (price discovery) |
| Derived dividend aggregate `= α * Y`; rent/wage positive | Derived (Stage 1248) |
| Price formation beyond unit-cost pin / marginal products | Not claimed; M48 |
| Clearing tuple existence from primitives | Not here; supplied hypothesis, M50 |

**NEGATIVE.** `binding_price_not_slack_pin_NEGATIVE`: a binding
tuple is not cleared by the slack unit-cost pin -- Stage 1174
`JointClearing` at the same coordinates would force price to unit
cost, contradicting binding -- and every other clearing tuple has
the same price, quantity and spending.

**Non-vacuity.** `witness_concrete`: Stage 1320
`witness_clearing` inhabits the binding tuple at price `2`, and
the exhibited claim market clears quantity `1/4` at a positive
price.

**Status: PARTIAL (COMPOSE).** Clearing holds with derived
incomes at the same tuple, in both regimes, with uniqueness.
Price formation beyond the pin and existence from primitives
remain M48/M50.

Strict witness: `headline_witness` applies the headline at concrete parameters, state, clearing tuple and claim market. Strict NEGATIVE: `claim_qty_drop_NEGATIVE` drops the clearing-quantity identification and falsifies the claim-clearing leg.
