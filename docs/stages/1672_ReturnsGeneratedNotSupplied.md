# Stage 1672 -- ReturnsGeneratedNotSupplied

# Returns generated, not supplied (Stage 1672)

Roadmap Closure 1667--1716, Milestone 46, Stage 1672:
`ReturnsGeneratedNotSupplied`. Integrated in v2.34. Classified COMPOSE by the overlap audit.

Stage 1116 proved log-owner saving under supplied positive
returns; Stage 1117 proved optimality along a generated return
path but did not feed it into issuance, ownership or clearing.
Stage 1641 bridged dividend/wage readings. This stage states the
generated-return characterisation in one headline: the Stage 1130
return is the marginal product of capital and labour income is
the endowment times the marginal product of labour at the same
stock (`JointHouseholdSaving.rent_eq` / `wage_eq`); at the Stage
1248 compute state rent, wage and compute price are positive
marginal products, factor bills exhaust output, and aggregate
dividend income is the capital share of output
(`EndogenousLabourAndHours.wage_rent_consistency`,
`ComputeAugmentedProduction.prices_pos`); and each heterogeneous
type's Euler equation holds at the generated gross return
`1 - δ + rentC` (Stage 1181
`aggregate_saving_heterogeneous` with Stage 1177 `grossReturn`).
No return sequence is supplied anywhere in the headline.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Technology `A, α, β, K0, ℓ`; parameters `par`, state `s`, `C, L`; validity | Supplied |
| Patience `βi`, paths `a0, Lp, Cp`, date | Supplied |
| Return `= FactorPrices.rent`; labour income `= ℓ * FactorPrices.wage` | Derived (Stage 1130) |
| Rent/wage/compute price positive; factor exhaustion; dividend aggregate `= α * Y` | Derived (Stage 1248) |
| Per-type Euler at generated gross return `1 - δ + rentC` | Derived (Stages 1181/1177) |
| Generated returns fed into issuance/ownership/clearing at one tuple | Not here; Stages 1673--1675 |
| Price beyond marginal products / unit-cost pin | Not claimed; M48 |

**NEGATIVE.** `wage_rent_bills_do_not_exhaust_NEGATIVE`: with
compute present, wage bill plus rent bill is strictly below
output -- factor exhaustion leaves exactly the positive compute
bill to the third channel. A two-channel supplied-return reading
cannot exhaust output in the compute economy.

**Non-vacuity.** `witness_concrete`: dated dividend income `1`
and aggregate dividend income `1` at unit data, so the dividend
channel fed by generated returns is inhabited.

**Status: PARTIAL (COMPOSE).** Returns are generated as marginal
products with exhaustion and Euler legs at the same states.
Feeding them into issuance, ownership and clearing is Stages
1673--1675; price formation beyond marginal products is M48.

Strict witness: `headline_witness` applies the headline at concrete parameters and state. Strict NEGATIVE: `compute_zero_drop_NEGATIVE` drops positive compute input and falsifies the rent positivity leg.
