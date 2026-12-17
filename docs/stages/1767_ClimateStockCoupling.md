# Stage 1767 -- ClimateStockCoupling

# Climate stock coupling (Stage 1767)

Integrated in v2.34. Scope block 1759--1769 of
`GAP_SWEEP2_1759_PLUS.md` §6/§11: carbon stock as a state variable
with accumulation, damage coupled to the stock, and a tipping
irreversibility NEGATIVE. Composes exact named base theorems
in-proof (`NaturalCapitalAndClimateTransition.carbon_stock_and_budget`,
`sequestration_requirement`, `carbon_budget_exceeded_NEGATIVE`;
`ExternalitiesAndCommonResources.pigouvian_internalisation`); imports
no neighbouring stage and redefines no equilibrium predicate. The
iterated stock path and stock-damage coordinate below are interface
definitions over base primitives, not a new equilibrium concept.

**Headline.** `carbon_path_closed_form`: iterating the base one-step
carbon transition at constant per-period emissions/sequestration
gives stock `carbonStock + n * (emissions - sequestration)` after
`n` periods -- accumulation is exact, with no decay term in the base
transition to discharge it. `damage_coupled_to_stock`: damage priced
on the *next stock* (not only on the flow) splits into damage on the
inherited stock plus damage on net emissions, and at levy rate equal
to damage per unit the base Pigouvian levy equals flow damage
exactly. `breach_not_self_correcting_NEGATIVE`: once the stock is
above budget, sequestration merely equal to emissions leaves it
above budget forever along the path -- returning inside the budget
requires strictly net-negative emissions, quantified exactly by
`return_condition`.

**Kill criterion applied.** Emissions, sequestration, damage per
unit and the carbon budget enter as supplied fields/hypotheses.
Deriving emissions from production in the Stage 1656/1716 joint
tuple, deriving damage per unit from a temperature/damage function,
and identifying this stock coordinate with a tuple coordinate are
not discharged here; each is a supplied coordinate, so the label is
PARTIAL and the stage stops there. No Hotelling scarcity rent is
claimed: the base has no exhaustible-resource rent leg to compose.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Carbon stock, emissions, sequestration, budget, damage per unit, levy rate | Supplied (base fields / hypotheses) |
| Iterated stock path and closed form; stock-damage split; breach persistence; exact return condition | Derived in-proof from named base theorems |
| Emissions derived from joint production; temperature/damage function; tipping threshold derived (vs budget supplied); identification with joint tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `breach_not_self_correcting_NEGATIVE` and
`positive_net_emissions_breach_eventually_NEGATIVE`: at any strictly
positive net emissions the path exceeds any fixed budget at an
explicit period bound.

**Non-vacuity.** `witness_concrete`: base witness stock `500`,
net emissions `30`, path value `590` after 3 periods, inside budget
`600`; one further period breaches it.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the closed form at stock `500`, emissions `80`, sequestration `50`, three periods, and the return condition at the witness system. `levy_rate_drop_NEGATIVE` drops the levy rate equality condition in the damage leg at the same externality witness system with levy rate `1`; levy due no longer equals net damage. Hollow leg: the closed form is the unfolded iteration definition of `carbonPath` with supplied constant flows, so that leg is PARTIAL as climate content.

**Status: PARTIAL.** Stock accumulation, damage coupling and
irreversibility are exact as stated; the supplied-coordinate
residual above is not discharged and must not be quoted as closed.
