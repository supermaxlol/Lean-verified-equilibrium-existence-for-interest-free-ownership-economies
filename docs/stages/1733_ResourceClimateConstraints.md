# Stage 1733 -- ResourceClimateConstraints

# Resource / climate constraints (Stage 1733)

Integrated in v2.34. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no neighbouring stage. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Critical-stock and carbon-budget constraints are exact iff accounting: next natural stock stays at or above critical iff net change covers the margin, and carbon stays within budget iff net emissions fit the headroom (`critical_and_carbon_constraints`, extracting `NaturalCapitalAndClimateTransition.critical_stock_threshold` and `carbon_stock_and_budget`, stated as two legs of one supplied system, not conjoined with the joint tuple). Regeneration, extraction, emissions and sequestration are supplied fields; deriving them from production in the joint tuple is PARTIAL.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Natural/carbon stocks, regeneration, extraction, emissions, sequestration, critical stock, carbon budget | Supplied (base hypotheses/fields) |
| Critical-stock iff, carbon-budget iff, margin/headroom accounting | Derived in-proof from the named base theorem |
| Emissions/extraction derived from joint production; climate damage feedback into productivity | Not claimed; PARTIAL residual |

**NEGATIVE.** `breach_iff_NEGATIVE`: next stock falls below critical iff net change is below minus the margin -- a positive margin today does not protect against a sufficiently negative net change.

**Non-vacuity.** `witness_concrete`: base witness system margin `200` and carbon headroom `100` by direct computation.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the witness system and evaluates both constraint legs. `extraction_drop_NEGATIVE` raises extraction to `400`; next natural stock falls below critical, so that leg fails. Hollow legs named: both iffs are accounting algebra from the stock definitions.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
