# Stage 1731 -- OpenEconomyTrade

# Open economy / trade (Stage 1731)

Integrated in v2.34. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no neighbouring stage. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Two-economy overall balances mirror exactly: home plus foreign overall balance equals home plus foreign trade balance, and under mirrored exports/imports the overall balances sum to zero (`overall_balances_mirror`, extracting `OpenEconomyProductiveEquilibrium.overall_balances_sum`). The system fields (exports, imports, prices, rate) are supplied in the base structure; deriving them from the joint tuple's production/ownership coordinates would need a new supplied identification, so that join is PARTIAL.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Two-economy system fields: trade flows, income receipts/payments, prices, nominal rate | Supplied (base hypotheses/fields) |
| Balance mirroring and zero-sum overall balances under mirrored flows | Derived in-proof from the named base theorem |
| Derivation of trade flows/prices from joint tuple; terms-of-trade equilibrium selection | Not claimed; PARTIAL residual |

**NEGATIVE.** `surplus_is_counterpart_deficit_NEGATIVE`: under mirrored flows a positive home overall balance forces a negative foreign one (extracted from the same base theorem) -- both economies cannot run overall surpluses against each other.

**Non-vacuity.** `witness_concrete`: the base witness system has home overall balance `45` and foreign `-45`, summing to zero.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the witness system and evaluates the mirrored zero-sum leg. `mirror_drop_NEGATIVE` raises foreign exports to `36`, dropping mirroring; overall balances then sum to `1`, not zero. Hollow leg named: balance mirroring is accounting algebra from the balance definitions.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
