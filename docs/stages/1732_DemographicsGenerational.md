# Stage 1732 -- DemographicsGenerational

# Demographics / generational (Stage 1732)

Integrated in v2.34. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no neighbouring stage. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Generational replacement is a threshold theorem, not a supplied growth rate: next-generation adults equal `netReproductionRate e * adults`, shrinking below, fixed at, and growing above replacement `1` (`replacement_threshold_bridge`, extracting `DemographyAndMigration.replacement_threshold`). Fertility and survival are supplied fields; deriving them from household optimisation in the joint tuple would be a new supplied field, so endogenous fertility is PARTIAL.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Fertility rate, child survival and other demographic fields | Supplied (base hypotheses/fields) |
| Net reproduction rate sign, generational map and the three threshold regimes | Derived in-proof from the named base theorem |
| Endogenous fertility/survival derived from joint tuple; age-structure identification with ownership cohorts | Not claimed; PARTIAL residual |

**NEGATIVE.** `below_replacement_shrinks_NEGATIVE`: if `netReproductionRate e < 1` every positive adult generation strictly shrinks -- no stationary positive generation exists below replacement.

**Non-vacuity.** `witness_concrete`: the threshold equivalence `netReproductionRate e < 1 ↔ fertilityRate < 1 / childSurvival` at positive fertility/survival, extracted from the base theorem.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at fertility `2`, child survival `1/2`, net reproduction rate `1`. `fertility_drop_NEGATIVE` sets fertility `-1`, dropping positivity; the positive net reproduction leg fails. Hollow leg named: the generational map is the net reproduction rate times adults by definition.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
