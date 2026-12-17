# Stage 1736 -- MeasurementDataBridge

# Measurement / data bridge (Stage 1736)

Integrated in v2.34. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no neighbouring stage. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Measurement is accounting with explicit gaps: coverage rate is included/eligible with the iff bounds, and reproduction gap is zero iff every included record is reproduced (`coverage_and_reproduction`, extracting `InstitutionalEconomicEvidenceDataset.coverage_and_exclusion` and `reproduction_accounting`). Dataset fields are supplied; no real dataset is measured here (empirical scope remains stopped unless resumed), and identifying dataset records with joint-tuple coordinates would be a new supplied bridge, so the data-to-theory join is PARTIAL.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Dataset system fields: eligible/included/excluded/reproduced records | Supplied (base hypotheses/fields) |
| Coverage-rate identities/bounds; reproduction-gap iff | Derived in-proof from the named base theorem |
| Real-data measurement; record-to-coordinate identification with the joint tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `gap_positive_iff_NEGATIVE`: reproduction gap is positive iff reproduced records fall short of included -- partial reproduction cannot be reported as full.

**Non-vacuity.** `witness_concrete`: coverage identity `coverageRate s * eligibleRecords = includedRecords` whenever eligible is nonzero, extracted from the base theorem.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies `coverage_and_reproduction` at the concrete base `witnessSystem`. Strict NEGATIVE is OPEN: the headline has no hypothesis to drop and its conclusion holds for every dataset system, so no same-model hypothesis-drop counterexample exists. Hollow legs: both headline conjuncts are unfolded definitions (`coverageRate` is included over eligible by definition; `reproductionGap` is included less reproduced by definition), so this stage is PARTIAL accounting, not derived measurement.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
