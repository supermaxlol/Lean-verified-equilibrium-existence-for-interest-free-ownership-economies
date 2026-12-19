/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PowerMeasurementOntology2033
import AIDataSourceProvenance1929

/-!
# Power evidence and data provenance (Stage 2034, Wave X)

Plan: bind measurements to sources, units, dates and
limitations. Empirical boundary: this module states the
formal requirements a measurement record must satisfy before
it can support any empirical claim (ROIE Sections 10.2, 12:
indicators bind to sources, units, dates, provenance and
limitations; Goodhart and measurement reactivity are Layer
VII effects to model, not assume away). The canonical record
below is a stipulated placeholder satisfying the requirements
in-model; it is not data, and its value asserts nothing about
any real actor, bank or population.

Overlap audit (exact): indicator specifications are Stage
2033 `IndicatorSpec`, composed. Provenance-is-not-truth is
Stage 1929 `aiDataSourceProvenance1929_PARTIAL` (recorded,
authenticated provenance with tamper failure, composing Stage
1885), imported compiled and composed in the headline; Stage
1929 binds AI source items, this stage binds power
measurement records to unit/date/limitation slots -- bridge by
shared provenance discipline, types not identified. No second
evidence system is defined.

**Status: PARTIAL.** Record requirements proved in-model;
whether any real dataset satisfies them, and measurement
validity itself, are OPEN. Counts 0/2/10 unchanged. No repo
edit, push, merge, CI or publish.
-/

namespace PowerEmpirical

open PowerArchitecture VerifiableAI

/-- A measurement record: an indicator specification (Stage
2033) plus the value slot and the provenance binding the plan
requires -- source, unit, observation dates, collection date,
a named limitation, and the missing-data share. The value is
a placeholder slot; binding a record does not make its value
true (ROIE invariant 3). -/
structure MeasurementRecord where
  spec : IndicatorSpec
  value : Nat
  sourceId : Nat
  unitId : Nat
  startDay : Nat
  endDay : Nat
  collectedDay : Nat
  limitationId : Nat
  missingSharePermille : Nat
  deriving DecidableEq, Repr

/-- The provenance binding, computed leg by leg: a named
source, the unit the specification declares, ordered
observation dates not after collection, a named limitation,
and a missing share within range. Each leg is necessary;
the NEGATIVE drops them one at a time. -/
def ProvenanceBound2034 (r : MeasurementRecord) : Bool :=
  (r.sourceId != 0) && (r.unitId == r.spec.unitId) &&
    decide (r.startDay ≤ r.endDay) &&
    decide (r.endDay ≤ r.collectedDay) &&
    (r.limitationId != 0) &&
    decide (r.missingSharePermille ≤ 1000)

/-- Canonical placeholder record for the financial indicator:
satisfies every binding leg in-model. Stipulated, not data. -/
def canonicalMeasurement2034 : MeasurementRecord :=
  { spec := indicatorFor PowerDomain.financial,
    value := 40, sourceId := 7, unitId := 13,
    startDay := 0, endDay := 364, collectedDay := 365,
    limitationId := 3, missingSharePermille := 25 }

/-- Headline (PARTIAL as a stage, proved in-model): the
canonical record is provenance-bound with unit matching its
specification and dates ordered; Stage 1929 provenance is
recorded on its canonical source while tampering fails its
opening; and the Stage 2033 registry still covers 16
domains. Binding is a requirement on records, not evidence
that any real measurement is valid. -/
theorem powerEvidenceAndDataProvenance2034_PARTIAL :
    ProvenanceBound2034 canonicalMeasurement2034 = true ∧
      canonicalMeasurement2034.unitId =
        canonicalMeasurement2034.spec.unitId ∧
      canonicalMeasurement2034.startDay ≤
        canonicalMeasurement2034.endDay ∧
      canonicalMeasurement2034.endDay ≤
        canonicalMeasurement2034.collectedDay ∧
      provenanceRecorded canonicalSourceA = true ∧
      verifySourceOpening (sourceCommitment canonicalSourceA)
          { canonicalSourceA with statedValue := 9 } = false ∧
      indicatorRegistry.length = 16 :=
  ⟨by decide, rfl, by decide, by decide,
    aiDataSourceProvenance1929_PARTIAL.1,
    aiDataSourceProvenance1929_PARTIAL.2.2.2.2.1,
    powerMeasurementOntology2033_PARTIAL.1⟩

/-- Witness (Test A): the headline applied to the financial
slot, with limitation and missing share named, not hidden. -/
theorem witness_2034 :
    ProvenanceBound2034 canonicalMeasurement2034 = true ∧
      canonicalMeasurement2034.spec.domain =
        PowerDomain.financial ∧
      canonicalMeasurement2034.limitationId = 3 ∧
      canonicalMeasurement2034.missingSharePermille = 25 :=
  ⟨powerEvidenceAndDataProvenance2034_PARTIAL.1, rfl, rfl, rfl⟩

/-- NEGATIVE (Test B, dropped legs named): drop the unit leg
and the record is unbound; drop the limitation leg and it is
unbound; collect before the window ends and it is unbound.
And binding does not determine truth: the same provenance
with a different value slot is equally bound, so provenance
alone cannot establish the measured value (invariant 3). -/
theorem provenance_leg_drop_NEGATIVE :
    ProvenanceBound2034
        { canonicalMeasurement2034 with unitId := 99 } = false ∧
      ProvenanceBound2034
        { canonicalMeasurement2034 with limitationId := 0 } =
        false ∧
      ProvenanceBound2034
        { canonicalMeasurement2034 with collectedDay := 100 } =
        false ∧
      ProvenanceBound2034
        { canonicalMeasurement2034 with value := 41 } = true ∧
      canonicalMeasurement2034.value ≠ 41 := by
  decide

/-- Hollow audit (Test D): binding is computed from the
record's legs, not supplied; flipping the source to unnamed
flips the verdict, and the canonical verdict is not constant
across records. -/
theorem provenance_not_supplied_hollow :
    ProvenanceBound2034 canonicalMeasurement2034 = true ∧
      ProvenanceBound2034
        { canonicalMeasurement2034 with sourceId := 0 } = false ∧
      ProvenanceBound2034
        { canonicalMeasurement2034 with missingSharePermille :=
            1001 } = false := by
  decide

#print axioms PowerEmpirical.powerEvidenceAndDataProvenance2034_PARTIAL
#print axioms PowerEmpirical.provenance_leg_drop_NEGATIVE
#print axioms PowerEmpirical.witness_2034

end PowerEmpirical
