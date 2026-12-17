# Stage 1760 -- MeasurementErrorIdentification

# Measurement error identification (Stage 1760)

Integrated in v2.34. Scope-extension block 1759--1769 of
`GAP_SWEEP2_1759_PLUS.md` (§10, proposed stage 1760; feeds Stage
1759 as a stated boundary only -- no neighbouring stage is imported).
This file composes exact named published base theorems in-proof and
adds only the bounded-error interval algebra below; it redefines no
observable, dataset or provenance predicate. Legs are stated as
separate theorems and are never conjoined into one measurement or
equilibrium claim.

**Headline.** Bounded measurement error identifies an interval,
not a point. If `|observed - true| ≤ ε` then
`true ∈ [observed - ε, observed + ε]`
(`bounded_error_interval`), and two true values both within `ε` of
one observed value differ by at most `2ε`
(`same_observed_truths_within_two_eps`): the identification
interval has width `2ε`, which is the exact attenuation-free
statement available without a noise distribution. The base legs are
separate: valid Stage 1309 observables lie in `[0, 1]`
componentwise (`observable_ranges_leg`, Stage 1309
`ObservableMap.observable_ranges`); dataset reproduction gap is
zero iff reproduced records equal included records, and provenance
rate is `provenanceRecords / includedRecords`
(`dataset_accounting_leg`, Stage 1409
`InstitutionalEconomicEvidenceDataset.reproduction_accounting` and
`provenance_accounting`); honest-record acceptance is the Stage
1548 provenance leg (`provenance_acceptance_leg`,
`EvidenceRecordAndProvenance.headline`).

**Kill criterion applied.** An attenuation coefficient, a noise
variance, or the claim that a named real dataset measures a
joint-tuple coordinate would each need supplied fields (error
distribution/variances; record-to-coordinate identification) that
are not in the named base. Those claims are PARTIAL and the stage
stops at the interval above; the error bound `ε` itself is a
supplied hypothesis here, not derived from data. Empirical scope
remains stopped unless resumed; no real dataset is measured here.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| True value, observed value, error bound `ε` and the bound hypothesis | Supplied (hypotheses of the interval lemmas) |
| Identification interval `[observed - ε, observed + ε]`; `2ε` width bound | Derived in-proof from the supplied bound |
| Observable ranges `[0, 1]`; reproduction/provenance accounting; honest acceptance | Derived in-proof from Stage 1309 / 1409 / 1548 named theorems |
| Noise distribution, attenuation coefficient, proxy validity, record-to-coordinate identification with the joint tuple | Not claimed; PARTIAL residual, stage stops |

**NEGATIVE.** `same_observed_distinct_truths_NEGATIVE`: the single
observed value `1 / 2` is within `1 / 10` of both distinct truths
`2 / 5` and `3 / 5` -- noisy observation alone does not point-
identify the coordinate. Separately, Stage 1548
`all_false_NEGATIVE` (`provenance_rejection_NEGATIVE`): with no
honest record, acceptance fails.

**Non-vacuity.** `witness_concrete`: the bounded-error interval is
inhabited at `true = 2 / 5`, `observed = 1 / 2`, `ε = 1 / 10`, and
the Stage 1548 honest-record witness accepts.

**Strict witness/NEGATIVE (fix pass).** `witness_concrete` already applies `bounded_error_interval` concretely at true value `2/5`, observed `1/2`, tolerance `1/10`, so it is the strict witness. `error_bound_drop_NEGATIVE` drops the error bound at the same observed value and tolerance with true value `2`; the bound and the interval conclusion are both false. Hollow leg: the provenance rate conjunct of `dataset_accounting_leg` is the unfolded definition of `provenanceRate`, so that leg is PARTIAL accounting.

**Status: PARTIAL (BRIDGE).** The interval and base legs are exact;
measurement-error identification beyond the interval is not
discharged and must not be quoted as closed.
