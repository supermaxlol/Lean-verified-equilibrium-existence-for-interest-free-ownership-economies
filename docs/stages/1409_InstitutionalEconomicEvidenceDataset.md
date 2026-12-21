# Stage 1409: Institutional economic evidence dataset

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 19
(1407–1411), Stage 1409: reproducible data on productive
ownership, financing arrangements, institutional rules and
outcomes. Landed base: evidence rule reads reports alone,
enough yes reports accepted, too few false reports rejected
(`EvidenceInterface.reads_only_reports`,
`false_reports_settle`, `few_liars_reject`, 532); capital
income distributed in proportion to ownership, total wealth
= labour income + profit at shares summing to one
(`OwnershipDistribution.capital_income_share`,
`total_wealth`, 250); units recover amount raised, NAV
payment pays exactly assets, par claims above assets leave
a holder short (`FinancingClaims.units_value`, `nav_total`,
`par_trilemma`) -- grep-verified in `formal/`. stage integrated in v2.32
only; integrated in v2.32. Neighbours
1407, 1408, 1410, 1411 prose-cited only, not imported.
**No data in hand and none claimed**; counts are supplied
numbers in a stated dataset description.

## Model

One dataset description by supplied counts: eligible,
included, excluded; complete, incomplete; missing
ownership/financing/institutional/outcome; duplicate,
unique; validated, rejected; with/without provenance;
source, reproduced; previous included, added, removed;
fields per record, observed field cells; target coverage,
tolerance. Nothing collected, sampled, cleaned or linked.

## Results

- `coverage_and_exclusion`: inclusion residual = eligible −
  included − excluded, zero iff eligible = included +
  excluded; coverage = included/eligible ≤ 1 iff included
  ≤ eligible (eligible > 0).
- `completeness_accounting`: completeness residual zero iff
  included = complete + incomplete; completeness =
  complete/included.
- `missing_field_composition`: missing-field total = sum of
  the four missing counts; total ≥ each category at
  non-negative counts; smaller missing ⇒ larger present.
- `field_cell_accounting`: expected cells = included ·
  fields per record; missing cells = expected − observed,
  zero iff observed = expected; observed + missing =
  expected; observed = expected − missing total ⇒ missing
  cells = missing total.
- `duplicate_and_unique_records`: uniqueness residual zero
  iff included = unique + duplicate; duplicate rate =
  duplicate/included.
- `validation_and_rejection`: validation residual zero iff
  included = validated + rejected; validation rate =
  validated/included.
- `provenance_accounting`: provenance residual zero iff
  included = with provenance + without; provenance rate =
  with provenance/included.
- `reproduction_accounting`: reproduction gap = included −
  reproduced, zero iff reproduced = included, positive iff
  reproduction falls short; rate = reproduced/included.
- `version_change_accounting`: version residual zero iff
  included = previous + added − removed; net change =
  added − removed.
- `rate_bounds_and_ordering`: coverage, completeness,
  validation, provenance, reproduction rates in [0,1] under
  non-negative count-within-denominator conditions;
  coverage ≥ target iff included ≥ target · eligible
  (eligible > 0).
- `target_coverage_and_tolerance`: coverage residual =
  coverage − target; within tolerance iff in [−tol, tol];
  outside iff below −tol or above tol (`abs_le`/`lt_abs`).
- `joint_dataset_conditions`: zero inclusion/completeness/
  uniqueness/validation/provenance/version residuals + zero
  reproduction gap + coverage residual in tolerance ⇒ all
  splits, reproduction = included, residual in band.
- `scale_and_units_dataset`: common scaling leaves coverage,
  completeness, reproduction rates unchanged; coverage ·
  eligible = included.
- `institutional_economic_evidence_dataset` (headline):
  under accounting/reproduction/tolerance conditions —
  eligible and included splits each stated way, version
  change accounts for included, reproduction returns it,
  coverage residual in tolerance, missing cells = expected
  − observed.

## NEGATIVE

- `coverage_above_eligible_NEGATIVE`: included 220 vs
  eligible 200 ⇒ coverage 11/10 > 1, balance −20.
- `complete_incomplete_above_included_NEGATIVE`: complete
  170 + incomplete 30 = 200 > included 180, residual −20.
- `duplicate_double_count_NEGATIVE`: unique 170 + duplicate
  30 = 200 > included 180 by 20.
- `reproduction_shortfall_NEGATIVE`: reproduced 150 vs
  included 180 ⇒ gap 30, rate 5/6 < 1.

## Witness (concrete)

Eligible 200, included 180, excluded 20, coverage 9/10.
Complete 160, incomplete 20, completeness 8/9. Missing
ownership 5, financing 7, institutional 3, outcome 5,
total 20. Fields/record 4, expected cells 720, observed
700, missing cells 20. Duplicate 10, unique 170, duplicate
rate 1/18. Validated 165, rejected 15, rate 11/12.
Provenance 175, without 5, rate 35/36. Source 190,
reproduced 180, gap 0, rate 1. Previous 170, added 15,
removed 5. Target 4/5, tolerance 1/10, coverage residual
1/10. Present: ownership 175, financing 173,
institutional 177, outcome 175. 22 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Eligible/included/excluded counts | Inclusion residual, coverage |
| Complete/incomplete counts | Completeness residual/rate |
| Missing counts by category | Missing total, present counts |
| Fields/record, observed cells | Expected/missing field cells |
| Duplicate/unique counts | Uniqueness residual, duplicate rate |
| Validated/rejected counts | Validation residual/rate |
| Provenance counts | Provenance residual/rate |
| Source/reproduced counts | Reproduction gap/rate |
| Previous/added/removed counts | Version residual |
| Target coverage, tolerance | Coverage residual, band position |

No dataset supplied or claimed; supplied = counts a dataset
description would have to report.

## Built on / not claimed / honest gaps

Built on `EvidenceInterface` (532), `OwnershipDistribution`
(250), `FinancingClaims`, cited as proved there. Not claimed
/ gaps: no data in hand; supplied numbers ≠ dataset, sample,
source or evidence; zero residual ≠ check on real records;
reproduction rate 1 ≠ reproduction carried out; provenance
counts ≠ provenance chain; actual dataset/record/field
definition/sampling frame/source; observables (1407);
identification/calibration (1408); architecture comparison
(1410); out-of-sample validation (1411); linkage,
deduplication, missingness mechanisms, measurement error,
disclosure control; join to landed GE; no real numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain claim — first full check is integration build +
axiom harvest. Main risks: `EvidenceInterface` citations
with implicit `{A}`/`[Fintype A]` and `@`-explicit instance
arguments; `OwnershipDistribution` citations with implicit
`{H}`/`[Fintype H]` (S instance assumed not included);
`Finset.univ.filter` form in `few_liars_reject` statement;
`div_le_one`/`one_lt_div`/`abs_le`/`lt_abs`/
`div_le_div_of_nonneg_right`/`mul_div_cancel_right₀`/
`mul_div_mul_left` forms; tuple indices in joint/headline
projections; import weight of `FinancingClaims`;
`norm_num` on `|residual|` witness/NEGATIVE conjuncts;
`noncomputable section` placement.
Audit: 1027 lines, 36 declarations, 36 qualified
`#print axioms` in declaration order, fields one per line,
clean token audit (no sorry/admit, no lambda, no tool
mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
Composition OPEN: `cited_dataset_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

## Backfill check (witness/NEGATIVE pair)

- Pair already present, no formal edit this round: `witness_concrete`
  plus `headline_witness`, which states all eight hypotheses of the
  headline's first leg (the six record-accounting balances,
  reproduction gap zero, coverage residual within tolerance) as
  conjuncts at `witnessSystem` and applies
  `institutional_economic_evidence_dataset` by name for the last leg.
  Four NEGATIVEs present: `coverage_above_eligible_NEGATIVE`,
  `complete_incomplete_above_included_NEGATIVE`,
  `duplicate_double_count_NEGATIVE`, `reproduction_shortfall_NEGATIVE`.
- Label stays PARTIAL, not upgraded. This is an empirical-facing
  stage: record counts and rates are supplied concrete values, never
  a proved dataset, sample, source, or reproduction carried out on
  real records.
- Audit count corrected above to the current formal file
  (1027 lines, 36 declarations, 36 qualified `#print axioms`).
- Not compiled in this round: no local compile was run; compile/CI
  verdict remains with the integration build and axiom harvest.
