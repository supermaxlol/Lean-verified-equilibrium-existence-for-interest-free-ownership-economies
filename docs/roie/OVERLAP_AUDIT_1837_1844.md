# Overlap audit — Phase D rebuild 1837–1844

Author: Shehzad Ahmed
Status: PARTIAL, integrated on the feature branch only. Counts unchanged
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL.
No merge to main and no publish in this round. Existing
`batch1837-1844/` drafts untouched, 0 keep as-is; salvage below is
audited idea/shape only, rebuilt over Phase A types.

Governing plan read in full verbatim
(`~/workspace/proactivity/FULL_PLAN_1813_1880_RECOVERED.md`).
Item-by-item confirmation, Phase D: 1837 AppealObject grounds/
claimant/challenged decision; 1838 EvidenceCorrection correct
records/resubmit; 1839 IndependentReview independent authority
(nominal separation ≠ independence); 1840 AppealOutcome upheld/
reversed/remanded (plan table typo `AppealOutcome1830`, module
number 1840); 1841 AppealTimeliness bounded periods; 1842
DecisionTraceDisclosure reasons/evidence sufficient; 1843
MeaningfulAppeal effective contestability (reasons + evidence +
correction + independent reviewer + reversible/remand + timely,
factual vs procedural appeals, justified denial may uphold, no
universal approval); 1844 EndToEndAppealWitness positive+negative.
Pipeline stages not collapsed, five gate outcomes preserved, four
tests per stage, one common path.

Base: Phase A 1813–1820 exact types/theorems (common path farmer/
registry/bank/verifier/herd, `GateDecision` trace, `evaluate`,
correctness notions, 1820 four cases). Phases B/C parallel not yet
available; no B/C types used, gate-network/access-path composition
is integration debt when B/C land.

## Exact reuse (theorem applied in proof)

| Stage | Reused exactly |
|---|---|
| 1837 | 1820 `incorrect_rejection_record_error_case`; 1818 `evaluate_trace_complete` |
| 1838 | 1820 `erroneousEvidence`, incorrect/insufficient cases; 1813 `FaithfulRecord`/`witness_1813`; 1815 `admissibility_rule_dependent`; 1818 `witness_1818`; 1837 `canonicalAppeal` |
| 1839 | 1837 `canonicalAppeal_wellFormed`; Phase A `canonical_institutions_distinct` |
| 1840 | 1838 `correction_resubmission_approves`/`resubmit`; 1839 `canonical_valid_review`; 1820 incorrect case |
| 1841 | 1837 `canonicalAppeal`; 1818 `evaluate` route (deadline proved, not assumed) |
| 1842 | 1818 `evaluate_trace_complete`/`TraceComplete`; 1841 `evaluate_route_deadline` |
| 1843 | 1837–1842 leg definitions/theorems; 1820 `valid_rejection_case` + incorrect case |
| 1844 | 1837–1843 headlines; 1819 `factualCorrect_canonical_evaluate` |

Imported-but-unused: none (linear chain 1837→1844, 1837 imports
1820; manual proof-term reading 2026-12-19).

## Earlier appeal/contestability/dispute material: verdicts

- `AppealsCorrection` (1056, `appeal_helps`/`rounds_error`/
  `rounds_vanish`): scalar error-probability arithmetic. Not
  imported, not re-derived; correction here is record/evidence
  semantics. Untranslated coexistence, no identification claimed.
- `ContestabilityKernel` (1477) / `RecognitionErrorAndContestation`
  (1550 alias) `contestedError`/`contestGain`, `LedgerContestability`
  (1510) door scores: scalar contestability. Not imported, not
  redefined; 1843 is institutional conditions, not a factor.
- `DisputeFinality` (1068, `reversed_unpaid`), `DisputeAudit` (413),
  `FormedDispute` (793): disputed-fund payment/finality semantics.
  Not identified with gate-decision reversal (1840) or filing
  finality (1841). Bridge would need a settlement join, not done.
- `ComputeGovernanceAppeals` (1234 standing/bond/window/arbiter),
  `DynamicComputeRecognitionAppeals`, `DisputeAppealAndResolution`
  (1345 package), `DisputeAppealAndEconomicResolution` (1555 bridge):
  compute-governance/dispute-package semantics over weights and
  escrow. Standing/window shapes are analogues only; not imported,
  no duplicate standing/window theorem claimed over their types.
- `ArbiterIncentives` (418 `honest_iff`/`flat_fee_corruptible`):
  incentive compatibility, not independence of control (1839).
  Not imported.
- `EntryContestabilityStrong1801`, `FirmEntryContestability1805`,
  `FirmContestability1808`: entry/share contestability intensity in
  the dated economy. Different object; not imported.
- `RecognitionErrorAndContestation` headline via 1056: see above.

## Superseded batch1837-1844 salvage (audited, 0 keep)

- 1837 standing idea kept, local `DecisionTrace`/`AppealRecord`/
  `Standing`/`Validity` dropped as duplicates of Phase A trace.
- 1838 (old remedy) three-way outcome + affirm-only NEGATIVE shape
  moved to 1840, rebuilt; old 1839 scalar correction dropped.
- Old 1842 nominal/effective separation + shared-funder NEGATIVE
  shape moved to 1839 with common-control relation added.
- Old 1840 filing window moved to 1841, review-duration bound added.
- 1842 disclosure built new (was missing). Old 1844 capstone leg set
  rebuilt at 1843 to plan six conditions; witnesses split to 1844
  with justified-denial-upheld added.
- `AppealCostAccess1841` (cost/bond) and `RuleContestability1843`
  have no Phase D slot: not rebuilt here; cost belongs to Phase G
  viability pricing, rule amendment to Phase E 1849. Auxiliaries
  remain in the old batch, unintegrated.

## Honest limits

All stages PARTIAL. Supplied/stipulated: governance controller
relation, bound values (30), canonical objects, remand pending
reason. Material validity and normative legitimacy established
nowhere; recognition does not establish existence, condition or
truth. Compile-clean is not closure; no residual count changes.
