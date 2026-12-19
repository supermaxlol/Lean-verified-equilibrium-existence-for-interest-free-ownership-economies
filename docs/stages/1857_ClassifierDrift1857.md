# Stage 1857 — ClassifierDrift1857

Module: `ClassifierDrift1857.lean` (`formal/`, Phase F). Label: **PARTIAL**
(in-model legs proved; gaps in fields 5/8/12). Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main with Phases B-J (1821-1880); no tag, release, publish or Zenodo.
Superseded batch1853-1860 drafts untouched, 0 keep as-is; salvage audited
only (see OVERLAP_AUDIT_1853_1860.md). Governing plan read in full verbatim
(`FULL_PLAN_1813_1880_RECOVERED.md`, Phase F table, core loop
D_t -> C_t -> A_t -> Y_t -> D_{t+1}, low classification -> no financing ->
limited investment -> low revenue -> low classification again, Part VI four
tests / five outcomes / one common path).

## Plan spec vs built

- Plan: Model changes in classification functions and criteria over time.
- Cross-cutting: pipeline event->observation->record->evidence->admissibility->recognition->rights->authorization->action->settlement not collapsed; five outcomes approved/denied/conditional/pending/referred distinct, conditional is not denial; four tests; one common institutional path (farmer/registry/bank/verifier/employer, herd/herdClaim/canonicalEvidence/farmerData, financing gate conditional with no facility vs financed counterfactual); honest PARTIAL.
- Built: DatedClassifier/driftClassify/ClassifierDrift; bank threshold 5 at t10 to 10 at t20 reclassifies capableData eligible->ineligible, data fixed.
- Headline: classifier_drift_canonical; drift_tightening_mono; no_drift_same_classification
- Witness (Test A): witness_1857: drift + eligible t10/ineligible t20 + employer classification untouched
- NEGATIVE (Test B, same model, one named hypothesis dropped): fixed_classifier_NEGATIVE (drift tracking dropped: no fixed classification equals both dated outcomes)
- Composition (Test C, exact module/theorem): 1825 threshold_mono/versioned_classification_differs; 1856 classifyBy/four_sources_separated/capableData; 1823 bankClassifier/modular_classification_differs. Salvage: none kept as-is from superseded index-based batch1853-1860 (0 keep); ideas rebuilt only as documented in overlap audit.
- Hollow audit (Test D): Monotonicity and no-drift lemmas general in dated classifiers/data. No conclusion is a supplied hypothesis, structure-field projection or unfolded definition alone; supplied parameters are named in field 8 and keep the stage PARTIAL.
- Remaining gaps: Threshold drift of one criterion; feature/mandate/measurement drift and drift authority (E/I) open.

## Semantic specification

1. Phenomenon: Model changes in classification functions and criteria over time. Title checked against content: module contains exactly the objects/results above, no downstream phase material.
2. Ontologies and relation: InstitutionalAccessControl Phase A/B/D/F ontology, `UNVERSIONED — registry debt` (seed entry needed: institutional recognition/evidence/gate/classification/appeal/feedback ontology; no registry identifier invented). Relation: composition (earlier Phase A/B/D/F theorems applied inside this stage, named in field 11).
3. Context: none specified — abstract model. No institutional validity beyond the model's own rules; no claim about any real jurisdiction, institution or period may be drawn.
4. Definitions: load-bearing definitions in Built above; operational-in-model procedures, constitutive inside the modelled rule system for classification/decision status, stipulative as a model of real institutions; type inside model vs under adoption recorded separately. Inherited definitions cited to earlier stage notes, not reclassified. Name collisions: none new; `Classification`/`ActorData`/`ThresholdCriteria` are Phase B objects, `GateDecision`/`evaluate` Phase A, appeal objects Phase D.
5. Results inventory: (a) headline classifier_drift_canonical; drift_tightening_mono; no_drift_same_classification PROVED-in-model; (b) witness theorem; (c) NEGATIVE boundary theorem. Stage PARTIAL; legitimacy/authority OPEN where applicable (1858 adoption, 1859 real independence).
6. Validity domain: Institutional: dated classification/gate/feedback semantics in-model. Epistemic: classifications rest on dated data/evidence, not truth; recognition/classification does not establish existence, condition or truth. Material: not established. Normative: rule/criterion legitimacy open. Non-collapse per entry.
7. ROIE layers: Institutional and epistemic legs; material/normative explicitly separate and not covered. Invariants satisfied by absence disclosed as absence, not passes.
8. Assumptions: gate specs, rulebooks/criteria, facilities, actor data, feedback increments (+5 revenue/+2 repayment under approval, 0 otherwise), fresh evidence each period (`evidenceAt`), governance and canonical objects supplied/stipulated as named; supplied outcomes never presented as derived; supplied-object legs keep stage PARTIAL. Missing derivations: Threshold drift of one criterion; feature/mandate/measurement drift and drift authority (E/I) open.
9. Witness: witness_1857: drift + eligible t10/ineligible t20 + employer classification untouched. Statement exhibits listed legs; proof term applies composition theorems in field 11. Single canonical actor/asset/event family by design (common-path requirement); household/sector heterogeneity not claimed for this institutional leg.
10. NEGATIVEs: (a) dropped-hypothesis — fixed_classifier_NEGATIVE (drift tracking dropped: no fixed classification equals both dated outcomes). Inert fields and translation loss recorded in fields 12/13 where they apply; no declared field silently inert.
11. Composition and imports: 1825 threshold_mono/versioned_classification_differs; 1856 classifyBy/four_sources_separated/capableData; 1823 bankClassifier/modular_classification_differs. Method: manual proof-term reading at build time (2026-12-19) plus compile; import chain linear 1853->1860, 1853 imports Phase B `ModularGateComposition1828` and Phase D `EndToEndAppealWitness1844` (shared Phase A base, no name collisions, verified by compile).
12. Representational limitations: Threshold drift of one criterion; feature/mandate/measurement drift and drift authority (E/I) open. Excluded attributes borne by affected parties in any real adoption; this abstract model represents none of them.
13. Translation and loss audit: No new translation; relation to ESC base via Phase A admissibility/recognition legs only (1815 partial translation, debt recorded). No identification with scalar feedback/contestability scores of earlier stages. No ledger entry claimed.
14. Revision procedure (in-model): appeal route in every Stage 1818 trace; meaningful review/correction/reversal is Phase D (1837-1844), composed in 1859-1860; rule-version revision modelled in 1858, adoption legitimacy Phase E/I.
15. Revision procedure (research): definitions revisable by programme owner under ROIE Sections 7.2/9.7/11 with downstream re-audit of importing stages and four tests re-run; decision record: Phase F rebuild follows recovered governing plan over superseded index drafts (remap 0 keep, REMAP_PAUSED_1853_1880.md); reversal criterion is governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require an adopting institution's actual dated classification/decision/outcome records showing the named separations and feedback; revision trigger is evidence a stage distinction cannot represent a real dated decision/classification state. No falsifier invented for in-model results.
18. Changed statements: programme-level restatement — superseded index-based stage 1857 topic replaced by recovered-plan Phase F objective (governing plan + REMAP_PAUSED_1853_1880.md); label PARTIAL retained, no upgrade. Baseline 2026-12-19.

Correction (fix brief): No-drift follows by definition. Final NEGATIVE leg is function uniqueness. Integrated on main, no publish.
