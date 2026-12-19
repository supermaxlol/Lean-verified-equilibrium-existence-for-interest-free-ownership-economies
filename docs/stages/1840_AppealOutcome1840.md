# Stage 1840 — Appeal outcome: upheld, reversed, remanded

Module: `AppealOutcome1840.lean` (`formal/`, Phase D). Label: **PARTIAL**
(in-model legs proved; stage PARTIAL for reasons in field 5/8).
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main with Phases B-J (1821-1880); no tag, release, publish or Zenodo. Existing drafts1837-1844 untouched, 0 keep
as-is; salvage only where documented below. Governing plan read in
full verbatim (`FULL_PLAN_1813_1880_RECOVERED.md`, Phase D table and
contestability text, Part VI four tests/five outcomes/one common path).
Base: Phase A Stages 1813-1820 decision-trace types
(`InstitutionalAccessControlCommon` through
`RecognitionGateFoundation1820`, integrated formal modules; compiled
against rebuild1813-1820 oleans, identical module names). Phases B/C
parallel, not yet available; no B/C types used.

## Plan spec vs built

- Plan: Model upheld, reversed and remanded decisions. Plan table typo AppealOutcome1830 read as module 1840 (1830 is SequentialGateComposition).
- Built: AppealOutcome three constructors; applyOutcome semantics (upheld preserves challenged, reversed substitutes re-decision, remanded reopens pending at same gate/claim).
- Headline: reversal_changes_incorrect_denial; remand_reopens; outcomes_distinct
- Witness (Test A): witness_1840: independent review assigned and reversal approves
- NEGATIVE (Test B, same model, one named hypothesis dropped): affirm_only_NEGATIVE: upheld-only system leaves factually incorrect denial standing though corrected re-decision approves
- Composition (Test C, exact module/theorem): Stage 1838 correction_resubmission_approves/resubmit; Stage 1839 canonical_valid_review; Stage 1820 incorrect rejection. Salvage: three-way remedy and affirm-only NEGATIVE shape from superseded draft, rebuilt over Phase A trace.
- Hollow audit (Test D): Reversal outcome is the gate-computed corrected re-decision; remand outcome pending is distinct from denied and approved.
- Remaining gaps: Which outcome reviewer must reach on given grounds is 1843; enforcement of reversal not modelled.

## Semantic specification

1. Phenomenon: Three appeal outcomes and their effect on the challenged decision. Title checked against content: module contains
   exactly the objects/results named above, no downstream phase material.
2. Ontologies and relation: InstitutionalAccessControl Phase A/D ontology,
   `UNVERSIONED — registry debt` (seed entry needed: institutional
   recognition/evidence/gate/appeal ontology; no registry identifier
   invented). Relation: composition (earlier Phase A/D theorems applied
   inside this stage, named in field 11); any bridge loss in field 13.
3. Context: none specified — abstract model. No institutional validity
   beyond the model's own rules; no claim about any real jurisdiction,
   institution or period may be drawn.
4. Definitions: operational-in-model definitions, constitutive inside the
   modelled rule system for appeal/decision status, stipulative as model
   of real appeal systems. Inherited load-bearing definitions cited to
   earlier stage notes, not reclassified. Name collisions: `AppealRoute`
   is the Stage 1818 trace route (superseded draft's local AppealRoute
   dropped); `Record`/`EvidenceRecord` are Phase A objects.
5. Results inventory: (a) reversal_changes_incorrect_denial; remand_reopens; outcomes_distinct PROVED-in-model; (b) witness and
   NEGATIVE legs above. Stage PARTIAL.
6. Validity domain: Institutional: appeal/contestability semantics
   in-model. Epistemic: disclosure/correction legs concern evidence
   relied upon, not truth by recognition. Material: ClaimTrue legs reach
   the modelled world only where Stage 1813/1819 theorems are composed.
   Normative: rule legitimacy open, not established by correct review.
7. ROIE layers: Institutional layer; epistemic leg via evidence/
   disclosure; material/normative explicitly separate. Invariants
   satisfied by absence are disclosed as absence, not counted as passes.
8. Assumptions: Gate spec, rulebook, governance, bound values and
   canonical objects supplied/stipulated as documented. Supplied
   outcomes are not presented as derived; supplied-object legs keep the
   stage PARTIAL.
9. Witness: witness_1840: independent review assigned and reversal approves. Statement exhibits the legs listed; proof term
   applies the composition theorems in field 11. Canonical path is a
   single actor/asset/event family by design (common-path requirement);
   heterogeneity across households/sectors is not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — affirm_only_NEGATIVE: upheld-only system leaves factually incorrect denial standing though corrected re-decision approves. Kinds (d)
    inert-parameter and (e) translation-loss recorded in fields 12/13
    where they apply; no declared field is silently inert.
11. Composition and imports: Stage 1838 correction_resubmission_approves/resubmit; Stage 1839 canonical_valid_review; Stage 1820 incorrect rejection. Salvage: three-way remedy and affirm-only NEGATIVE shape from superseded draft, rebuilt over Phase A trace. Method: manual proof-term reading
    at build time (2026-12-19) plus compile; imports are only the
    previous Phase D stage (1837 imports Phase A 1820).
12. Representational limitations: Remand reopens as pending with verificationPending reason stipulated; remand instructions/deadline not modelled. Excluded attributes are
    borne by affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: No identification with Stage 1068 DisputeFinality reversed_unpaid (disputed-fund payment finality, different semantics); see overlap audit.
14. Revision procedure (in-model): Reversed/remanded availability is the reversibility leg of 1843.
15. Revision procedure (research): module definitions may be revised by
    the programme owner under ROIE Sections 7.2/9.7/11 with downstream
    re-audit of importing stages 1837-1844 and the four tests re-run;
    decision record: Phase D rebuild follows the recovered governing
    plan over the superseded index-based drafts (remap verdict 0 keep),
    reversal criterion is a governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require an
    adopting institution's actual appeal records showing the named
    separations; revision trigger is evidence that a stage distinction
    cannot represent a real appeal state. No falsifier/competitor is
    invented for definitionally-true in-model results.
18. Changed statements: programme-level restatement — superseded
    index-based stage 1840 topic replaced by recovered-plan Phase D
    objective for stage 1840 (governing plan + REMAP_1837_1852.md);
    label PARTIAL retained, no label upgrade. Baseline 2026-12-19.
