# Stage 1818 — Institutional gate core: specification and full decision trace

Module: `InstitutionalGateCore1818.lean` (`formal/`, Phase A). Label: **PARTIAL**
(in-model legs proved; stage PARTIAL for reasons in field 5/8).
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main at `a707b8a` (main CI run 50444603887 SUCCESS);
no tag, release or publish.
Old index-based drafts untouched; salvage only where documented below.

## Plan spec vs built

- Plan: Introduce gate specification and full decision trace; GateDecision=(outcome,reasons,evidence,rule version,procedure,appeal route), five outcomes, not a Boolean, no single numerical score.
- Built: GateOutcome five constructors; Reason, ProcedureStep, AppealRoute, GateSpec, GateDecision six-component trace; evaluate branching on scope/verification/integrity/admissibility/quantity/facility; trace completeness for all inputs; approval requires admissible evidence and sufficient quantity; all five outcomes exhibited.
- Headline: evaluate_trace_complete; evaluate_approved_requires; witness_1818 five outcomes
- Witness (Test A): witness_1818: approved/denied/conditional/pending/referred on common-path variants
- NEGATIVE (Test B, same model, one named hypothesis dropped): boolean_collapse_NEGATIVE (collapse to Boolean identifies conditional/pending with denied while next steps differ)
- Composition (Test C, exact module/theorem): Stage 1815 Admissible/admissibleBool_iff; Stage 1817 FinancingAuthorized/recognition_not_financing (conditional financing case). Salvage: traceOf idea from superseded 1813 rebuilt as six-component trace; separation material not imported (Phase E).
- Hollow audit (Test D): Outcome is computed by evaluate from named legs, not supplied; approval-requires theorem extracts admissibility/quantity from an approved outcome. Trace fields are constructed by evaluate and completeness proved for arbitrary inputs.
- Remaining gaps: One evaluation function/gate family; networks Phase C, appeal handling Phase D, reviewer independence Phase E; PARTIAL.

## Semantic specification

1. Phenomenon: Modular gate decision with auditable trace and non-Boolean outcomes. Title checked against content: module contains
   exactly the objects/results named above, no downstream phase material.
2. Ontologies and relation: InstitutionalAccessControl Phase A ontology,
   `UNVERSIONED — registry debt` (seed entry needed: institutional
   recognition/evidence/gate ontology; no registry identifier invented).
   Inherited ESC ontology cited via Stages 1060/1062/1063/1064 where used.
   Relation: composition (earlier Phase A / ESC theorems applied inside
   this stage, named in field 11); any bridge loss in field 13.
3. Context: none specified — abstract model. No institutional validity
   beyond the model's own rules; no claim about any real jurisdiction,
   institution or period may be drawn.
4. Definitions: GateSpec/GateDecision/evaluate operational-in-model decision procedure, constitutive inside modelled rule system for outcome status, stipulative as model of real gates. Type inside model vs under adoption recorded
   separately; inherited load-bearing definitions cited to earlier stage
   notes / ESC stages, not reclassified. Name collisions: `Event` here vs
   `EscPrimitives.Event` (bridge `toEscEvent`, no identification theorem);
   `Record`/`EvidenceRecord` are Phase A objects, not ESC report types.
5. Results inventory: (a) evaluate_trace_complete, evaluate_approved_requires PROVED-in-model; (b) non_denial_outcomes_distinct; (c) boolean-collapse boundary. Stage PARTIAL.
6. Validity domain: Institutional: trace/outcome semantics in-model. Epistemic: approval rests on admissible evidence, not truth. Material: not established. Normative: rule legitimacy open.
7. ROIE layers: Institutional layer; epistemic leg via admissibility; material/normative explicitly separate. Invariants satisfied by absence are disclosed
   as absence, not counted as passes.
8. Assumptions: Gate spec, rulebook, facilities and decision time supplied; branch order stipulated and documented. Supplied outcomes are not presented as
   derived; supplied-object legs keep the stage PARTIAL.
9. Witness: witness_1818: approved/denied/conditional/pending/referred on common-path variants. Statement exhibits the legs listed; proof term
   applies the composition theorems in field 11. Canonical path is a
   single actor/asset/event family by design (common-path requirement);
   heterogeneity across households/sectors is not claimed for this
   institutional-foundations leg.
10. NEGATIVEs: (a) dropped-hypothesis — boolean_collapse_NEGATIVE (collapse to Boolean identifies conditional/pending with denied while next steps differ). Kinds (d)
    inert-parameter and (e) translation-loss recorded in fields 12/13
    where they apply; no declared field is silently inert: unused-for-
    outcome fields (e.g. provenance chain, appeal deadline) are named
    in field 12.
11. Composition and imports: Stage 1815 Admissible/admissibleBool_iff; Stage 1817 FinancingAuthorized/recognition_not_financing (conditional financing case). Salvage: traceOf idea from superseded 1813 rebuilt as six-component trace; separation material not imported (Phase E).. Method: manual proof-term
    reading at build time (2026-12-18) plus compile; imports are only
    the previous Phase A stage and named ESC base modules actually used.
12. Representational limitations: Single evidence item, single claim per decision; reasons list is singleton; appeal route always issued with fixed reviewer/deadline rule. Excluded attributes are
    borne by affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: No translation — new gate object; relation to Stage 1062 Admits is via admissibility leg only (1815 partial translation). Debt recorded.
14. Revision procedure (in-model): Appeal route present in every trace (reviewer, deadline); whether review can reverse is Phase D — presence here does not establish meaningful appeal.
15. Revision procedure (research): module definitions may be revised by
    the programme owner under ROIE Sections 7.2/9.7/11 with downstream
    re-audit of importing stages 1813-1820 and the four tests re-run;
    decision record: Phase A rebuild follows the recovered governing
    plan over the superseded index-based drafts (remap verdict 0 keep),
    reversal criterion is a governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require an
    adopting institution's actual pipeline records showing the named
    separations; revision trigger is evidence that a stage distinction
    cannot represent a real decision state. No falsifier/competitor is
    invented for definitionally-true in-model results.
18. Changed statements: programme-level restatement — superseded
    index-based stage 1818 topic replaced by recovered-plan Phase A
    objective for stage 1818 (governing plan + REMAP_1813_1820.md);
    label PARTIAL retained, no label upgrade. Baseline 2026-12-18.
