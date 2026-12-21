# Stage 1816 — Recognition state machine: no skipping the pipeline

Module: `RecognitionStateMachine1816.lean` (`formal/`, Phase A). Label: **PARTIAL**
(in-model legs proved; stage PARTIAL for reasons in field 5/8).
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main at `a707b8a` (main CI run 50444603887 SUCCESS);
no tag, release or publish.
Old index-based drafts untouched; salvage only where documented below.

## Plan spec vs built

- Plan: Formalize transitions from unobserved events to recorded, evidenced and recognized states.
- Built: RecognitionState (unobserved/observed/recorded/evidenced/recognized/rejected); Reach inductive with per-step guards (observation, record citing it, admissible evidence); inversion theorems extracting guards; rejection branch on inadmissible evidence; bridge to Stage 1063 identifier records.
- Headline: recognized_requires_pipeline; evidenced_requires_admissible; rejected_requires_inadmissible
- Witness (Test A): witness_1816: canonical path recognized under V1, guards extracted; witness_1816_rejected_under_v2: same evidence rejected under V2
- NEGATIVE (Test B, same model, one named hypothesis dropped): evidenced_guard_drop_NEGATIVE (LaxReach recognizes under V2 with inadmissible evidence when evidenced guard dropped)
- Composition (Test C, exact module/theorem): Stage 1815 Admissible/admissibility_rule_dependent; Stage 1813 canonical observation/record; RecognitionTransitions.reach_admitted (Stage 1063) in record_identifiers_recognized. Salvage: 1063 bridge idea from superseded 1816; passAll multi-gate material not imported (Phase C).
- Hollow audit (Test D): Disclosed: no-skip is enforced by constructor discipline; substantive content is guards carried per constructor and extracted by inversion, plus NEGATIVE showing dropped guard admits recognition on inadmissible evidence.
- Remaining gaps: Transition drivers/authority, finality and reversal, appeal of rejection unmodelled (Phase D, Stage 1068 territory); PARTIAL.

## Semantic specification

1. Phenomenon: Ordered pipeline states an event passes through before recognition. Title checked against content: module contains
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
4. Definitions: RecognitionState/Reach stipulative-in-model state discipline; evidenced/recognized constitutive inside the modelled rule system only. Type inside model vs under adoption recorded
   separately; inherited load-bearing definitions cited to earlier stage
   notes / ESC stages, not reclassified. Name collisions: `Event` here vs
   `EscPrimitives.Event` (bridge `toEscEvent`, no identification theorem);
   `Record`/`EvidenceRecord` are Phase A objects, not ESC report types.
5. Results inventory: (a) recognized_requires_pipeline PROVED-in-model; (b) evidenced/rejected guard extraction, record_identifiers_recognized; (c) lax-reach boundary. Stage PARTIAL.
6. Validity domain: Institutional: state reachability under supplied rulebook established. Material: recognized does not imply event happened (1813/1814). Epistemic: admissibility leg only. Normative: none.
7. ROIE layers: Institutional layer over epistemic admissibility; material layer explicitly separate. Invariants satisfied by absence are disclosed
   as absence, not counted as passes.
8. Assumptions: Rulebook and decision time supplied; observation/record/evidence objects supplied per derivation. Supplied outcomes are not presented as
   derived; supplied-object legs keep the stage PARTIAL.
9. Witness: witness_1816: canonical path recognized under V1, guards extracted; witness_1816_rejected_under_v2: same evidence rejected under V2. Statement exhibits the legs listed; proof term
   applies the composition theorems in field 11. Canonical path is a
   single actor/asset/event family by design (common-path requirement);
   heterogeneity across households/sectors is not claimed for this
   institutional-foundations leg.
10. NEGATIVEs: (a) dropped-hypothesis — evidenced_guard_drop_NEGATIVE (LaxReach recognizes under V2 with inadmissible evidence when evidenced guard dropped). Kinds (d)
    inert-parameter and (e) translation-loss recorded in fields 12/13
    where they apply; no declared field is silently inert: unused-for-
    outcome fields (e.g. provenance chain, appeal deadline) are named
    in field 12.
11. Composition and imports: Stage 1815 Admissible/admissibility_rule_dependent; Stage 1813 canonical observation/record; RecognitionTransitions.reach_admitted (Stage 1063) in record_identifiers_recognized. Salvage: 1063 bridge idea from superseded 1816; passAll multi-gate material not imported (Phase C).. Method: manual proof-term
    reading at build time (2026-12-18) plus compile; imports are only
    the previous Phase A stage and named ESC base modules actually used.
12. Representational limitations: One event at a time; no concurrency, no state regression except rejection branch, no deadlines on transitions. Excluded attributes are
    borne by affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: Bridge admRule1816 to RecognitionTransitions.Reach (Stage 1063): preserved recognised-identifier provenance; lost per-event guards in the identifier record; upgrade needs converse construction — not claimed.
14. Revision procedure (in-model): Rejected state names inadmissible evidence as reason; no in-model appeal route yet — Phase D. Absence disclosed.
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
    index-based stage 1816 topic replaced by recovered-plan Phase A
    objective for stage 1816 (governing plan + REMAP_1813_1820.md);
    label PARTIAL retained, no label upgrade. Baseline 2026-12-18.

Correction (fix brief): Reach constructors carry guards directly. No sequential state passage proved. Sequential transition system OPEN.
