# Stage 1813 — Reality, observation and record are separate objects

Module: `RealityObservationRecord1813.lean` (`formal/`, Phase A). Label: **PARTIAL**
(in-model legs proved; stage PARTIAL for reasons in field 5/8).
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main at `a707b8a` (main CI run 50444603887 SUCCESS);
no tag, release or publish.
Old index-based drafts untouched; salvage only where documented below.

## Plan spec vs built

- Plan: Define physical conditions, events, observations and records as separate objects; headline EventExists(e) does not imply Recorded(e). Small rigorous distinction, not a giant structure.
- Built: PhysicalCondition, World, Observation, Record as distinct structures; EventExists/ObservedIn/RecordedIn predicates; FaithfulRecord with observation-link, existence and quantity legs; both-directions separation; bridge toEscEvent to EscPrimitives.Event.
- Headline: reality_is_not_recognition (both directions); faithful_record_event_exists; faithful_record_quantity
- Witness (Test A): witness_1813: canonical event exists unrecorded, canonical record faithful and recorded
- NEGATIVE (Test B, same model, one named hypothesis dropped): fabricated_record_NEGATIVE (dropped observation/existence link: record of non-existent event, quantity 500 unsupported); record_error_NEGATIVE (dropped quantity fidelity: stated 5 vs physical 12)
- Composition (Test C, exact module/theorem): InstitutionalAccessControlCommon canonical path; EscPrimitives.Event (Stage 1060) via toEscEvent; EscPrimitives.triggered_empty applied in unrecorded_no_obligation
- Hollow audit (Test D): RecordedIn is defined from records alone, not as EventExists; both separation directions exhibited, so neither predicate is the other by definition. FaithfulRecord legs are hypotheses, conclusion (existence/quantity) extracted, not assumed.
- Remaining gaps: No link from World to real material state; observation production and record-keeping practice unmodelled; PARTIAL.

## Semantic specification

1. Phenomenon: Separation of material occurrence from institutional observation and recording. Title checked against content: module contains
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
4. Definitions: PhysicalCondition/World descriptive-in-model (attempt to represent material state), stipulative as code; Observation/Record operational-in-model (who looked/wrote, when, stated quantity), stipulative as code; no constitutive definition (recording creates no status here). Type inside model vs under adoption recorded
   separately; inherited load-bearing definitions cited to earlier stage
   notes / ESC stages, not reclassified. Name collisions: `Event` here vs
   `EscPrimitives.Event` (bridge `toEscEvent`, no identification theorem);
   `Record`/`EvidenceRecord` are Phase A objects, not ESC report types.
5. Results inventory: (a) reality_is_not_recognition PROVED-in-model; (b) faithful_record_event_exists, faithful_record_quantity, toEscEvent_preserves, unrecorded_no_obligation PROVED-in-model; (c) fabricated/record-error boundary exhibits. Stage PARTIAL.
6. Validity domain: Material: assumed in World, not established. Epistemic: observation/record correspondence only under FaithfulRecord legs. Institutional: none claimed. Normative: none.
7. ROIE layers: Material and epistemic layers; institutional/normative not covered. Invariants: recognition does not establish existence, by construction (separate predicates). Invariants satisfied by absence are disclosed
   as absence, not counted as passes.
8. Assumptions: Canonical world supplied (12 sound head, event occurred). Supplied, not derived: World contents, observation and record objects. Supplied outcomes are not presented as
   derived; supplied-object legs keep the stage PARTIAL.
9. Witness: witness_1813: canonical event exists unrecorded, canonical record faithful and recorded. Statement exhibits the legs listed; proof term
   applies the composition theorems in field 11. Canonical path is a
   single actor/asset/event family by design (common-path requirement);
   heterogeneity across households/sectors is not claimed for this
   institutional-foundations leg.
10. NEGATIVEs: (a) dropped-hypothesis — fabricated_record_NEGATIVE (dropped observation/existence link: record of non-existent event, quantity 500 unsupported); record_error_NEGATIVE (dropped quantity fidelity: stated 5 vs physical 12). Kinds (d)
    inert-parameter and (e) translation-loss recorded in fields 12/13
    where they apply; no declared field is silently inert: unused-for-
    outcome fields (e.g. provenance chain, appeal deadline) are named
    in field 12.
11. Composition and imports: InstitutionalAccessControlCommon canonical path; EscPrimitives.Event (Stage 1060) via toEscEvent; EscPrimitives.triggered_empty applied in unrecorded_no_obligation. Method: manual proof-term
    reading at build time (2026-12-18) plus compile; imports are only
    the previous Phase A stage and named ESC base modules actually used.
12. Representational limitations: Single asset/event canonical path; no sensor error model, no timestamps beyond Nat, no record amendment history. Excluded attributes are
    borne by affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: Bridge toEscEvent to EscPrimitives.Event (Stage 1060): preserved id/time/kind; lost asset, actor, quantity; invented nothing; upgrade needs identification theorem relating ESC recognised sets to RecordedIn — not claimed. No ledger entry cited: new audit in this field, debt recorded.
14. Revision procedure (in-model): none — absence disclosed: no in-model party can challenge a record here; contestability is Phase D (1837-1844), not established by this stage.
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
    index-based stage 1813 topic replaced by recovered-plan Phase A
    objective for stage 1813 (governing plan + REMAP_1813_1820.md);
    label PARTIAL retained, no label upgrade. Baseline 2026-12-18.

Correction (fix brief): Headline separates definitions by example. Faithful-record legs are definition conjuncts. Record to ESC identification OPEN. Witness does not apply the headline; it proves the canonical instance directly.
