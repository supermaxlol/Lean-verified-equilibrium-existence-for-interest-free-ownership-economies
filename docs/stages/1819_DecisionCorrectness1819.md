# Stage 1819 — Decision correctness: four notions that do not collapse

Module: `DecisionCorrectness1819.lean` (`formal/`, Phase A). Label: **PARTIAL**
(in-model legs proved; stage PARTIAL for reasons in field 5/8).
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main at `a707b8a` (main CI run 50444603887 SUCCESS);
no tag, release or publish.
Old index-based drafts untouched; salvage only where documented below.

## Plan spec vs built

- Plan: Distinguish factual, evidentiary, procedural and rule-relative correctness; normative legitimacy a further question Lean cannot settle by proving rule application.
- Built: ClaimTrue; FactualCorrect, EvidentiaryCorrect, ProceduralCorrect, RuleRelativeCorrect as independent predicates; evaluate profile (procedural+rule-relative+evidentiary by construction, factual not guaranteed); three separations exhibited. Normative legitimacy deliberately not defined.
- Headline: correct_but_factually_wrong; factually_right_procedurally_invalid; factually_right_evidentiary_wrong
- Witness (Test A): witness_1819: all four notions together on canonical path
- NEGATIVE (Test B, same model, one named hypothesis dropped): factual_leg_drop_NEGATIVE (rule-relative correct approval of claim whose event never happened)
- Composition (Test C, exact module/theorem): Stage 1818 evaluate/evaluate_trace_complete/evaluate_approved_requires; Stage 1815 Admissible; Stage 1813 EventExists/conditionQuantity. Salvage: none from superseded 1819 (feedback, Phase F).
- Hollow audit (Test D): Four predicates defined over different inputs (world / evidence / trace / evaluation function); separations are exhibits, not definitional. Legitimacy absence disclosed rather than encoded as a predicate that would be true by construction.
- Remaining gaps: Normative legitimacy OPEN/unformalised by design; factual correctness only relative to modelled World; PARTIAL.

## Semantic specification

1. Phenomenon: Independent dimensions along which a gate decision can be right or wrong. Title checked against content: module contains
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
4. Definitions: Four correctness predicates stipulative-in-model classifications; ClaimTrue descriptive-in-model relative to World; no constitutive legitimacy definition. Type inside model vs under adoption recorded
   separately; inherited load-bearing definitions cited to earlier stage
   notes / ESC stages, not reclassified. Name collisions: `Event` here vs
   `EscPrimitives.Event` (bridge `toEscEvent`, no identification theorem);
   `Record`/`EvidenceRecord` are Phase A objects, not ESC report types.
5. Results inventory: (a) three separation theorems PROVED-in-model; (b) evaluate_correctness_profile; (c) factual-leg-drop boundary. Stage PARTIAL, legitimacy OPEN.
6. Validity domain: Material: factual leg relative to modelled world only. Epistemic: evidentiary leg. Institutional: procedural/rule-relative legs. Normative: explicitly open, non-collapse maintained.
7. ROIE layers: All four validity layers distinguished; normative layer covered by disclosed absence. Invariants satisfied by absence are disclosed
   as absence, not counted as passes.
8. Assumptions: World, gate spec, evidence, facilities, time supplied; correctness is relative to those supplied objects. Supplied outcomes are not presented as
   derived; supplied-object legs keep the stage PARTIAL.
9. Witness: witness_1819: all four notions together on canonical path. Statement exhibits the legs listed; proof term
   applies the composition theorems in field 11. Canonical path is a
   single actor/asset/event family by design (common-path requirement);
   heterogeneity across households/sectors is not claimed for this
   institutional-foundations leg.
10. NEGATIVEs: (a) dropped-hypothesis — factual_leg_drop_NEGATIVE (rule-relative correct approval of claim whose event never happened). Kinds (d)
    inert-parameter and (e) translation-loss recorded in fields 12/13
    where they apply; no declared field is silently inert: unused-for-
    outcome fields (e.g. provenance chain, appeal deadline) are named
    in field 12.
11. Composition and imports: Stage 1818 evaluate/evaluate_trace_complete/evaluate_approved_requires; Stage 1815 Admissible; Stage 1813 EventExists/conditionQuantity. Salvage: none from superseded 1819 (feedback, Phase F).. Method: manual proof-term
    reading at build time (2026-12-18) plus compile; imports are only
    the previous Phase A stage and named ESC base modules actually used.
12. Representational limitations: Factual correctness vacuous for non-decisive outcomes by design; evidentiary leg constrains approvals, denial-evidence relation weaker — disclosed in note. Excluded attributes are
    borne by affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: No translation — predicates over Stage 1818 decisions; coexistence with any external correctness notion untranslated, debt recorded.
14. Revision procedure (in-model): Procedural correctness requires appeal route in trace; meaningful contestability itself Phase D, absence disclosed.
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
    index-based stage 1819 topic replaced by recovered-plan Phase A
    objective for stage 1819 (governing plan + REMAP_1813_1820.md);
    label PARTIAL retained, no label upgrade. Baseline 2026-12-18.
