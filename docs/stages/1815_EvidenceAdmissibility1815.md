# Stage 1815 — Evidence admissibility is rule-dependent

Module: `EvidenceAdmissibility1815.lean` (`formal/`, Phase A). Label: **PARTIAL**
(in-model legs proved; stage PARTIAL for reasons in field 5/8).
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main at `a707b8a` (main CI run 50444603887 SUCCESS);
no tag, release or publish.
Old index-based drafts untouched; salvage only where documented below.

## Plan spec vs built

- Plan: Define which evidence is admissible under a particular rule version; same evidence may satisfy one institution's requirements and fail another's.
- Built: Rulebook object (version/issuer/scope/authorised origins/maxAge/requireVerified); Admissible as five named legs; admissibleBool proved equivalent; same canonical evidence admissible under V1, inadmissible under V2 (window) and bank rulebook (scope/origin); Stage 1062 quorum rule exhibited as one instance.
- Headline: admissibility_rule_dependent
- Witness (Test A): witness_1815: admissible + sound provenance + boolean form, composed
- NEGATIVE (Test B, same model, one named hypothesis dropped): integrity_leg_drop_NEGATIVE (compromised evidence admitted by remaining legs); window_leg_NEGATIVE (expired window alone rejects)
- Composition (Test C, exact module/theorem): Stage 1814 canonicalEvidence/ProvenanceSound; EvidenceAdmission.Admits/admits_quorum/false_recognised (Stage 1062) via toEscEvent in quorum_rule_instance; salvaged authYes_mono from superseded 1814 draft (duplicate-audited, no base namesake)
- Hollow audit (Test D): Admissible legs are explicit criteria, not a supplied outcome field; rule-dependence exhibit changes one named criterion (window) between V1/V2. Quorum instance not identified with Admissible — coexistence disclosed.
- Remaining gaps: Rulebook legitimacy, issuance authority and version transitions unmodelled (Phases E/I); PARTIAL.

## Semantic specification

1. Phenomenon: Institution-relative admissibility of the same evidence under different rule versions/mandates. Title checked against content: module contains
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
4. Definitions: Rulebook/Admissible constitutive inside the modelled rule system (satisfying it makes evidence admissible there), stipulative as a model of any real institution; criteria operational-in-model. Type inside model vs under adoption recorded
   separately; inherited load-bearing definitions cited to earlier stage
   notes / ESC stages, not reclassified. Name collisions: `Event` here vs
   `EscPrimitives.Event` (bridge `toEscEvent`, no identification theorem);
   `Record`/`EvidenceRecord` are Phase A objects, not ESC report types.
5. Results inventory: (a) admissibility_rule_dependent PROVED-in-model; (b) admissibleBool_iff, authYes_mono, quorum_rule_instance; (c) integrity/window drop boundaries. Stage PARTIAL.
6. Validity domain: Institutional: admissibility relative to supplied rulebooks established in-model. Material/epistemic: admissibility does not establish truth (1814). Normative: rulebook legitimacy open.
7. ROIE layers: Institutional layer; epistemic/material explicitly not collapsed into admissibility. Invariants satisfied by absence are disclosed
   as absence, not counted as passes.
8. Assumptions: Rulebooks supplied; authorised origins and windows stipulated, not derived from mandate or law. Supplied outcomes are not presented as
   derived; supplied-object legs keep the stage PARTIAL.
9. Witness: witness_1815: admissible + sound provenance + boolean form, composed. Statement exhibits the legs listed; proof term
   applies the composition theorems in field 11. Canonical path is a
   single actor/asset/event family by design (common-path requirement);
   heterogeneity across households/sectors is not claimed for this
   institutional-foundations leg.
10. NEGATIVEs: (a) dropped-hypothesis — integrity_leg_drop_NEGATIVE (compromised evidence admitted by remaining legs); window_leg_NEGATIVE (expired window alone rejects). Kinds (d)
    inert-parameter and (e) translation-loss recorded in fields 12/13
    where they apply; no declared field is silently inert: unused-for-
    outcome fields (e.g. provenance chain, appeal deadline) are named
    in field 12.
11. Composition and imports: Stage 1814 canonicalEvidence/ProvenanceSound; EvidenceAdmission.Admits/admits_quorum/false_recognised (Stage 1062) via toEscEvent in quorum_rule_instance; salvaged authYes_mono from superseded 1814 draft (duplicate-audited, no base namesake). Method: manual proof-term
    reading at build time (2026-12-18) plus compile; imports are only
    the previous Phase A stage and named ESC base modules actually used.
12. Representational limitations: Single evidence item per admissibility judgement; no evidence combination, weighting or conflict rules; no numerical score by design. Excluded attributes are
    borne by affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: Partial translation: Stage 1062 Admits exhibited as quorum instance over bridged ESC event; preserved quorum/window idea; lost evidence-record structure, scope, provenance; no identification theorem — coexistence, debt recorded.
14. Revision procedure (in-model): none — absence disclosed: no in-model challenge to a rulebook; amendment is Phase E/I.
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
    index-based stage 1815 topic replaced by recovered-plan Phase A
    objective for stage 1815 (governing plan + REMAP_1813_1820.md);
    label PARTIAL retained, no label upgrade. Baseline 2026-12-18.
