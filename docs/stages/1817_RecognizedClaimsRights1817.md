# Stage 1817 — Recognized claims, rights and obligations; recognition is not financing

Module: `RecognizedClaimsRights1817.lean` (`formal/`, Phase A). Label: **PARTIAL**
(in-model legs proved; stage PARTIAL for reasons in field 5/8).
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main at `a707b8a` (main CI run 50444603887 SUCCESS);
no tag, release or publish.
Old index-based drafts untouched; salvage only where documented below.

## Plan spec vs built

- Plan: Connect recognized assets and events to ownership, rights and obligations; headline RecognizedClaim(c) does not imply FinancingAuthorized(c) (cattle example).
- Built: RecognizedClaim over Stage 1816 Reach; RightsBundle/rightsOf; Facility/FinancingAuthorized as separate bank-granted objects; recognized herd claim with rights attached and no financing; facility grant as separate witness; ESC duty composition.
- Headline: recognition_not_financing; recognized_attaches_rights
- Witness (Test A): witness_1817: recognized, owner farmer, duty quantity 12, no financing authorized
- NEGATIVE (Test B, same model, one named hypothesis dropped): recognition_drop_NEGATIVE (empty recognised set, no ESC duty, Stage 1064); facility_specificity_NEGATIVE (facility over other claim / zero limit does not authorize)
- Composition (Test C, exact module/theorem): Stage 1816 Reach/witness_1816; RightsObligations.no_recognition_no_duty and triggered_mono (Stage 1064) over EscPrimitives.triggered. Salvage: none from superseded 1817 (appeal, Phase D).
- Hollow audit (Test D): FinancingAuthorized is defined from facility objects, not from recognition; counterexample is a recognized claim with empty facility list. rightsOf is a function of the claim; attachment is the recognition hypothesis, disclosed in module doc.
- Remaining gaps: Legal ownership/enforceability, facility granting criteria, collateral and ESC contract formation unmodelled; PARTIAL.

## Semantic specification

1. Phenomenon: Rights attachment by recognition versus separate financing authorization. Title checked against content: module contains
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
4. Definitions: RecognizedClaim/RightsBundle constitutive inside the modelled rule system, stipulative as model of real rights; Facility stipulative; no real rights created. Type inside model vs under adoption recorded
   separately; inherited load-bearing definitions cited to earlier stage
   notes / ESC stages, not reclassified. Name collisions: `Event` here vs
   `EscPrimitives.Event` (bridge `toEscEvent`, no identification theorem);
   `Record`/`EvidenceRecord` are Phase A objects, not ESC report types.
5. Results inventory: (a) recognition_not_financing, recognized_attaches_rights PROVED-in-model; (b) financing_authorized_by_facility, recognized_triggers_duty; (c) recognition-drop and facility-specificity boundaries. Stage PARTIAL.
6. Validity domain: Institutional: rights attachment and financing separation in-model. Material: herd existence assumed from canonical world. Normative: legitimacy of rights allocation open.
7. ROIE layers: Institutional layer (rights/authorization separation); material layer not established by recognition. Invariants satisfied by absence are disclosed
   as absence, not counted as passes.
8. Assumptions: Canonical claim/recognition supplied from earlier stages; facility list supplied (empty in headline). Supplied outcomes are not presented as
   derived; supplied-object legs keep the stage PARTIAL.
9. Witness: witness_1817: recognized, owner farmer, duty quantity 12, no financing authorized. Statement exhibits the legs listed; proof term
   applies the composition theorems in field 11. Canonical path is a
   single actor/asset/event family by design (common-path requirement);
   heterogeneity across households/sectors is not claimed for this
   institutional-foundations leg.
10. NEGATIVEs: (a) dropped-hypothesis — recognition_drop_NEGATIVE (empty recognised set, no ESC duty, Stage 1064); facility_specificity_NEGATIVE (facility over other claim / zero limit does not authorize). Kinds (d)
    inert-parameter and (e) translation-loss recorded in fields 12/13
    where they apply; no declared field is silently inert: unused-for-
    outcome fields (e.g. provenance chain, appeal deadline) are named
    in field 12.
11. Composition and imports: Stage 1816 Reach/witness_1816; RightsObligations.no_recognition_no_duty and triggered_mono (Stage 1064) over EscPrimitives.triggered. Salvage: none from superseded 1817 (appeal, Phase D).. Method: manual proof-term
    reading at build time (2026-12-18) plus compile; imports are only
    the previous Phase A stage and named ESC base modules actually used.
12. Representational limitations: Rights bundle is claimant-centred, no competing claims, no transfer execution, duty quantity equals claimed quantity by stipulation. Excluded attributes are
    borne by affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: Bridge to ESC obligations via toEscEvent and recognised identifier set: preserved trigger/duty mechanics (1064); lost rights-bundle structure; no identification of RightsBundle with ESC obligation book — coexistence disclosed.
14. Revision procedure (in-model): none — absence disclosed: no in-model contest of a recognized claim; Phase D.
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
    index-based stage 1817 topic replaced by recovered-plan Phase A
    objective for stage 1817 (governing plan + REMAP_1813_1820.md);
    label PARTIAL retained, no label upgrade. Baseline 2026-12-18.

Correction (fix brief): rightsOf is unconditional. Recognition hypothesis unused. Rights/duty derivation from recognition OPEN.
