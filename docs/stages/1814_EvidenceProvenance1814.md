# Stage 1814 — Evidence provenance: origin, scope, time, integrity, verification

Module: `EvidenceProvenance1814.lean` (`formal/`, Phase A). Label: **PARTIAL**
(in-model legs proved; stage PARTIAL for reasons in field 5/8).
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main at `a707b8a` (main CI run 50444603887 SUCCESS);
no tag, release or publish.
Old index-based drafts untouched; salvage only where documented below.

## Plan spec vs built

- Plan: Define evidence origin, time, scope, integrity and verification provenance; evidence object carries provenance explicitly, not hidden in a Boolean.
- Built: EvidenceScope, Provenance (origin/method/chain), IntegrityStatus, VerificationStatus, EvidenceRecord with plan fields source/event/scope/observedAt/provenance/integrity/verifier/ruleContext plus recordId/statedQuantity; evidenceFromRecord; ProvenancePreserved/ProvenanceSound; verified+intact does not imply truth.
- Headline: evidenceFromRecord_preserves; verified_intact_not_truth
- Witness (Test A): witness_1814: sound provenance on canonical path composed with Stage 1813 faithful-record quantity
- NEGATIVE (Test B, same model, one named hypothesis dropped): integrity_drop_NEGATIVE (compromised evidence passes remaining legs, not sound); verification_drop_NEGATIVE (unverified, not sound)
- Composition (Test C, exact module/theorem): Stage 1813 Record/canonicalRecord/faithful_record_quantity/reality_is_not_recognition in proof terms
- Hollow audit (Test D): ProvenanceSound is a conjunction of named legs, not a truth predicate; verified_intact_not_truth exhibits sound provenance about a non-existent event, so soundness does not define truth into existence.
- Remaining gaps: Integrity checking mechanism, verifier independence and chain-of-custody enforcement unmodelled (Phases D-E); PARTIAL. Salvage: none from superseded 1814 (gate/financing, belongs 1818/1821).

## Semantic specification

1. Phenomenon: Where evidence came from and whether its provenance survives into an evidence record. Title checked against content: module contains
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
4. Definitions: EvidenceRecord/Provenance operational-in-model (origin, method, chain, statuses), stipulative as code; integrity/verification statuses stipulative classifications inside the model, constitutive of nothing real. Type inside model vs under adoption recorded
   separately; inherited load-bearing definitions cited to earlier stage
   notes / ESC stages, not reclassified. Name collisions: `Event` here vs
   `EscPrimitives.Event` (bridge `toEscEvent`, no identification theorem);
   `Record`/`EvidenceRecord` are Phase A objects, not ESC report types.
5. Results inventory: (a) evidenceFromRecord_preserves, verified_intact_not_truth PROVED-in-model; (b) witness_1814 composition; (c) integrity/verification drop boundaries. Stage PARTIAL.
6. Validity domain: Epistemic: provenance preservation established in-model; truth explicitly not. Material: not established. Institutional: verifier named, independence not established. Normative: none.
7. ROIE layers: Epistemic layer primarily; material validity explicitly not lent by verification. Invariant: verification does not establish existence, by exhibit. Invariants satisfied by absence are disclosed
   as absence, not counted as passes.
8. Assumptions: Canonical evidence supplied via evidenceFromRecord from canonical record; verifier identity supplied, independence assumed by naming only — disclosed. Supplied outcomes are not presented as
   derived; supplied-object legs keep the stage PARTIAL.
9. Witness: witness_1814: sound provenance on canonical path composed with Stage 1813 faithful-record quantity. Statement exhibits the legs listed; proof term
   applies the composition theorems in field 11. Canonical path is a
   single actor/asset/event family by design (common-path requirement);
   heterogeneity across households/sectors is not claimed for this
   institutional-foundations leg.
10. NEGATIVEs: (a) dropped-hypothesis — integrity_drop_NEGATIVE (compromised evidence passes remaining legs, not sound); verification_drop_NEGATIVE (unverified, not sound). Kinds (d)
    inert-parameter and (e) translation-loss recorded in fields 12/13
    where they apply; no declared field is silently inert: unused-for-
    outcome fields (e.g. provenance chain, appeal deadline) are named
    in field 12.
11. Composition and imports: Stage 1813 Record/canonicalRecord/faithful_record_quantity/reality_is_not_recognition in proof terms. Method: manual proof-term
    reading at build time (2026-12-18) plus compile; imports are only
    the previous Phase A stage and named ESC base modules actually used.
12. Representational limitations: Chain is a list with no custody rules; no cryptographic integrity; scope taxonomy fixed at four values. Excluded attributes are
    borne by affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: No translation — untranslated coexistence with Stage 1062 report-based evidence until Stage 1815 exhibits the quorum rule as an instance; debt recorded.
14. Revision procedure (in-model): none — absence disclosed: no in-model challenge to provenance; appeal/correction is Phase D.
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
    index-based stage 1814 topic replaced by recovered-plan Phase A
    objective for stage 1814 (governing plan + REMAP_1813_1820.md);
    label PARTIAL retained, no label upgrade. Baseline 2026-12-18.
