# Stage 1848 — ImmutableRuleVersion1848

Module: `ImmutableRuleVersion1848.lean` (`formal/`, Phase E). Label: **PARTIAL**
(in-model legs proved; gaps in fields 5/8/12). Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main with Phases B-J (1821-1880); no tag, release, publish or Zenodo.
Superseded batch1845-1852 drafts untouched; salvage only as documented
(remap KEEP 0/8 for this phase; existing drafts 0 keep as-is).

## Plan spec vs built

- Plan (FULL_PLAN_1813_1880_RECOVERED.md, Phase E, read full verbatim, item confirmed): Preserve rule versions and the provenance of decisions made under them.
- Cross-cutting: pipeline event→observation→record→evidence→admissibility→recognition→rights→authorization→action→settlement not collapsed; five outcomes approved/denied/conditional/pending/referred preserved (1828/1850/1852 legs); four tests; one common institutional path (farmer/registry/bank/verifierInst/herd/herdClaim/canonicalEvidence/canonicalAppeal, plus auditorInst/ruleAuthority as the audit/amendment holders the matrix requires); honest PARTIAL/OPEN.
- Built: RuleArchive, AppendOnly, DecisionProvenanceResolves, archiveV1, archiveV2, rewrittenRulebookV1.
- Headline: canonical_archive_preservation; appendOnly_preserves (general)
- Witness (Test A): witness_1848: composed 1828 decision provenance resolves in archiveV2; admissibility under preserved V1 unchanged after V2 exists
- NEGATIVE (Test B, same model, one named hypothesis dropped): rewrite_breaks_provenance_NEGATIVE (immutability dropped: same-version rewrite is not append-only, original rulebook unarchived, canonical evidence flips admissible to inadmissible under same version number)
- Composition (Test C, exact module/theorem): 1815 rulebookV1/rulebookV2/admissibility_rule_dependent; 1818 trace ruleVersion via 1828 modular_composition_canonical; 1825 witness_1825 grandfathering composed not copied. Salvage: grandfathering leg; revocation/expiry folded to 1849 prospectivity. 0 keep
- Hollow audit (Test D): headline conclusions are computed from the assignment list / archive / governance on the common path or compose named earlier theorems in proof terms; no conclusion is a supplied hypothesis, structure field or unfolded definition alone — the NEGATIVE in each stage exhibits the same objects failing when the named leg is dropped, so the legs are load-bearing.
- Remaining gaps: Storage integrity/signing and who may append supplied or 1849; archive is a list model.

## Semantic specification

1. Phenomenon: Preserve rule versions and the provenance of decisions made under them. Title checked against content: module contains exactly the objects/results above, no downstream phase material.
2. Ontologies and relation: InstitutionalAccessControl Phase A/B/D/E ontology, `UNVERSIONED — registry debt` (seed entry needed: institutional recognition/evidence/gate/classification/appeal/authority ontology; no registry identifier invented). Relation: composition (earlier theorems applied inside this stage, named in field 11).
3. Context: none specified — abstract model. No institutional validity beyond the model's own rules; no claim about any real jurisdiction, institution or period may be drawn.
4. Definitions: load-bearing definitions in Built above; operational-in-model procedures, constitutive inside the modelled rule system for status outcomes, stipulative as a model of real institutions; type inside model vs under adoption recorded separately. Inherited definitions cited to earlier stage notes, not reclassified. Name collisions: `Event` vs `EscPrimitives.Event` (Phase A bridge, no identification theorem); `Power`/`Controls` are Phase E objects, not identified with earlier repo compute-powers or control-rights objects (overlap audit).
5. Results inventory: (a) headline canonical_archive_preservation; appendOnly_preserves (general) PROVED-in-model; (b) witness theorem; (c) NEGATIVE boundary theorem. Stage PARTIAL.
6. Validity domain: Institutional: authority/verification/rule-version semantics in-model. Epistemic: decisions rest on admissible/projected evidence, not truth. Material: not established. Normative: legitimacy open. Non-collapse per entry.
7. ROIE layers: Institutional and epistemic legs; material/normative explicitly separate and not covered. Invariants satisfied by absence disclosed as absence, not passes.
8. Assumptions: matrix assignment, governance/controller relation, archive, standard and amendment identities supplied/stipulated as named; supplied outcomes never presented as derived; supplied-object legs keep stage PARTIAL. Missing derivations: Storage integrity/signing and who may append supplied or 1849; archive is a list model.
9. Witness: witness_1848: composed 1828 decision provenance resolves in archiveV2; admissibility under preserved V1 unchanged after V2 exists. Statement exhibits listed legs; proof term applies composition theorems in field 11. Single canonical actor/asset/event family by design (common-path requirement); household/sector heterogeneity not claimed for this institutional leg.
10. NEGATIVEs: (a) dropped-hypothesis — rewrite_breaks_provenance_NEGATIVE (immutability dropped: same-version rewrite is not append-only, original rulebook unarchived, canonical evidence flips admissible to inadmissible under same version number). Inert fields and translation loss recorded in fields 12/13 where they apply; no declared field silently inert.
11. Composition and imports: 1815 rulebookV1/rulebookV2/admissibility_rule_dependent; 1818 trace ruleVersion via 1828 modular_composition_canonical; 1825 witness_1825 grandfathering composed not copied. Salvage: grandfathering leg; revocation/expiry folded to 1849 prospectivity. 0 keep. Method: manual proof-term reading at build time (2026-12-19) plus scoped compile 0 errors / 0 warnings, qualified `#print axioms` only propext/Classical.choice/Quot.sound; import is only previous Phase E stage (linear chain; 1845 imports EndToEndAppealWitness1844 + ModularGateComposition1828).
12. Representational limitations: Storage integrity/signing and who may append supplied or 1849; archive is a list model. Excluded attributes borne by affected parties in any real adoption; this abstract model represents none of them.
13. Translation and loss audit: No new translation; relation to ESC base via Phase A admissibility/recognition legs only (1815 partial translation, debt recorded). No ledger entry claimed.
14. Revision procedure (in-model): appeal route in every Stage 1818 trace, meaningful review/reversal Phase D (1837-1844); rule amendment procedure Stage 1849, legitimacy OPEN.
15. Revision procedure (research): definitions revisable by programme owner under ROIE Sections 7.2/9.7/11 with downstream re-audit of importing stages and four tests re-run; decision record: Phase E rebuild follows recovered governing plan over superseded index drafts (remap 0 keep); reversal criterion is governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require an adopting institution's actual authority assignments, governance/control records and rule archives showing the named separations; revision trigger is evidence a stage distinction cannot represent a real authority state. No falsifier invented for in-model results.
18. Changed statements: programme-level restatement — superseded index-based stage 1848 topic replaced by recovered-plan Phase E objective (governing plan + REMAP_1837_1852.md); label PARTIAL retained, no upgrade. Baseline 2026-12-19.
