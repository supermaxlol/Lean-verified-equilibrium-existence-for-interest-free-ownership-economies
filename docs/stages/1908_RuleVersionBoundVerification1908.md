# Stage 1908 — RuleVersionBoundVerification1908

Module: `RuleVersionBoundVerification1908.lean` (rebuild1905-1912, Wave IV). Label: **PARTIAL**
(conditional; in-model legs proved, gaps in fields 5/8/12). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged. No repo
edit, push, merge or publish. Superseded index drafts untouched; salvage
0 keep as-is. Plan read full verbatim (FULL_PLAN_1881_1960_RECOVERED.md
Wave IV table, five outcomes, Theorem B, tests table): item confirmed
against task steer.

## Plan spec vs built

- Plan: Verify against the exact applicable rule version.
- Cross-cutting: four tests plus privacy/replay/correlation-facing tests;
  one canonical request/context/credential/receipt path across 1905-1912
  joined to the 1813-1880 gate path and 1897-1904 proof path; honest
  PARTIAL conditional (abstract tag interface, not a concrete scheme);
  proof validity never presented as claim truth, admission, or rule
  legitimacy.
- Built: exactVersionCheck (request = context = gate rulebook version, no ordering/grandfathering/default).
- Headline: ruleVersionBoundVerification1908_PARTIAL
- Witness (Test A): witness_1908: canonical verifies at exact version 1; decision provenance resolves in archiveV2 (1848)
- NEGATIVE (Test B, same model, named hypothesis dropped): rule_version_mismatch_NEGATIVE: valid version-3 Wave III proof rejected at version-1 gate; version-2 request/context rejected; classification differs by version (1825)
- Composition (Test C, exact module/theorem): 1906 canonicalGateContext; 1904 witness_1904; 1848 canonical_archive_preservation/DecisionProvenanceResolves; 1825 versioned_classification_differs/classifyVersioned; 1815 rulebookV1/rulebookV2. No superseded draft, 0 keep.
- Hollow audit (Test D): rule_version_not_supplied_hollow: context-version flip flips check, proof object untouched. No conclusion is a supplied
  hypothesis, structure field or unfolded definition alone.
- Privacy test: rule_version_privacy_not_determining: ages 20/35 identical view, disclosed=[], version leg inspects versions only.
- Remaining gaps: which version is legitimately applicable and transition-policy adoption are governance questions (Phase E/J).

## Semantic specification

1. Phenomenon: Verify against the exact applicable rule version. Title checked against content: module contains
   exactly the objects/results above.
2. Ontologies and relation: PrivacyGate Wave IV ontology joining
   PrivateEligibility (1897-1904) and InstitutionalAccessControl
   (1813-1880) objects by import, `UNVERSIONED — registry debt` (no
   registry identifier invented). Relation: composition on one canonical
   path (field 11); ontologies bridged by named theorems, not identified.
3. Context: none specified — abstract model. No claim about any real
   person, issuer, institution or deployed system may be drawn.
4. Definitions: load-bearing definitions in Built above;
   operational-in-model, stipulative as a model of real gates/proofs.
   Tag arithmetic is an abstract interface, explicitly not a
   cryptographic construction. Name collisions: `ProofRequest`,
   `DecisionReceipt`, `ProofDecisionAppeal` are new Wave IV names in
   namespace PrivacyGate; `GateOutcome`, `Purpose`, `AppealGround` are
   imported 1813-1880 names, `Predicate`, `Credential`, `ProofContext`
   imported 1897-1904 names, none redefined.
5. Results inventory: (a) headline ruleVersionBoundVerification1908_PARTIAL PROVED-in-model,
   conditional on the tag interface and supplied policy/governance
   inputs; (b) witness; (c) NEGATIVE boundary; (d) hollow theorem;
   (e) privacy test. Stage PARTIAL.
6. Validity domain: Institutional: gate, purpose, rule version, receipt
   and appeal legs in-model. Epistemic: proof establishes the relation
   over recorded attributes, not observation truth. Material: not
   established (attributes are model values). Normative: legitimacy of
   demanding the proof and of the underlying rule OPEN (Wave IX).
   Non-collapse per entry.
7. ROIE layers: institutional and epistemic legs; material/normative
   explicitly separate and not covered.
8. Assumptions: tag interface stands for a real signature/ZK scheme;
   policy conditions, governance structure, snapshot and registry entry
   supplied as named inputs, never presented as derived; stage stays
   PARTIAL. Missing derivations: which version is legitimately applicable and transition-policy adoption are governance questions (Phase E/J).
9. Witness: witness_1908: canonical verifies at exact version 1; decision provenance resolves in archiveV2 (1848). Single canonical path by design
   (common-path requirement); heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — rule_version_mismatch_NEGATIVE: valid version-3 Wave III proof rejected at version-1 gate; version-2 request/context rejected; classification differs by version (1825). No declared field
    silently inert; every request/context/policy/receipt field is shown
    load-bearing or its residue stated.
11. Composition and imports: 1906 canonicalGateContext; 1904 witness_1904; 1848 canonical_archive_preservation/DecisionProvenanceResolves; 1825 versioned_classification_differs/classifyVersioned; 1815 rulebookV1/rulebookV2. Method: manual proof-term reading
    plus scoped compile 0 errors / 0 warnings under shared lock,
    qualified `#print axioms` only propext/Classical.choice/Quot.sound
    (or none); linear Wave IV chain 1905->1912 with gate/proof imports.
12. Representational limitations: which version is legitimately applicable and transition-policy adoption are governance questions (Phase E/J). Excluded attributes borne by
    affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: attribute values are Nat model units
    with no exchange rate to real ages/incomes; tag values and purpose
    codes carry no security parameter. No ledger entry claimed.
14. Revision procedure (in-model): rule-version change pends old proofs
    for re-proof (1908/1909); request, receipt and appeal objects are
    revisable only outside this stage; correction path is 1911.
15. Revision procedure (research): definitions revisable by programme
    owner under ROIE Sections 7.2/9.7/11 with downstream re-audit and
    four tests re-run; decision record: Wave IV rebuild follows
    recovered governing plan over superseded index drafts (0 keep);
    reversal criterion is governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require a
    concrete scheme's assumption registry, error bounds, measured
    prover/verifier costs and cross-institution correlation tests
    showing the named distinctions; revision trigger is evidence a
    stage distinction cannot represent a real gate/proof state. No
    falsifier invented for in-model results.
18. Changed statements: programme-level restatement — superseded
    index-based stage 1908 topic replaced by recovered-plan Wave IV
    objective; label PARTIAL retained, no upgrade. Baseline 2026-12-19.
