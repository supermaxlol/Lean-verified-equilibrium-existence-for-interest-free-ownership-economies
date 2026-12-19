# Stage 1887 — IssuerTrustPolicy1887

Module: `IssuerTrustPolicy1887.lean` (rebuild1881-1888, Wave I). Label: **PARTIAL**
(in-model legs proved; PROVED-CONDITIONAL on supplied objects named in
field 8; gaps in fields 5/8/12). Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. No repo edit, push, merge
or publish. Superseded index drafts untouched; salvage 0 keep as-is
(audited in OVERLAP_AUDIT_1881_1888.md).
Plan read full verbatim (FULL_PLAN_1881_1960_RECOVERED.md, Wave I
1881-1888 plus Sections 1-2, 6-7): item confirmed against task steer.

## Plan spec vs built

- Plan: Define which issuer is accepted for which claim and purpose.
- Cross-cutting: authenticity, authority, provenance and truth kept
  separate throughout Wave I; one common farmer/herd/evidence/gate
  path composed from the exact 1813-1880 rebuild (1881 imports the
  1880 capstone); four tests; plan test table (Section 6) mapped in
  the overlap audit — replay/privacy/correlation/collusion/resource
  rows are OPEN/N-A for Wave I, not claimed.
- Built: TrustPolicy (verifier, accepted issuer/scope/purpose triples, ruleVersion), canonicalTrustPolicy (bank accepts registry ownership for lending/recognition, ruleV1), TrustedIssuer, AcceptedForUse (issuance+validity+trust+rule version)
- Headline: issuerTrustPolicy1887_PARTIAL
- Witness (Test A): witness_1887: accepted for lending + provenance bound + 1827 data boundary (no health access, herdOwnership allowed)
- NEGATIVE (Test B, same model, named hypothesis dropped): purpose_leak_NEGATIVE (purpose leg dropped: lending acceptance passes for health care; 1827 boundary composed)
- Composition (Test C, exact module/theorem): 1883-1886 headlines; 1824 Purpose reused; 1827 data_boundary_no_cross_purpose; 1815 rule versions
- Hollow audit (Test D): acceptance_not_a_field_hollow: accepted lending/10/V1, rejected healthCare/51/V2; truth separate leg No conclusion is a supplied
  hypothesis, structure field or unfolded definition alone.
- Remaining gaps: Policy/purpose legitimacy, minimum disclosure, appeal OPEN (Waves IV/IX)

## Semantic specification

1. Phenomenon: Define which issuer is accepted for which claim and purpose. Title checked against content: module contains
   exactly the objects/results above.
2. Ontologies and relation: InstitutionalAccessControl 1813-1880
   ontology (Actor/Institution/Asset/Event/Claim/EvidenceRecord/
   RuleVersion/Purpose/AuthorityMatrix) plus Wave I claim/schema/
   registry/credential objects, `UNVERSIONED — registry debt` (no
   registry identifier invented). Relation: composition (earlier
   theorems applied, named in field 11); bridges stated, not
   identifications.
3. Context: none specified — abstract model. No claim about any real
   person, issuer, jurisdiction or period may be drawn.
4. Definitions: load-bearing definitions in Built above;
   operational-in-model, stipulative as a model of real credentials.
   Inherited definitions cited to earlier stage notes. Name
   collisions: `Credential`/`Attestation` new Wave I, not the
   superseded index-draft types (different namespace/fields, dropped);
   `Purpose` is Stage 1824's, reused; evidence scope is Stage 1814's
   `EvidenceScope`, reused as claim class.
5. Results inventory: (a) headline issuerTrustPolicy1887_PARTIAL PROVED-in-model,
   PROVED-CONDITIONAL on field-8 supplied objects; (b) witness;
   (c) NEGATIVE boundary; (d) hollow theorem. Stage PARTIAL; no
   PROVED/IMPLEMENTED-TESTED/FORMALLY-LINKED label claimed.
6. Validity domain: Institutional: registry/policy/gate semantics
   in-model. Epistemic: attestation/provenance legs rest on supplied
   records, not truth. Material: not established (truth leg is
   Stage 1819 `ClaimTrue` over a supplied world). Normative:
   legitimacy of registry, schema and policy OPEN, not settled by
   acceptance. Non-collapse per entry; authenticity ≠ authority ≠
   provenance ≠ truth.
7. ROIE layers: institutional and epistemic legs; material/normative
   explicitly separate and not covered.
8. Assumptions: canonical registry, schema, trust policy, source
   history and the supplied signature-check Boolean are stipulated
   inputs, never presented as derived or cryptographically proved;
   stage stays PARTIAL. Missing derivations: Policy/purpose legitimacy, minimum disclosure, appeal OPEN (Waves IV/IX)
9. Witness: witness_1887: accepted for lending + provenance bound + 1827 data boundary (no health access, herdOwnership allowed). Single canonical actor/asset/event family by
   design (common-path requirement); heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — purpose_leak_NEGATIVE (purpose leg dropped: lending acceptance passes for health care; 1827 boundary composed). No declared field
    silently inert; `signatureValid` is an explicit supplied leg
    whose non-derivation is disclosed, not hidden.
11. Composition and imports: 1883-1886 headlines; 1824 Purpose reused; 1827 data_boundary_no_cross_purpose; 1815 rule versions. Method: manual proof-term
    reading plus scoped compile 0 errors / 0 warnings under shared
    lock (see compile logs), qualified `#print axioms` only
    propext/Classical.choice/Quot.sound (or none); linear Wave I
    chain 1881→1888, 1881 importing the 1880 capstone.
12. Representational limitations: Policy/purpose legitimacy, minimum disclosure, appeal OPEN (Waves IV/IX) Excluded attributes borne
    by affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: `MatchesPhaseAClaim` bridge loses
    event/assertedAt asymmetry (stated in 1881); `EvidenceScope` as
    claim class and `Purpose` reuse are exact, no loss; signature
    Boolean abstracts away all cryptography (loss disclosed, Wave II
    must replace it). No ledger entry claimed.
14. Revision procedure (in-model): appeal route Phase D (1837-1844);
    rule amendment Stage 1849/1872; registry/policy revision is
    outside this stage's dynamics, legitimacy OPEN.
15. Revision procedure (research): definitions revisable by
    programme owner under ROIE Sections 7.2/9.7/11 with downstream
    re-audit and four tests re-run; decision record: Wave I rebuild
    follows recovered governing plan over superseded index drafts
    (0 keep); reversal criterion is governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require
    an adopting system's actual issuers, schemas, registries,
    policies and source histories showing the named distinctions;
    revision trigger is evidence a stage distinction cannot
    represent a real credential mechanism state. No falsifier
    invented for in-model results.
18. Changed statements: programme-level restatement — superseded
    index-based stage 1887 topic replaced by recovered-plan Wave I
    objective; label PARTIAL retained, no upgrade. Baseline 2026-12-19.
