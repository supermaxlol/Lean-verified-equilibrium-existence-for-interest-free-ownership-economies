# Stage 1897 — HolderProofOfPossession1897

Module: `HolderProofOfPossession1897.lean` (rebuild1897-1904, Wave III). Label: **PARTIAL**
(conditional crypto; in-model legs proved, gaps in fields 5/8/12). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged. No repo
edit, push, merge or publish. Superseded index drafts untouched; salvage
0 keep as-is. Plan read full verbatim (FULL_PLAN_1881_1960_RECOVERED.md
Wave III table + Theorem A + tests table): item confirmed against task steer.

## Plan spec vs built

- Plan: Prove control of an issued credential without revealing unnecessary secrets.
- Cross-cutting: four tests plus privacy/replay/revocation tests; one
  canonical credential/context/snapshot family across 1897-1904; honest
  PARTIAL conditional crypto (abstract tag interface, not a concrete
  scheme); proof validity never presented as claim truth or admission.
- Built: Credential/Attr/lookupAttr canonical wave model; publicKeyOf; PossessionProof (credId, nonce, responseTag, no secret/attribute field); makePossession; verifyPossession.
- Headline: holderProofOfPossession1897_PARTIAL; possession_completeness (all cred/secret/nonce)
- Witness (Test A): witness_1897: witnessCred (age20, govId/address/birthDate private), secret 42, nonce 12345 accepted
- NEGATIVE (Test B, same model, named hypothesis dropped): possession_drop_NEGATIVE: wrong secret 43, stale nonce, other credential id all rejected
- Composition (Test C, exact module/theorem): 1897 imports CredentialFoundationCapstone1888 and CryptographicAssumptionRegistry1896; credential bridge CredentialBridge1897 to 1884 InstitutionalAccessControl.Credential (preserved id/issuer/holder/schema-id; lost holderKey/attrs and claim/schema detail/attestation/times), composing credentialFoundationCapstone1888_PARTIAL and cryptographicAssumptionRegistry1896_PARTIAL; witnessCred does not bridge, bridgeCred1897 does; Phase A 1814/1815 evidence, Phase B 1824/1827/1825 audited, none defines credential/possession; superseded EligibilityVersion1897 0 keep.
- Hollow audit (Test D): possession_not_supplied_hollow: same cred/nonce flips on secret used. No conclusion is a supplied
  hypothesis, structure field or unfolded definition alone.
- Privacy/replay/revocation test: possession_privacy_view_not_determining: secrets 42 and 42+tagModulus identical key+proof.
- Remaining gaps: Real signature/ZK instantiation of tag interface (registered assumed/open at 1896, discharges nothing). Wave I/II bridging done 2026-12-19: credential bridge CredentialBridge1897 to 1884 InstitutionalAccessControl.Credential (preserved id/issuer/holder/schema-id; lost holderKey/attrs and claim/schema detail/attestation/times), composing credentialFoundationCapstone1888_PARTIAL and cryptographicAssumptionRegistry1896_PARTIAL; witnessCred does not bridge, bridgeCred1897 does.

## Semantic specification

1. Phenomenon: Prove control of an issued credential without revealing unnecessary secrets. Title checked against content: module contains
   exactly the objects/results above.
2. Ontologies and relation: PrivateEligibility Wave III ontology
   (credential, holder, issuer entry, predicate/range, context, status
   snapshot), `UNVERSIONED — registry debt` (no registry identifier
   invented). Relation: composition within the wave (field 11); Waves I-II ontologies imported at 1897 (both capstones) and bridged by explicit bridge predicates (1897/1901/1902/1903, composed 1904), not identified; Phase A-B audited in the overlap audit.
3. Context: none specified — abstract model. No claim about any real
   person, issuer, institution or deployed system may be drawn.
4. Definitions: load-bearing definitions in Built above;
   operational-in-model, stipulative as a model of real credentials.
   Tag arithmetic is an abstract interface, explicitly not a
   cryptographic construction. Name collisions: `Credential` (1897 vs 1884), `IssuerEntry` (1901 vs 1883) and `ProofContext` (1902 vs 1895) are duplicate unqualified names in namespace PrivateEligibility, bridged explicitly, never identified; `Predicate` is a Wave III name, not a Phase A/B gate type.
5. Results inventory: (a) headline holderProofOfPossession1897_PARTIAL; possession_completeness (all cred/secret/nonce) PROVED-in-model,
   conditional on the tag interface; (b) witness; (c) NEGATIVE
   boundary; (d) hollow theorem; (e) privacy/replay/revocation test.
   Stage PARTIAL.
6. Validity domain: Institutional: issuer authority scope and rule
   version in-model. Epistemic: proof establishes relation over
   recorded attributes, not observation truth. Material: not
   established (attributes are model values). Normative: legitimacy of
   demanding the proof OPEN (Wave IV/IX). Non-collapse per entry.
7. ROIE layers: institutional and epistemic legs; material/normative
   explicitly separate and not covered.
8. Assumptions: tag interface stands for a real signature/ZK scheme;
   registry entry, context and snapshot supplied as named inputs, never
   presented as derived; stage stays PARTIAL. Missing derivations:
   Real signature/ZK instantiation of tag interface (registered assumed/open at 1896, discharges nothing). Wave I/II bridging done 2026-12-19: credential bridge CredentialBridge1897 to 1884 InstitutionalAccessControl.Credential (preserved id/issuer/holder/schema-id; lost holderKey/attrs and claim/schema detail/attestation/times), composing credentialFoundationCapstone1888_PARTIAL and cryptographicAssumptionRegistry1896_PARTIAL; witnessCred does not bridge, bridgeCred1897 does.
9. Witness: witness_1897: witnessCred (age20, govId/address/birthDate private), secret 42, nonce 12345 accepted. Single canonical credential family by design
   (common-path requirement); heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — possession_drop_NEGATIVE: wrong secret 43, stale nonce, other credential id all rejected. No declared field
    silently inert; every context/scope/bound field is shown
    load-bearing or its residue stated.
11. Composition and imports: 1897 imports CredentialFoundationCapstone1888 and CryptographicAssumptionRegistry1896; credential bridge CredentialBridge1897 to 1884 InstitutionalAccessControl.Credential (preserved id/issuer/holder/schema-id; lost holderKey/attrs and claim/schema detail/attestation/times), composing credentialFoundationCapstone1888_PARTIAL and cryptographicAssumptionRegistry1896_PARTIAL; witnessCred does not bridge, bridgeCred1897 does; Phase A 1814/1815 evidence, Phase B 1824/1827/1825 audited, none defines credential/possession; superseded EligibilityVersion1897 0 keep. Method: manual proof-term reading
    plus scoped compile 0 errors / 0 warnings under shared lock,
    qualified `#print axioms` only propext/Classical.choice/Quot.sound
    (or none); linear Wave III chain 1897->1904 over 1897 imports of CredentialFoundationCapstone1888 and CryptographicAssumptionRegistry1896. Bridge: credential bridge CredentialBridge1897 to 1884 InstitutionalAccessControl.Credential (preserved id/issuer/holder/schema-id; lost holderKey/attrs and claim/schema detail/attestation/times), composing credentialFoundationCapstone1888_PARTIAL and cryptographicAssumptionRegistry1896_PARTIAL; witnessCred does not bridge, bridgeCred1897 does.
12. Representational limitations: Real signature/ZK instantiation of tag interface (registered assumed/open at 1896, discharges nothing). Wave I/II bridging done 2026-12-19: credential bridge CredentialBridge1897 to 1884 InstitutionalAccessControl.Credential (preserved id/issuer/holder/schema-id; lost holderKey/attrs and claim/schema detail/attestation/times), composing credentialFoundationCapstone1888_PARTIAL and cryptographicAssumptionRegistry1896_PARTIAL; witnessCred does not bridge, bridgeCred1897 does. Excluded attributes borne by
    affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: attribute values are Nat model units
    with no exchange rate to real ages/incomes; tag values carry no
    security parameter. Wave I/II bridge loss: credential bridge CredentialBridge1897 to 1884 InstitutionalAccessControl.Credential (preserved id/issuer/holder/schema-id; lost holderKey/attrs and claim/schema detail/attestation/times), composing credentialFoundationCapstone1888_PARTIAL and cryptographicAssumptionRegistry1896_PARTIAL; witnessCred does not bridge, bridgeCred1897 does.
    No ledger entry claimed.
14. Revision procedure (in-model): rule-version change rejects old
    proofs (1902); issuer scope and snapshot epoch revisable only
    outside this stage; appeal/correction is Wave IV.
15. Revision procedure (research): definitions revisable by programme
    owner under ROIE Sections 7.2/9.7/11 with downstream re-audit and
    four tests re-run; decision record: Wave III rebuild follows
    recovered governing plan over superseded index drafts (0 keep);
    reversal criterion is governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require a
    concrete scheme's assumption registry, error bounds and measured
    prover/verifier costs showing the named distinctions; revision
    trigger is evidence a stage distinction cannot represent a real
    presentation state. No falsifier invented for in-model results.
18. Changed statements: programme-level restatement — superseded
    index-based stage 1897 topic replaced by recovered-plan Wave III
    objective; label PARTIAL retained, no upgrade. Wave III to Wave I/II rewire 2026-12-19: fields 2/4/11/13 updated. Baseline 2026-12-19.
