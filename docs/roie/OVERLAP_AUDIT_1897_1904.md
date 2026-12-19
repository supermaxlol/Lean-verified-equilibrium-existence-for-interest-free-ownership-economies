# Overlap audit — Wave III rebuild 1897–1904

Governing plan read full verbatim: `FULL_PLAN_1881_1960_RECOVERED.md`
(Wave III table, age≥18 demonstration, Theorem A, tests table, status
vocabulary). Items confirmed against task steer: 1897
HolderProofOfPossession; 1898 SelectiveDisclosure permitted attributes
only; 1899 PredicateEligibilityProof Boolean private; 1900
RangeAndThresholdProof income/balance/age/asset exact hidden; 1901
CredentialSignatureProof issuer authenticity in relation; 1902
ContextBindingAndAntiReplay verifier/purpose/rule/nonce; 1903
PrivacyPreservingRevocation status without issuer presentation
exposure; 1904 PrivateEligibilityCapstone age≥18, no
birthday/id/address, Theorem A legs.

## Waves I–II bridges (rewire done 2026-12-19)

1897 imports `CredentialFoundationCapstone1888` and
`CryptographicAssumptionRegistry1896` (both capstones, whole I+II cone).
Bridge theorems, each with witness, same-model NEGATIVE dropping one
named hypothesis, composition applying the earlier theorem, hollow
audit and qualified `#print axioms`; duplicate names bridged, never
identified, no existing object redefined:
(a) 1897 `CredentialBridge1897`: PrivateEligibility.Credential ↔ 1884
InstitutionalAccessControl.Credential. Preserved id/issuer/holder/
schema-id; lost holderKey/attrs (III only) and claim/schema detail/
attestation/times (I only). Composes credentialFoundationCapstone1888_PARTIAL
and cryptographicAssumptionRegistry1896_PARTIAL.
(b) 1901 `IssuerEntryBridge1901` (+ `scopeEvidence1901`): ↔ 1883
IssuerEntry and 1887 trust policy. Preserved issuer and
asset→ownership, income/balance→financingCapacity scope; age/
qualification/govId/address/birthDate unmapped (none); lost key (III)
and window/delegation/multi-scope (I).
(c) 1903 `StatusValidityBridge1903`: StatusSnapshot/checkStatus ↔ 1886
ValidityWindow/CredentialValidAt. Preserved checked time and credential
identity; lost accumulator/other revoked ids and exact
issuance/expiry/suspension times; neither leg implies the other.
(d) 1902 `ProofContextBridge1902`: ↔ 1895 ProofContext/TaggedProof
(preserved verifier/purpose-code/rule-version/nonce; lost domainTag;
tag values not identified), and `tag_registry_bridge_1902` joining the
abstract tag interface to the 1896 registry
(cryptographicAssumptionRegistry1896_PARTIAL: valid, total 1/50,
assumed/open, discharges nothing).
Composed at 1904 `privateEligibility_bridge_composition_1904`.
Demonstration objects (witnessCred id7/issuer3/holder11/schema2,
witnessIssuerEntry issuer3/scope age, witnessContext 21/5/3/12345) do
not correspond to Wave I/II canonical objects and are proved not to
bridge; corresponding bridge objects (bridgeCred1897,
bridgeIssuerEntry1901, bridgeContext1902) do. Labels stay PARTIAL.

## Phase A–B exact audit

- Phase A 1814 `EvidenceProvenance1814.EvidenceRecord` /
  `ProvenanceSound` / `verified_intact_not_truth`, 1815
  `EvidenceAdmissibility1815.Admissible`: evidence provenance and
  admissibility, not credential possession/signature relations. The
  authenticity≠truth distinction is restated for credentials at 1901
  and formalised at 1904 (`accepted_does_not_establish_real_age`), not
  duplicated as a theorem.
- Phase A 1816 recognition state machine, 1818 gate core; Phase B
  1821 single-gate semantics, 1822 gate outcomes: institutional gate
  objects. Connecting a private proof to a gate decision is Wave IV
  1905–1912 by plan; not imported here, no second gate invented.
- Phase B 1824 `ContextualDataProjection1824.project` /
  `allowedFields`, 1827 `InstitutionalDataBoundary1827.CanAccess` /
  `data_boundary_no_cross_purpose`: institutional data projection and
  cross-purpose access, distinct from holder selective disclosure
  (1898) and presentation context binding (1902).
- Phase B 1825 `RuleVersionedThresholds1825.ThresholdCriteria` /
  `criteriaFor`: classification of supplied values under rule
  versions, distinct from private predicate/range proofs (1899/1900)
  and from proof rule-version binding (1902).

Verdict: no exact duplicate definition or theorem (duplicate
unqualified names Credential/IssuerEntry/ProofContext bridged, not
identified); composition inside the wave is exact (1904 composes
1897–1903 named checks and the four I/II bridges); Phase A–B gate
composition remains owed to Wave IV, recorded OPEN, not silently
assumed.

## Superseded index drafts: 0 keep as-is

- 1897 `EligibilityVersion1897`, 1898 `ThresholdEligibility1898`,
  1899 `LiveEligibility1899`, 1900 `EligibilityConjunction1900`
  (batch1893-1900): index topics, not the recovered Wave III
  objectives. 0 keep as-is; untouched.
- 1901–1904: batch1901-1908 held oleans only, no sources. 0 keep.

## Labels and counts

All eight stages PARTIAL conditional crypto: legs proved against an
abstract tag interface; concrete proof system, assumption registry,
error bounds, snapshot distribution and metadata correlation OPEN.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Draft only: no repo edit, push, merge or publish.
