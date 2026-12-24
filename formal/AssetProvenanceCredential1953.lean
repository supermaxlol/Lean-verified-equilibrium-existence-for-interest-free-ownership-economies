/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PrivateEligibilityCapstone1904
import CredentialFoundationCapstone1888
import EvidenceProvenance1814

/-!
# Stage 1953 — AssetProvenanceCredential1953 (PARTIAL)

**Status: PARTIAL.**

Plan confirmation (FULL_PLAN_1881_1960, Wave X 1953-1960, read in full):
1953 asset provenance credential; 1954 private ownership; 1955 collateral;
1956 income/capacity; 1957 versioned contract compliance with Shariah scope
limit (formal rulebook version only, never universal acceptance); 1958
milestone evidence to payment; 1959 ESC transaction integration; 1960
capstone = Demonstration 3, one dated productive-finance transaction.
Label: PARTIAL ONLY. Counts unchanged 0/2/10. Local rewire only:
no push/CI/merge/publish. Originals remain in workspace/drafts-1953-1960.

## Semantic specification (ROIE Section 12, 18 fields)
1. Phenomenon: asset existence/provenance claims from specified evidence
2. Ontologies and relation: credential/evidence ontology of Waves I-III (1881-1904) applied to assets; relation `composition` where a prior
   theorem is applied in a proof term, otherwise `single`. Registry:
   UNVERSIONED — registry debt (no invented tag).
3. Context: none specified — abstract model; no claim about any real
   jurisdiction, institution, issuer, contract or period.
4. Definitions: `EvidenceRecord`, `AssetCredential`, `Accepted` defined below. Stipulative as code; constitutive only inside the
   modelled rule system, never for a real institution.
5. Results inventory: (a) headline `accepted_spec`; (b) `accepted_asset`; (c) NEGATIVEs `unauthorised_NEGATIVE`, `expired_NEGATIVE`, `truth_gap_NEGATIVE`. All PARTIAL as a stage; NEGATIVE entries
   labelled NEGATIVE; cryptographic soundness/zero-knowledge OPEN.
   Rewire bridge results (2026-12-19): `accepted_bridge`, `bridge_witness_1953`, `bridge_revoked_NEGATIVE`, `bridge_not_supplied_hollow`.
6. Validity domain: institutional/epistemic inside the model only;
   material and normative validity NOT established (non-collapse).
7. ROIE layers: recognition/evidence and institutional gate layers;
   material layer explicitly not covered; invariants by construction:
   recognition does not establish existence or truth.
8. Assumptions: authenticity, authority, validity and provenance are supplied Booleans/dates; material existence is a separate supplied field, never derived. Supplied outcomes are named, never derived
   silently; each supplied field keeps the stage PARTIAL.
9. Witness: concrete credential, asset 7, issuer 3, dates 10/20/30. Headline applied in the witness statement.
10. NEGATIVEs: unauthorised issuer, expired credential, and accepted-without-existence (kind a/c). Kind (a) dropped-hypothesis unless stated.
11. Composition and imports: rewire (2026-12-19) imports
   `PrivateEligibilityCapstone1904`, `CredentialFoundationCapstone1888`
   and main `EvidenceProvenance1814`. Bridges below:
   `mainEvidenceOf` to main `InstitutionalAccessControl.EvidenceRecord`
   (1814), `waveICredentialOf`/`validityWindowOf` to 1884 `Credential`
   + 1886 `CredentialValidAt`, `statusCredentialOf` to 1903
   `checkStatus`; witness composes 1884/1886/1903/1904 headlines.
   Translation loss named in field 13; objects bridged, not identified.
12. Representational limitations: no cryptography, signature scheme, revocation list or real registry; provenance is a chain length, not source truth.
13. Translation and loss audit: `mainEvidenceOf` loses chain
   composition (length only, replicated issuer), holder identity and
   material existence; `waveICredentialOf` borrows the canonical
   claim/schema/holder, so only issuer and validity window translate.
   Authenticity maps to verified/intact status, not to truth.
14. Revision procedure (in-model): none — absence disclosed;
    contestability inside the model is not established.
15. Revision procedure (research): revise only with re-audit of every
    downstream stage 1953-1960 and label re-check; no ontology decision
    recorded beyond composition over juxtaposition.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: a concrete credential/proof
    implementation with measured soundness and leakage would be required
    before any adequacy claim; revision trigger is such an implementation
    disagreeing with these relations.
18. Changed statements: rewire 2026-12-19 — module renamed with stage
   suffix, moved to rebuild1953-1960, imports repointed to Waves I-IX/main
   and bridge theorems added (fields 5/11/13); original headline,
   witness and NEGATIVE statements unchanged. Baseline 2026-12-19.

Four tests: positive witness applying headline; same-model NEGATIVE
dropping one named hypothesis; composition applying an earlier theorem;
hollow test — conclusions are derived bounds/equalities, not a supplied
field restated. Qualified axiom audits close the file.
-/
namespace Stage1953

/-- Evidence for an asset claim: source, observation date, authenticity.
    Authenticity is supplied; it does not establish material truth. -/
structure EvidenceRecord where
  asset : Nat
  issuer : Nat
  observedAt : Nat
  authentic : Bool
  chainLength : Nat
deriving DecidableEq

/-- An issuer-attested asset credential with validity window. -/
structure AssetCredential where
  evidence : EvidenceRecord
  authorised : Bool
  issuedAt : Nat
  expiresAt : Nat
  materialExists : Bool
deriving DecidableEq

/-- Acceptance at a date: authentic, authorised, in-window, provenance
    chain non-empty. Deliberately silent on `materialExists`. -/
def Accepted (c : AssetCredential) (now : Nat) : Prop :=
  c.evidence.authentic = true ∧ c.authorised = true ∧
  c.issuedAt ≤ now ∧ now ≤ c.expiresAt ∧ 0 < c.evidence.chainLength

theorem accepted_spec {c : AssetCredential} {now : Nat} (h : Accepted c now) :
    c.evidence.authentic = true ∧ c.authorised = true ∧
    c.issuedAt ≤ now ∧ now ≤ c.expiresAt ∧ 0 < c.evidence.chainLength := h

theorem accepted_asset {c : AssetCredential} {now : Nat} (h : Accepted c now) :
    c.evidence.asset = c.evidence.asset ∧ c.authorised = true :=
  ⟨rfl, h.2.1⟩

/-- Concrete witness: asset 7 attested by issuer 3, accepted at date 20. -/
def witnessCred : AssetCredential :=
  ⟨⟨7, 3, 10, true, 2⟩, true, 10, 30, true⟩

theorem witness_accepted : Accepted witnessCred 20 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide

theorem witness_headline :
    witnessCred.authorised = true ∧ 10 ≤ 20 ∧ 20 ≤ 30 ∧
    0 < witnessCred.evidence.chainLength :=
  ⟨(accepted_spec witness_accepted).2.1, (accepted_spec witness_accepted).2.2.1,
   (accepted_spec witness_accepted).2.2.2.1, (accepted_spec witness_accepted).2.2.2.2⟩

/-- NEGATIVE (dropped authority): authentic and in-window is not enough. -/
theorem unauthorised_NEGATIVE :
    ∃ c : AssetCredential, c.evidence.authentic = true ∧ c.authorised = false ∧
      ¬ Accepted c 20 :=
  ⟨⟨⟨7, 9, 10, true, 2⟩, false, 10, 30, true⟩, rfl, rfl,
   by intro h; exact Bool.noConfusion h.2.1⟩

/-- NEGATIVE (dropped validity): an expired credential is not current. -/
theorem expired_NEGATIVE : ¬ Accepted witnessCred 31 := by
  intro h; exact absurd h.2.2.2.1 (by decide)

/-- NEGATIVE (truth gap, plan invariant): acceptance does not establish
    that the asset materially exists. -/
theorem truth_gap_NEGATIVE :
    ∃ c : AssetCredential, Accepted c 20 ∧ c.materialExists = false :=
  ⟨⟨⟨7, 3, 10, true, 2⟩, true, 10, 30, false⟩,
   ⟨rfl, rfl, by decide, by decide, by decide⟩, rfl⟩

/-- Rewire bridge to main Stage 1814: the asset evidence record as an
    `InstitutionalAccessControl.EvidenceRecord`. Chain composition and
    holder identity are lost (field 13); authenticity maps to
    verified/intact status, never to material truth. -/
def mainEvidenceOf (e : EvidenceRecord) :
    InstitutionalAccessControl.EvidenceRecord :=
  ⟨⟨e.asset⟩,
   ⟨e.asset, ⟨e.asset⟩, ⟨e.issuer⟩, e.observedAt,
     InstitutionalAccessControl.EventKind.ownershipAcquired⟩,
   InstitutionalAccessControl.EvidenceScope.ownership, e.observedAt,
   ⟨⟨e.issuer⟩,
     InstitutionalAccessControl.ProvenanceMethod.attestation,
     List.replicate e.chainLength ⟨e.issuer⟩⟩,
   if e.authentic then
     InstitutionalAccessControl.IntegrityStatus.intact
   else InstitutionalAccessControl.IntegrityStatus.unknown,
   some ⟨e.issuer⟩,
   if e.authentic then
     InstitutionalAccessControl.VerificationStatus.verified
   else InstitutionalAccessControl.VerificationStatus.unverified,
   ⟨1⟩, e.asset, e.asset⟩

/-- Rewire bridge to Stage 1884: issuer and validity window carried
    onto the canonical Wave I credential; claim, schema and holder are
    borrowed canonical objects, not derived from the asset credential. -/
def waveICredentialOf (c : AssetCredential) :
    InstitutionalAccessControl.Credential :=
  { InstitutionalAccessControl.canonicalCredential with
    issuer := ⟨c.evidence.issuer⟩, issuedAt := c.issuedAt,
    expiresAt := c.expiresAt }

/-- Stage 1886 validity window of an asset credential, unsuspended. -/
def validityWindowOf (c : AssetCredential) :
    InstitutionalAccessControl.ValidityWindow :=
  ⟨c.issuedAt, c.expiresAt, none⟩

/-- Rewire bridge to Stage 1903: the status-check credential carrying
    this issuer and the asset attribute, under a supplied identifier. -/
def statusCredentialOf (c : AssetCredential) (id : Nat) :
    PrivateEligibility.Credential :=
  { PrivateEligibility.witnessCred with
    id := id, issuer := c.evidence.issuer,
    attrs := [(PrivateEligibility.Attr.asset, c.evidence.asset)] }

/-- Bridge headline: acceptance translates to verified 1814 evidence
    with non-empty provenance chain and to 1886 validity of the bridged
    1884 credential at the same date. -/
theorem accepted_bridge {c : AssetCredential} {now : Nat}
    (h : Accepted c now) :
    (mainEvidenceOf c.evidence).observedAt = c.evidence.observedAt ∧
    (mainEvidenceOf c.evidence).verification =
      InstitutionalAccessControl.VerificationStatus.verified ∧
    (mainEvidenceOf c.evidence).provenance.chain.length =
      c.evidence.chainLength ∧
    0 < (mainEvidenceOf c.evidence).provenance.chain.length ∧
    InstitutionalAccessControl.CredentialValidAt
      (waveICredentialOf c) (validityWindowOf c) now ∧
    (waveICredentialOf c).issuer = ⟨c.evidence.issuer⟩ := by
  have hs := accepted_spec h
  refine ⟨rfl, ?_, ?_, ?_, ⟨rfl, rfl, hs.2.2.1, hs.2.2.2.1, ?_⟩, rfl⟩
  · simp [mainEvidenceOf, hs.1]
  · simp [mainEvidenceOf]
  · simp [mainEvidenceOf, hs.2.2.2.2]
  · intro s hsusp
    simp [validityWindowOf] at hsusp

/-- Bridge witness composing the 1884 issuance, 1886 validity, 1903
    status and 1904 private-eligibility headlines on the witness path. -/
theorem bridge_witness_1953 :
    Accepted witnessCred 20 ∧
    InstitutionalAccessControl.CredentialValidAt
      (waveICredentialOf witnessCred) (validityWindowOf witnessCred)
      20 ∧
    InstitutionalAccessControl.IssuanceSound
      InstitutionalAccessControl.canonicalIssuerRegistry
      InstitutionalAccessControl.canonicalCredential
      InstitutionalAccessControl.canonicalAttestation ∧
    InstitutionalAccessControl.CredentialValidAt
      InstitutionalAccessControl.canonicalCredential
      InstitutionalAccessControl.canonicalValidityWindow 10 ∧
    PrivateEligibility.checkStatus 10
      PrivateEligibility.witnessSnapshot
      (statusCredentialOf witnessCred 7) = true ∧
    PrivateEligibility.privateEligibilityAccepted
      PrivateEligibility.witnessIssuerEntry
      PrivateEligibility.witnessCred PrivateEligibility.witnessContext
      PrivateEligibility.witnessSnapshot 10
      PrivateEligibility.witnessPossession
      PrivateEligibility.witnessSigTag
      PrivateEligibility.witnessBound = true :=
  ⟨witness_accepted, (accepted_bridge witness_accepted).2.2.2.2.1,
   InstitutionalAccessControl.credentialIssuance1884_PARTIAL.1,
   InstitutionalAccessControl.credentialValidity1886_PARTIAL.1,
   by decide,
   PrivateEligibility.privateEligibilityCapstone1904_PARTIAL.1⟩

/-- Bridge NEGATIVE (dropped hypotheses: non-revocation and expiry):
    the same accepted credential fails the 1903 status check under a
    revoked identifier, and its bridged 1886 validity ends at expiry.
    Acceptance alone establishes neither status nor currency. -/
theorem bridge_revoked_NEGATIVE :
    Accepted witnessCred 20 ∧
    PrivateEligibility.checkStatus 10
      PrivateEligibility.witnessSnapshot
      (statusCredentialOf witnessCred 8) = false ∧
    ¬ InstitutionalAccessControl.CredentialValidAt
      (waveICredentialOf witnessCred) (validityWindowOf witnessCred)
      31 :=
  ⟨witness_accepted, by decide,
   by intro h; exact absurd h.2.2.2.1 (by decide)⟩

/-- Bridge hollow audit: flipping authority flips acceptance while the
    bridged objects are unchanged by flipping material existence, so
    neither acceptance nor the bridges are supplied fields and neither
    establishes material truth. -/
theorem bridge_not_supplied_hollow :
    ∃ c : AssetCredential, Accepted c 20 ∧
      ¬ Accepted { c with authorised := false } 20 ∧
      waveICredentialOf c =
        waveICredentialOf { c with materialExists := false } ∧
      mainEvidenceOf c.evidence =
        mainEvidenceOf { c with materialExists := false }.evidence :=
  ⟨witnessCred, witness_accepted,
   by intro h; exact Bool.noConfusion h.2.1, rfl, rfl⟩

end Stage1953

#print axioms Stage1953.accepted_spec
#print axioms Stage1953.witness_headline
#print axioms Stage1953.unauthorised_NEGATIVE
#print axioms Stage1953.truth_gap_NEGATIVE
#print axioms Stage1953.accepted_bridge
#print axioms Stage1953.bridge_witness_1953
#print axioms Stage1953.bridge_revoked_NEGATIVE
#print axioms Stage1953.bridge_not_supplied_hollow
