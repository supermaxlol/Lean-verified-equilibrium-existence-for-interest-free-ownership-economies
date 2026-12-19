# Stage 1953 — AssetProvenanceCredential1953

Module: `AssetProvenanceCredential1953.lean` (rebuild1953-1960, Wave X rewire). Label: **PARTIAL**.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Local rewire only: no push, CI, merge or publish. Originals remain in
`workspace/drafts-1953-1960/` (unsuffixed names); this directory is the
renamed, repointed copy. Namespace `Stage1953` kept; header
normalised to `Author: Shehzad Ahmed`.

## Plan spec vs built

- Plan (FULL_PLAN_1881_1960 Wave X, via NOTES.md item confirmation):
  asset existence/provenance from specified evidence.
- Built: original headline/witness/NEGATIVE statements unchanged, plus
  rewire bridge theorems to Waves I–IX/main (below).
- Headline: accepted_spec; bridge accepted_bridge/bridge_witness_1953.
- Witness (Test A): bridge witness applying the bridge headline on the
  one dated tuple (asset 7, share 40≥25, coverage 70≥60, capacity
  50+30≤90, rulebook v2, milestone event 100 at date 20, amount 45).
- NEGATIVE (Test B, same model, named hypothesis dropped): unauthorised_NEGATIVE, expired_NEGATIVE, truth_gap_NEGATIVE; bridge_revoked_NEGATIVE (dropped non-revocation/expiry).
- Composition (Test C, exact module/theorem): main EvidenceProvenance1814 EvidenceRecord; 1884 Credential + 1886 CredentialValidAt; 1903 checkStatus; 1904 capstone witness.
- Hollow audit (Test D): bridge_not_supplied_hollow: authority flip flips acceptance; material-existence flip leaves bridged objects unchanged. No conclusion is merely a supplied
  hypothesis, structure field or unfolded definition.
- Remaining gaps: cryptographic soundness/zero-knowledge simulation
  OPEN (privacy legs are definitional view-independence); authenticity,
  valuation, income, rule checks and recognised state supplied;
  material/normative validity not established; no deployed
  credential/proof implementation. Stage PARTIAL.

## Semantic specification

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
