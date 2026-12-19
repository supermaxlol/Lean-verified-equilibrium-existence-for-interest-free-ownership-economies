# Overlap audit — Wave I rebuild 1881–1888

Governing plan read full verbatim: `FULL_PLAN_1881_1960_RECOVERED.md`
(47,317-char verbatim body) confirmed item by item for Wave I —
1881 claims about people/assets/events/institutions, claim ≠ true
fact; 1882 stable types/units/schemas/version identifiers; 1883
issuer identities, authority scopes, delegated permissions; 1884
issuance tied to issuer attestations; 1885 claims bound to
observations, evidence records, source histories; 1886 issuance,
expiry, suspension, validity periods; 1887 which issuer accepted
for which claim and purpose; 1888 issuance/validity/provenance/
authority composed on one canonical path. Plan negatives all
proved: unauthorised issuer (`unauthorised_issuer_NEGATIVE`, 1884),
expired credential (`expired_credential_NEGATIVE`, 1886), authority
scope leak (`authority_scope_leak_NEGATIVE`, 1883), unauthenticated
source (`unauthenticated_source_NEGATIVE`, 1885), and together at
1888. Authenticity / authority / provenance / truth are separate
legs in every stage; no stage collapses them. Status vocabulary per
plan Section 6: stages PARTIAL, in-model legs PROVED-CONDITIONAL on
supplied registry/policy/history/signature-check leg; no PROVED,
IMPLEMENTED-TESTED or FORMALLY-LINKED claim. Counts 0/2/10
unchanged; draft only, no repo/push/merge/publish.

## Exact reuse (compose, not redefine)

- One path: `farmer`, `registry`, `bank`, `verifierInst`, `herd`,
  `herdEvent`, `herdClaim`, `overstatedClaim`, `canonicalWorld`,
  `canonicalObservation`, `canonicalRecord`, `canonicalEvidence`,
  `rulebookV1/V2`, `recognitionGateSpec`, `canonicalMatrix`,
  `canonicalHolders` — 1881 imports
  `RecursivePoliticalEconomyCapstone1880`, so Phases A–J are the
  same objects, not copies.
- 1813/1814 `Observation`, `Record`, `EvidenceRecord`,
  `EvidenceScope`, `ProvenancePreserved`, `ProvenanceSound`,
  `witness_1814`, `verified_intact_not_truth`,
  `verification_drop_NEGATIVE`, `reality_is_not_recognition`
- 1815 `Admissible`, `admissibility_rule_dependent`,
  `window_leg_NEGATIVE`; 1817 `recognition_not_financing`;
  1819 `ClaimTrue`, `claimTrue_canonical`; 1820
  `valid_recognition_case`, `valid_rejection_case`
- 1824 `Purpose`/`allowedFields` reused in 1887 (not duplicated);
  1827 `CanAccess`, `data_boundary_no_cross_purpose`
- 1845 `Controls`, `canonicalMatrix`, `witness_1845`,
  `canonical_matrix_coverage`; 1847
  `canonical_independent_verification`; 1880
  `recursivePoliticalEconomyCapstone1880_PARTIAL` legs (RecognizedClaim,
  gamma = 1/3) at 1888
- Within Wave I: 1881 claim → 1882 schema → 1883 registry →
  1884 attestation/credential → 1885 source history → 1886 window →
  1887 trust policy → 1888 capstone, linear chain, each witness
  applying the previous headline.

## Duplicate verdicts: bridge or drop

- 1881 `VerifiableClaim` vs Phase A `Claim`: **bridge**
  (`MatchesPhaseAClaim`, subject/quantity/kind; event vs assertedAt
  asymmetry stated), not identified, neither dropped — plan claim
  ontology is subject/predicate, Phase A claim is rights-bearing.
- 1882 `CredentialSchema.requiredScope` vs new claim-class type:
  **drop new type, reuse** Stage 1814 `EvidenceScope` exactly.
- 1883 issuer authority vs 1845 `Controls` power matrix: **bridge by
  composition, not identified** — witness_1883 proves registry
  controls recognition, holds no verification power, verifier holds
  verification and issues nothing.
- 1884 `Credential`/`Attestation` vs superseded
  `batch1877-1884/Credential1881` (Nat fields, validity folded into
  one predicate, grant ontology from superseded 1845 draft):
  **0 keep as-is, drop**; only the separation idea (valid ≠ material)
  survives, rebuilt as authenticity/authority/truth legs.
- Old `batch1885-1892/*` (revocation 1885, privacy gate 1886,
  cross-institution privacy 1887, verifiable AI 1888, AI provenance
  1889, appeal capstone 1890, witness relation 1891, proof
  composition 1892): **0 keep as-is, salvage audited** — topics
  belong to governing-plan Stages 1903/1905-1912/1913-1920/1921-1936/
  1889-1896 respectively, not Wave I; no object, theorem or proof
  reused. Their index-only construction disclosure is superseded by
  the recovered verbatim plan.
- 1886 suspension vs old revocation registry: **bridge by subject,
  drop registry** — suspension is a validity leg here;
  privacy-preserving status is Stage 1903.
- 1887 trust policy vs 1827 `accessPolicy`/`CanAccess`: **compose,
  not identified** — field-access boundary and issuer-trust are
  different relations over the same `Purpose` type.
- `employer` ⟨4⟩ / `healthInst` ⟨5⟩ (1823/1827) collide in identity
  with `auditorInst` ⟨4⟩ / `ruleAuthority` ⟨5⟩ (1845): **not used**
  as issuers; canonical five holders plus `localRegistrar` ⟨6⟩ only.

## Four tests + plan test table (Section 6)

Each module: headline `*_PARTIAL`, `witness_188x` (Test A),
`*_NEGATIVE` with named dropped hypothesis (Test B), exact
composition above (Test C), dedicated `*_hollow` theorem (Test D).
18-field semantic spec in each `188x_*.md`. Qualified `#print
axioms` only; no sorry/admit/lambda; Shehzad Ahmed author header
only; scoped compile 0 errors / 0 warnings under shared lock
(compile logs in this directory).

| Plan test | Wave I status |
|---|---|
| Positive witness | Proved each stage (witness_1881–1888) |
| Invalid witness | Overstated claim accepted in form, false in world (1881/1882/1884/1888) |
| Authority failure | `unauthorised_issuer_NEGATIVE` (1884) |
| Expiry/revocation | Expiry + suspension proved (1886); revocation status mechanism OPEN (1903) |
| Replay | N/A Wave I — no proof/presentation object yet; OPEN (1902) |
| Rule-version mismatch | Schema pin (1882), trust-policy version (1887) proved |
| Privacy | OPEN — no disclosure object yet (1897–1904); nothing claimed |
| Correlation | OPEN (1913–1920); nothing claimed |
| Collusion | OPEN (1916); nothing claimed |
| Evidence failure | `unauthenticated_source_NEGATIVE` (1885); provenance ≠ truth (1814 composed) |
| Integration | One canonical path through 1813–1888 (1888 capstone) |
| Resource bounds | Not measured; no implementation exists; OPEN |
