# Overlap audit 1953–1960 (Wave X rewire)

Scope: local rewire only, no push/CI/merge/publish. All stages PARTIAL,
counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Originals remain in `workspace/drafts-1953-1960/`; this audit covers the
renamed copies in `rebuild1953-1960/`.

## Duplicate definitions: bridge, do not identify

- `Stage1953.EvidenceRecord` vs main
  `InstitutionalAccessControl.EvidenceRecord`
  (`EvidenceProvenance1814`): bridged by `mainEvidenceOf`. Loss: chain
  composition (length only), holder identity, material existence;
  authenticity maps to verified/intact status, not truth.
- `Stage1953.AssetCredential`/`Accepted` vs 1884
  `InstitutionalAccessControl.Credential`, 1886 `CredentialValidAt`,
  1903 `PrivateEligibility.checkStatus`: bridged by
  `waveICredentialOf`/`validityWindowOf`/`statusCredentialOf`. Claim,
  schema and holder are borrowed canonical objects; acceptance alone
  establishes neither non-revocation nor currency
  (`bridge_revoked_NEGATIVE`).
- `Stage1954.OwnershipProof`/`PublicView` vs 1898 disclosure and 1900
  range view: only the named-asset share crosses as `Attr.asset`;
  portfolio never disclosed (`valid_range_bridge`).
- `Stage1955.CollateralClaim` vs 1899 predicate: only net coverage
  crosses as `Attr.balance` (`eligible_predicate_bridge`). Existing
  `CollateralConstraint`/`ClaimPriorityAndAssetEncumbrance` overlap
  named in the original notes, not duplicated; no new collateral
  constraint object defined.
- `Stage1956.CapacityClaim` vs 1900 range: exact income crosses only
  private-side as `Attr.income`; views reveal bounds/Boolean
  (`capacity_range_bridge`).
- `Stage1957.Rulebook` vs main `InstitutionalAccessControl.Rulebook`
  (1815) and `RuleVersion`: version/authority translate, formal checks
  have no counterpart (`mainRulebookOf`, field 13 loss). Version
  discipline of `ContractLifecycle` named in original notes, not
  duplicated. Universal acceptance remains NEGATIVE, never claimed.
- `Stage1958.Milestone`/`PaymentDue` vs `EscPrimitives` (Stage 1060):
  pre-existing real composition kept (`triggered_source`, `settle_of`,
  field-for-field obligation bridge); exact-version leg added via 1957.
- `Stage1959.Transaction`/`Executed` vs 1912 gate decision: bridged by
  `gateOutcomeOf`/`executed_gate_bridge`; gate approval does not
  execute without recognised state (`bridge_unrecognised_NEGATIVE`).
- `Stage1960` capstone vs 1952 constitution: composed, not translated
  (`capstone_constitution_bridge`); demonstration, recognition and
  financing authorisation stay distinct
  (`bridge_not_supplied_hollow`).

## Name collisions

Qualified collisions: none (per-stage namespaces `Stage1953`–
`Stage1960` kept). Unqualified repeats inside Wave X (`witness_headline`
×8, `viewOf`, `witnessClaim`, `witness_valid`,
`bridge_not_supplied_hollow` ×8) are namespace-separated and qualified
in every `#print axioms`. `witnessCred` also exists in Wave III
(`PrivateEligibility.witnessCred`); always qualified at bridge sites.

## Stale text corrected

Original NOTES.md/header debt — "no 1881–1952 files on disk at
drafting", "composition by plan-named objects", "integration must
re-point imports" — is now false for these copies: fields 5/11/13/18 of
every header and stage note record the actual imports and bridges.
`NOTES.md` is retained as the historical drafting record; README and
this audit state the current position. Registry field remains
UNVERSIONED — registry debt, no tag invented.

## Honest limits

Cryptographic soundness/zero-knowledge OPEN; supplied authenticity,
valuation, income, rule checks and recognised state; material and
normative validity not established; bridges translate named fields
only and identify no parallel objects. PARTIAL throughout.
