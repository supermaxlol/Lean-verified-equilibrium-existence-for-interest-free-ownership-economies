# Overlap audit — Wave V rebuild 1913–1920

Governing plan read full verbatim: `FULL_PLAN_1881_1960_RECOVERED.md`
(Wave V table, Theorem B, tests table incl. correlation/collusion,
failure mode 3, W3C correlation risks, no-global-identifier design
decision). Items confirmed against task steer: 1913 pairwise ids;
1914 domain separation; 1915 scoped nullifiers; 1916 collusion;
1917 metadata; 1918 recovery/key rotation; 1919 wallet; 1920
capstone. Waves III (1897–1904) and IV (1905–1912) are composed
by import of 1912, not restated; Wave II 1895/1896 enter at 1914
for the domain-separation bridge.

## Exact reuse (imported, not redefined)

- 1912 `privacyPreservingGateCapstone1912_PARTIAL` (approved,
  minimum disclosure, exact version, ReceiptWellFormed,
  disclosed=[], ProofAppealValid, facility-conditional, financing
  conditional, ¬CanAccess bank health lending); 1909 `proofValidFor`,
  `canonicalGateOutcome`; 1905 `canonicalProofRequest`; 1906
  `purposeCode`, `canonicalGateContext`, `canonicalBound`,
  `PurposeBound`; 1904 `privateEligibilityAccepted`,
  `eligibilityView`; 1903 `statusView`, `statusViewInContext`,
  `status_view_context_independent`, `witnessSnapshot`; 1902
  `ProofContext`, `bindProof`, `verifyBound`; 1901 `signatureTag`;
  1897 `Credential`, `Attr`, `lookupAttr`, `publicKeyOf`,
  `tagModulus`, `makePossession`, `verifyPossession`,
  `possession_completeness`, `witnessCred`; 1824 `Purpose`; 1813
  `Institution`, `registry`, `bank`. Wave V invents no second
  credential, context, outcome or purpose type.

## New objects, and why they are not duplicates

- 1913 `Relationship`/`pairwiseId`/`globalId` (counterexample only):
  1897 `Credential.holder` is one fixed number, 1902 verifier names
  the verifier; neither derives a per-relationship identifier.
- 1914 `PresentationDomain`/`contextOfDomain`/`verifyInDomain`:
  1902 binds a context, 1906 derives it from a request; a domain
  spanning institution+purpose+version is new. Wave II 1895 proof
  composition separation is a different layer, now bridged at 1914
  (`domainContext1895`, `presentation_domain_1895_bridge1914`,
  composing `proofComposition1895_PARTIAL`; loss stated: numeric
  verifier identity and payload not carried, domain tag supplied).
  1914 imports `CryptographicAssumptionRegistry1896` for this.
- 1915 `NullifierScope`/`scopedNullifier`/`recordUse`: duplicate-use
  prevention existed nowhere; 1903 revocation is status, distinct.
- 1916 `JoinedView`/`joinedView`/`PhoneHomeReport` (counterexample):
  first model of issuer+verifier pooling permitted views.
- 1917 `RawMetadata`/`MetadataView`: first presentation-metadata
  model; 1902 context fields are proof inputs, not observations.
- 1918 `shareSum`/`recoveryAccepted`/`rotatedCred`: recovery shares
  and reissuance under new id/key existed nowhere.
- 1919 `PresentationConsent`/`Wallet`/`walletPresent`: holder-side
  consent/storage existed nowhere; 1897 assumes secret availability.
- 1920 capstone: first join of cross-institution privacy legs with
  the 1912 gate path.

## Superseded index drafts: 0 keep as-is

No module reuses a superseded index topic; all eight follow the
recovered Wave V objectives. Earlier batch directories untouched.

## Labels and counts

All eight stages PARTIAL conditional: legs proved against the abstract
tag interface; concrete PRF/ZK scheme, unlinkability vs auxiliary
data, network anonymity, spent-registry governance, wallet device
security and rule legitimacy (Wave IX) OPEN. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Draft only: no repo edit, push, merge, CI or publish.
