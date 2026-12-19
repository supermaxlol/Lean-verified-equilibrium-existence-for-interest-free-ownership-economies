# Overlap audit — Wave IX rebuild 1945–1952

Governing plan read full verbatim: `FULL_PLAN_1881_1960_RECOVERED.md`
(830 lines; Wave IX table, constitutional principle, Theorem B, tests
table, status vocabulary, failure modes 2 and 4). Items confirmed
against task steer: 1945 PrivacyByDefault minimal disclosure default;
1946 PurposeLimitedProcessing authorised purposes only; 1947
NoUniversalPersonalProfile no automatic aggregation, no universal
score/permanent identifier; 1948 AntiCoerciveDisclosure excessive
demands challengeable; 1949 HumanReviewForAdverseDecisions;
1950 IndependentVerificationAndAudit decision/audit separation;
1951 InstitutionalPrivacyViability under defined disturbances;
1952 PrivacyConstitutionCapstone compose with 1845–1880 governance.

## Dependency finding (resolved by rewire)

Wave V 1913–1920 is compiled and now imported: 1945 imports
`CrossInstitutionalPrivacyCapstone1920` alongside the 1912 gate
capstone, 1847 independent verification and 1863 viability
preservation. 1947 bridges its purpose-scoped identifier to 1913
`pairwiseId`/`Relationship` (`scope_pairwise_bridge1947`, loss
stated: scopeId carries no secret or institution) and 1952
composes `crossInstitutionalPrivacyCapstone1920_PARTIAL` into the
constitution capstone. Deployed correlation/collusion remain OPEN;
the mechanisms are composed in-model. No IX→VIII join is claimed.

## Exact reuse (imported, not redefined)

- 1905 `ProofRequest`/`canonicalProofRequest`/`neverRequestable`/
  `lawfulRequestShape`; 1906 `PurposeBound`/`purposeCode`/
  `purpose_replay_NEGATIVE`; 1907 `minimumDisclosureAccepted`/
  `unnecessary_disclosure_NEGATIVE`; 1909 `gateDecisionFromProof`/
  `canonicalPolicy`/`proofValidFor`; 1910 `canonicalReceipt`;
  1911 `ProofAppealValid`/`canonicalProofAppeal`/
  `correction_reverses_proof_decision`/
  `appeal_independence_drop_NEGATIVE`; 1912 `witness_1912`/
  `gate_capstone_leg_drop_NEGATIVE`/`gate_capstone_not_supplied_hollow`/
  Theorem B legs. Wave IX invents no second request, outcome, receipt
  or appeal type.
- 1824 `Purpose`/`allowedFields`; 1827 `CanAccess`/
  `data_boundary_no_cross_purpose`; 1818 `GateOutcome`.
- 1839 `Governance`/`IndependentOf`/`canonicalGovernance`/
  `capturedGovernance`/`canonical_reviewer_independent`; 1847
  `IndependentVerification`/`canonical_independent_verification`/
  `nominal_verification_not_independent_NEGATIVE`/
  `independent_verification_not_self`/`canonicalMatrix`.
- 1861 `InstitutionalViability`/`canonicalInstitutionalState`/
  `canonical_institutional_viability`; 1862 `maintenancePolicy`/
  `idleAction`/`successorState`/`idle_action_breaks_viability_NEGATIVE`;
  1863 `trajectory`/`maintenance_trajectory_viable`. 1880 viability leg
  composed through 1912 hollow audit.

## New objects, and why they are not duplicates

- 1945 `defaulted`/`defaulted_minimum_disclosure`: 1907 rejects
  over-asking; the default request form and its general acceptance
  theorem did not exist.
- 1946 `processingAllowed`/`processing_only_declared_purpose`: 1906
  binds a presentation; the processing permission did not exist.
- 1947 `scopeId`/`aggregationPermitted`: the constitutional
  non-aggregation rule, bridged to 1913 `pairwiseId` (the mechanism
  refines the requirement; see dependency finding).
- 1948 `coerciveDemand`: coercion classification + referral remedy;
  1907 rejection alone is not the remedy.
- 1949 `humanReviewRequired`: which outcomes trigger mandatory
  review; 1911 defines the appeal object only.
- 1950 `auditSeparated`: audit separation for proof-gate decisions;
  1847 verifies evidence items.
- 1951 `PrivacyViable`/`constDisturbance`: joint privacy+viability
  statement; 1861–1863 preserve viability without privacy legs.
- 1952 capstone: first join of constitutional safeguards to gate +
  1845–1880 governance on one canonical path.

All PARTIAL conditional, counts 0/2/10 unchanged. Draft only: no repo
edit, push, merge, CI or publish.
