# Overlap audit — Wave IV rebuild 1905–1912

Governing plan read full verbatim: `FULL_PLAN_1881_1960_RECOVERED.md`
(830 lines; Wave IV table, five-outcome requirement, Theorem B, tests
table, status vocabulary, failure modes). Items confirmed against task
steer: 1905 ProofRequestSemantics; 1906 PurposeBoundProofRequest; 1907
MinimumDisclosurePolicy reject unnecessary; 1908
RuleVersionBoundVerification exact version; 1909 GateDecisionFromProof
five outcomes, valid proof does not compel approval; 1910
ReasonedDecisionReceipt; 1911 ProofDecisionAppeal
correction/independent; 1912 PrivacyPreservingGateCapstone Theorem B
compose 1813–1880 gates + 1897–1904.

## Exact reuse (imported, not redefined)

- 1818 `GateOutcome` (approved/denied/conditional/pending/referred),
  `GateSpec`, `GateDecision`, `evaluate`, `Reason`, `AppealRoute`;
  1822 `GrantsAccess`/`FinalDenial`/`AwaitsCondition`/
  `AwaitsVerification`/`ReferredElsewhere`,
  `outcome_semantics_partition`, `witness_1822`. Wave IV invents no
  second outcome type; 1909 derives into this type.
- 1824 `Purpose`, `DataField`, `allowedFields`, `project`; 1827
  `CanAccess`, `data_boundary_no_cross_purpose`. These govern data an
  institution already holds and cross-purpose access. They do not state
  what may be requested (1905), bind a presentation to purpose (1906),
  or reject an over-asking request (1907): those are new, joined to
  1824/1827 by named theorems.
- 1815 `Rulebook`/`rulebookV1`/`rulebookV2`, 1825
  `classifyVersioned`/`versioned_classification_differs`, 1848
  `DecisionProvenanceResolves`/`canonical_archive_preservation`/
  `archiveV2`. Versioned classification and archiving existed; binding
  request + context + gate rulebook to one exact version (1908) is new.
  Note the join this forces: Wave III `witnessContext` is rule version
  3, recognition gate rulebook is version 1, so the canonical gate
  context is derived from the request at version 1 and the version-3
  proof is the 1908 NEGATIVE, not silently reused as gate-valid.
- 1837 `AppealGround`/`Appeal`/`canonicalAppeal`, 1839 `Governance`/
  `IndependentOf`/`canonicalGovernance`/`capturedGovernance`/
  `canonical_valid_review`/`nominal_not_independent_NEGATIVE`/
  `self_review_NEGATIVE`, 1840 `applyOutcome`/
  `reversal_changes_incorrect_denial`, 1842 `DisclosureSufficient`/
  `evaluate_disclosure_sufficient`, 1844 `end_to_end_positive`. Phase D
  appeals challenge evidence decisions; 1910/1911 add the proof
  receipt, proof reference, disclosed-attribute record and correction
  re-run through 1909, composing Phase D theorems on the same gate and
  reviewer.
- 1864 `institutional_access_capstone_PARTIAL`, 1880
  `recursivePoliticalEconomyCapstone1880_PARTIAL`: composed as legs of
  1912 (recognition approved, financing conditional, recognition not
  financing, viability), not restated as new theorems.
- 1897–1904: `Credential`/`Attr`/`lookupAttr`, 1898 `disclose`/
  `disclose_excludes_unpermitted`/
  `disclosure_permission_drop_NEGATIVE`, 1899 `Predicate`/
  `predicateView`, 1902 `ProofContext`/`bindProof`/`verifyBound`/
  `contextTag`, 1904 `privateEligibilityAccepted`/`eligibilityView`/
  `witness_1904`. The proof leg of every Wave IV decision is 1904's
  relation computed, never a supplied validity flag (1909
  `proofValidFor`).

## New objects, and why they are not duplicates

- 1905 `ProofRequest`/`WellFormedProofRequest`: no earlier module
  states what an institution may ask. 1902 `ProofContext` binds a
  presentation; 1824/1827 govern held data. Distinct.
- 1906 `purposeCode`/`contextOfRequest`/`PurposeBound`: derives the
  1902 context from the 1905 request. The join did not exist.
- 1907 `necessaryAttrs`/`minimumDisclosureAccepted`: rejects the
  request itself. 1898 discloses what is permitted; 1824 projects held
  data. Neither rejects over-asking.
- 1908 `exactVersionCheck`: three-way version equality across request,
  context, gate rulebook. 1825/1848 classify and archive by version.
- 1909 `PolicyConditions`/`gateDecisionFromProof`: five-outcome
  derivation from lawfulness, exact version, computed proof validity
  and policy legs. 1818 `evaluate` has no proof/request inputs.
- 1910 `DecisionReceipt`/`ReceiptWellFormed`: proof reference, purpose
  and actual-disclosure record absent from 1818 `GateDecision`/1842.
- 1911 `ProofDecisionAppeal`/`ProofAppealValid`: appeal object over a
  receipt with correction through 1909; Phase D `Appeal` is over an
  evidence `GateDecision`.
- 1912 `canonicalGateNetwork` + Theorem B conjunction: first join of
  proof presentation, gate decision, receipt and appeal on one path.

## Superseded index drafts: 0 keep as-is

No module in this directory reuses a superseded index topic; all eight
follow the recovered Wave IV objectives. Earlier batch directories
untouched.

## Labels and counts

All eight stages PARTIAL conditional: legs proved against the abstract
tag interface with supplied policy/governance inputs; concrete proof
system, error bounds, cross-institution correlation/collusion/metadata
(Wave V), rule legitimacy and coercive-demand remedies (Wave IX) OPEN.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Draft only: no repo edit, push, merge, CI or publish.
