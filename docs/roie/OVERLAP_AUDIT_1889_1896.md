# Overlap audit — Wave II rebuild 1889–1896

Author: Shehzad Ahmed. Date: 2026-12-19. Method: manual proof-term
reading at build time + compile. Duplicate = bridge/drop: no Phase A/B
definition redefined. Wave II to Wave I rewire done 2026-12-19: 1889
imports `CredentialFoundationCapstone1888`; `StatementMatchesVerifiableClaim`
bridges `PublicStatement`/`canonicalStatement` to Wave I
`VerifiableClaim`/`canonicalVerifiableClaim` via Stage 1881
`MatchesPhaseAClaim`, composing `credentialFoundationCapstone1888_PARTIAL`
in `witness_1889_waveI_bridge` with NEGATIVE and hollow companions.
Preserved subject/quantity/predicate/kind/threshold; lost claim
id/asserted-at and verifier/purpose/rule-version/nonce/as-of. Bridge,
not identification; no Wave I definition copied or redefined. Superseded index drafts
(batch1885-1892, batch1893-1900) audited by name only; none kept.

| Stage | Exact earlier module/theorem reused in proof |
|---|---|
| 1889 | CredentialFoundationCapstone1888 `credentialFoundationCapstone1888_PARTIAL`, VerifiableClaimSemantics1881 `MatchesPhaseAClaim`/`canonicalVerifiableClaim`; ModularGateComposition1828 `witness_1828`; InstitutionalDataBoundary1827 `data_boundary_no_cross_purpose`, `CanAccess`; InstitutionalAccessControlCommon `herdClaim`, `farmer`, `registry`, `ruleV1`, `ruleV2`; EvidenceProvenance1814 `canonicalEvidence` |
| 1890 | PublicPrivateStatementSplit1889 `probEvent`, `probEvent_eq_zero_of_none`, `canonicalWitness` |
| 1891 | PublicPrivateStatementSplit1889 split/canonical objects; InstitutionalDataBoundary1827 `CanAccess`, `data_boundary_no_cross_purpose`; ContextualDataProjection1824 `allowedFields`; RecognitionGateFoundation1820 `erroneousEvidence`, `valid_rejection_case`; DecisionCorrectness1819 `ClaimTrue`, `canonicalWorld` |
| 1892 | ProofRelation1891 `ProofRelation`, `checkRelation_iff`, `proofRelation1891_PARTIAL`; PublicPrivateStatementSplit1889 `probEvent`, `exists_of_probEvent_pos`, `probEvent_eq_one_of_all`, `probEvent_eq_zero_of_none`, `probEvent_nonneg` |
| 1893 | ProofCompleteness1892 `ProofSystem`, `witnessRevealingSystem`; ProofRelation1891 `ValidStatement`, `checkRelation_iff`; PublicPrivateStatementSplit1889 `probEvent_eq_zero_of_none`, `probEvent_eq_one_of_all`, `probEvent_le_one` |
| 1894 | ProofRelation1891 `ProofRelation`, `checkRelation`, `proofRelation1891_PARTIAL`; PublicPrivateStatementSplit1889 `probEvent`, `publicView`, `canonicalSplit`; InstitutionalDataBoundary1827 `data_boundary_no_cross_purpose` |
| 1895 | ProofCompleteness1892 `ProofSystem`, `witnessRevealingSystem`; PublicPrivateStatementSplit1889 `probEvent_or_le`; InstitutionalDataBoundary1827 `data_boundary_no_cross_purpose`; ModularGateComposition1828 `separation_drop_NEGATIVE`; GateOutcomeSemantics1822 `collapseOutcome`, `seriesOutcome` |
| 1896 | ProofSoundness1893 `AssumptionsHold`, `Soundness`, `SoundnessAdversary`; ProofCompleteness1892 `Completeness`; ProofRelation1891 `ValidStatement`; PublicPrivateStatementSplit1889 `probEvent` |

New definitions are Wave II objects only (probEvent, PublicStatement,
PrivateWitness, CommitmentScheme and its binding/hiding bounds,
ProofRelation/ValidStatement/checkRelation, ProofSystem/Completeness,
SoundnessAdversary/AssumptionsHold/Soundness, VerifierView/
ZeroKnowledge, ProofContext/TaggedProof/verifyInContext,
CryptoAssumption registry). Toy schemes/systems (identity/constant
commitment, witness-revealing, broken prover, always-accept,
constant-token view) are boundary exhibits marking where each
property fails; none is presented as a concrete secure scheme, and no
conjunction of completeness+soundness+zero-knowledge is claimed for
any of them. Imported-but-unused: none beyond the linear chain (each
stage imports only its predecessor; Phase A/B and Wave I bases enter
through 1889's imports of the Phase B and Wave I capstones).
