# Overlap audit — Phase B rebuild 1821–1828

Author: Shehzad Ahmed. Date: 2026-12-19. Method: manual proof-term
reading at build time + compile. Duplicate = bridge/drop: no Phase A
definition redefined; superseded batch1821-1828 code kept as-is: none.

| Stage | Exact earlier module/theorem reused in proof | Salvage from superseded drafts |
|---|---|---|
| 1821 | InstitutionalGateCore1818 `evaluate`, `evaluate_trace_complete`, `evaluate_approved_requires`, `witness_1818`; RecognitionGateFoundation1820 `valid_recognition_case`; RecognizedClaimsRights1817 `FinancingAuthorized`/`recognition_not_financing` (via 1820) | statusOf discipline via 1818 trace only |
| 1822 | InstitutionalGateCore1818 `witness_1818`, `non_denial_outcomes_distinct`, `boolean_collapse_NEGATIVE`, `nextStep`, `collapseOutcome`, `evaluate` | none (old 1822 → 1828 core idea) |
| 1823 | EvidenceAdmissibility1815 `admissibility_rule_dependent`, `Admissible`, `bankRulebook`; InstitutionalGateCore1818 `witness_1818`; SingleGateSemantics1821 `witness_1821`, `ActorAuthorized` | none (old 1823 → 1825 fragment idea) |
| 1824 | ModularClassification1823 `bankClassify`, `bankClassifier`, `farmerData`, `Classification`; InstitutionalGateCore1818 `witness_1818` referred leg | authorised-set invariance idea of GateEvidencePort1825, rebuilt |
| 1825 | EvidenceAdmissibility1815 `admissibility_rule_dependent`; RecognitionGateFoundation1820 `insufficient_evidence_case`, `recognitionGateSpecV2`; ModularClassification1823 `farmerData` | grandfathering idea of GateVersioning1823, rebuilt |
| 1826 | DecisionCorrectness1819 `witness_1819`, `FactualCorrect`, `EvidentiaryCorrect`, `ProceduralCorrect`, `RuleRelativeCorrect`; RecognitionGateFoundation1820 `incorrect_rejection_record_error_case`, `erroneousEvidence`; RuleVersionedThresholds1825 `thresholdClassify`; ModularClassification1823 `modular_classification_differs` | none (old 1826 → 1817 support) |
| 1827 | ContextualDataProjection1824 `lending_classification_health_invariant`, `projection_drop_NEGATIVE`, `allowedFields`, `project`, `DataField`, `Purpose`; InstitutionalGateCore1818 `witness_1818` | via 1824 (old 1827 → 1817 support) |
| 1828 | RecognitionGateFoundation1820 `valid_recognition_case`; ModularClassification1823 `modular_classification_differs`, `no_universal_classification`; InstitutionalDataBoundary1827 `data_boundary_no_cross_purpose`, `CanAccess`; InstitutionalGateCore1818 `evaluate_trace_complete`, `witness_1818`, `collapseOutcome` | series/parallel idea of GateComposition1822, rebuilt over five outcomes |

New definitions are Phase B objects only (Application, outcome semantic
classes, Classification/ActorData/Classifier, DataField/Purpose/
projection, ThresholdCriteria, CorrectRelativeTo, CanAccess/policy,
series/parallel/composeDecisions). No universal person-score defined;
1823/1828 prove a universal classification cannot agree with both
mandates. Imported-but-unused: none beyond the linear chain (each stage
imports only its predecessor; ESC base enters through Phase A).
