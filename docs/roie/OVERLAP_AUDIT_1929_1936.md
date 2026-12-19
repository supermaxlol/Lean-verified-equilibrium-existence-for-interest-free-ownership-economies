# Overlap audit — Wave VII rebuild 1929–1936

Governing plan read full verbatim: `FULL_PLAN_1881_1960_RECOVERED.md`
(Wave VII table, critical decomposition table, Theorem D, tests
table incl. evidence failure, failure mode 5, milestone E,
multi-status AI verification receipt §8). Items confirmed:
1929 source provenance; 1930 corpus snapshot; 1931 retrieval/citation
trace; 1932 tool provenance; 1933 claim-evidence graph; 1934 citation
integrity vs support; 1935 contradiction/uncertainty/abstention;
1936 evidence-grounded capstone, Theorem D evidence segment.

## Exact reuse (imported, not redefined)

- 1928 `verifiableInferenceCapstone1928_PARTIAL`,
  `execution_not_truth_NEGATIVE`, `correctAnswer1928` (hence
  1921–1927: `canonicalManifest/Request/Semantics`, `execute`,
  `dotProduct`, `verifyInference`, `canonicalStatement1925/Witness1925`;
  and 1893 hence 1890 `identityCommitment`, `constantCommitment`).
- 1885 `ProvenanceBound`, `canonicalCredential`,
  `canonicalSourceHistory`, `unauthenticatedHistory`,
  `claimProvenanceBinding1885_PARTIAL`, `provenance_not_truth_hollow`
  at 1929 (hence 1881–1884 credential chain). No second provenance
  ontology: `SourceItem` is the AI retrieved-item record, bridged to
  1885 by composed theorems, not identified with `SourceHistory`.
- Wave IV gate decision: 1936 imports
  `PrivacyPreservingGateCapstone1912` and composes
  `privacyPreservingGateCapstone1912_PARTIAL`/`canonicalGateOutcome`
  with the evidence certificate in `evidence_gate_join1936_PARTIAL`
  (credential/rule/decision statuses added as separate fields, not
  collapsed into evidence statuses). Wave V (1913–1920) is not
  imported by Wave VII; no V edge is recorded as owed here. No
  second commitment/proof type invented.

## New objects, and why they are not duplicates

- 1929 `SourceItem`: retrieved-item provenance, distinct from 1885
  credential source history.
- 1930 `CorpusSnapshot`: first corpus state commitment.
- 1931 `RetrievalTrace`: first retrieval record.
- 1932 `ToolCall`: first external-tool record.
- 1933 `OutputClaim`/`EvidenceLink`: output-claim graph, distinct
  from 1881 `VerifiableClaim` (credential claim about subject).
- 1934 `citationIntegrity`/`claimSupportedBy`: the plan decomposition.
- 1935 `Assessment`/`assess`: contradiction/abstention rule.
- 1936 `EvidenceCertificate`: multi-status receipt (§8), no single
  verified/hallucination-free label.

## Labels and counts

All eight PARTIAL conditional: legs proved in-model under identity
commitment and stated-value support; semantic entailment, source
truth/reliability, corpus curation, retrieval quality, tool
correctness, calibrated uncertainty, reviewer process, hiding/ZK
system OPEN; the Theorem D gate join is composed at 1936 above. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Draft only: no repo
edit, push, merge, CI or publish.
