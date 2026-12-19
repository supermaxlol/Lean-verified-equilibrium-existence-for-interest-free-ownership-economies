# Overlap audit — Wave VIII rebuild 1937–1944

Governing plan read full verbatim: `FULL_PLAN_1881_1960_RECOVERED.md`
(Wave VIII table, assurance-boundary paragraph incl. the FlashProve
Lean-vs-generated-code gap, §5 assurance chain
Lean spec → circuit spec → compiled circuit → prover/verifier code →
deployment, §6 tests/status vocabulary, §8 structured receipt,
milestone F). Items confirmed: 1937 training-data lineage;
1938 training-process attestation; 1939 evaluation integrity;
1940 routing/selection proof; 1941 stochastic/seed semantics;
1942 runtime/compiler assurance boundaries; 1943 post-hoc vs online
proof semantics; 1944 AI execution certificate capstone. Assurance
chain kept separate: five distinct levels/legs at 1942, chain
incomplete on the canonical path, carried as its own false leg in
the 1944 certificate — never equated with abstract protocol,
circuit, compiler, executable or deployment.

## Exact reuse (imported, not redefined)

- 1936 `evidenceGroundedOutputCapstone1936_PARTIAL`,
  `canonicalCertificate`, `canonicalClaim` at 1937/1944 (hence
  1929–1935 sources/snapshot/trace/tool/graph/support/assessment,
  and 1885 provenance via 1929).
- 1928 `execution_not_truth_NEGATIVE`, `correctAnswer1928` at
  1938/1939/1941/1944; 1927 `verifyInference`/`proveInference`,
  1925 `canonicalStatement1925`/`canonicalWitness1925`,
  1924 `execute`/`canonicalSemantics`, 1923 `canonicalRequest`
  (nonce 77), 1922 `canonicalIdentity`/`identityOf`/
  `substitutedManifest`, 1921 `canonicalManifest`/
  `manifestCommitment`/`verifyManifestOpening`, 1890
  `identityCommitment` interface. No second commitment, proof,
  identity, request or execution type invented.

## New objects, and why they are not duplicates

- 1937 `TrainingSource`/`TrainingLineage`: declared training inputs,
  distinct from 1930 `CorpusSnapshot` (retrieved evidence) and 1885
  `SourceHistory` (credential provenance); bridged by composition on
  the same model, not identified.
- 1938 `TrainingRun`: first training-procedure attestation record.
- 1939 `EvalCase`/`EvalRecord`: first evaluation record; metric
  recomputed, not declared-trusted.
- 1940 `RoutingRecord`: first selection record; reuses 1922 identity
  legs and 1923 nonce rather than a new model/request type.
- 1941 `SamplingSemantics`/`sampledExecute`: seed leg added beside
  1924 `ArithSemantics`, not folded into it — greedy relation (1925)
  explicitly shown unable to certify sampled output.
- 1942 `AssuranceLevel`/`AssuranceChain`: plan §5 chain as five
  separate legs; no prior assurance type exists in Waves I–VII.
- 1943 `ProofTiming`/`RelianceRecord`: first timing/reliance record.
- 1944 `AIExecutionCertificate`: §8 multi-status receipt extended
  across Wave VIII, distinct from 1936 `EvidenceCertificate`
  (evidence trail only); composes its legs, no single verified label.

## Four tests + labels

Each module: headline `*_PARTIAL`, `witness_193x/194x` (Test A),
`*_NEGATIVE` with named dropped leg (Test B: authentication/transform,
procedure/steps+correctness, recomputation, version, seed, downstream
assurance legs, timing, assurance/truth), exact composition above
(Test C), dedicated `*_hollow` theorem (Test D). 18-field semantic
spec in each `193x_*.md`/`194x_*.md`. Qualified `#print axioms` only;
no sorry/admit/lambda; Shehzad Ahmed author header only.

All eight PARTIAL conditional: legs proved in-model under identity
commitment and supplied records; declared-vs-actual training data,
training reproduction, benchmark validity/label truth/contamination,
serving enforcement/policy legitimacy, real sampler/entropy/seed
secrecy, every assurance-chain arrow (circuit/compiler/executable/
deployment), real timing/latency, concrete ZK system, hiding,
factual truth OPEN; the credential/rule/decision join is composed at 1936 (evidence_gate_join1936_PARTIAL) and inherited through the chain, with no such field added to the 1944 certificate. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Draft only: no repo edit, push, merge, CI or publish.
