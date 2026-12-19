# Overlap audit — Wave VI rebuild 1921–1928

Governing plan read full verbatim: `FULL_PLAN_1881_1960_RECOVERED.md`
(Wave VI table, R_AI relation, Theorem C, tests table, failure
mode 5, implementation sequence step 5 small deterministic model).
Items confirmed: 1921 manifest commitment; 1922 identity/version;
1923 input commitment; 1924 arithmetic semantics; 1925 inference
relation; 1926 output binding; 1927 protocol; 1928 capstone
Theorem C execution ≠ truth.

## Exact reuse (imported, not redefined)

- 1890 `CommitmentScheme`, `identityCommitment`, `constantCommitment`,
  `PerfectlyBinding`, `commitmentSchemeAbstraction1890_PARTIAL`
  (binding/correctness inherited at 1921, constant-commitment
  counterexample reused at 1921/1926).
- 1891 `ProofRelation`/`proofRelation1891_PARTIAL`, 1892
  `witnessRevealing_complete`, 1893 `witnessRevealing_sound`
  composed at 1925 in `inference_proofSystem_bridge1925`, an
  explicit non-instance bridge: `ProofSystem` is fixed to
  `PublicStatement`/`PrivateWitness`, so completeness/soundness are
  proved for `checkInference` in the same counted-probability form
  and the loss (no ZK/succinctness/hiding; no access/threshold
  analogue) is stated in the theorem. 1927's recomputing verifier
  remains the in-model analogue, not an instance.
- 1895 `proofComposition1895_PARTIAL`/`composition_error_bound` and
  1896 `cryptographicAssumptionRegistry1896_PARTIAL`/
  `combined_conditional_error` composed at 1928 in
  `inference_registry_separation_bridge1928`: hiding/ZK assumptions
  registered with statuses and total error, not discharged.
- 1902 `bindProof`/`verifyBound`/`bound_completeness` composed at
  1923 in `input_request_context_bridge1923` (verifier and rule
  version are named supplied legs of the bridge).
- Imports at 1921: `CryptographicAssumptionRegistry1896` (hence
  1890–1895) and `ContextBindingAndAntiReplay1902`. Wave V
  1913–1920 is a parallel layer not needed by VI: no V→VI edge is
  added, by design. No second commitment or proof-system type
  is invented; `InferenceStatement/Witness` are new because no AI
  execution objects existed.

## New objects, and why they are not duplicates

- 1921 `ModelManifest`/`encodeManifest`: no model object existed.
- 1922 `ModelIdentity`/`substitutedManifest`: versioned identity new.
- 1923 `InputRequest`: inference request distinct from credential
  presentation request (1905, not imported).
- 1924 `ArithSemantics`/`execute`: first computation semantics.
- 1925 `InferenceRelation`: R_AI, distinct from credential relation.
- 1926 `OutputTranscript`: first output binding.
- 1927 `proveInference`/`verifyInference`: recomputing verifier,
  explicitly not zero-knowledge.
- 1928 Theorem C + `execution_not_truth_NEGATIVE`.

## Labels and counts

All eight PARTIAL conditional: legs proved for a small deterministic
model under the identity-commitment interface; hiding, concrete ZK
system, succinctness/cost, floating-point/sampling semantics,
identity-registry governance and evidence grounding (Wave VII)
OPEN; the 1895/1896/1902 bridges are composed in-model above and
discharge no concrete-scheme assumption. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Draft only: no repo
edit, push, merge, CI or publish.
