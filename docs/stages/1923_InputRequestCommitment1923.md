# Stage 1923 — InputRequestCommitment1923

Module: `InputRequestCommitment1923.lean` (rebuild1921-1928, Wave VI). Label: **PARTIAL**
(conditional; in-model legs proved, gaps in fields 5/8/12). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged. No repo
edit, push, merge, CI or publish. Plan read full verbatim
(FULL_PLAN_1881_1960_RECOVERED.md Wave VI table, R_AI relation,
Theorem C, tests table, failure mode 5): item confirmed against task steer.

## Plan spec vs built

- Plan: Bind an inference request to a specified input or private input commitment.
- Cross-cutting: four tests; one canonical model/input/semantics/output
  path across 1921-1928; honest PARTIAL conditional (small deterministic
  model, identity commitment interface, recomputing verifier — not a
  concrete ZK inference system); execution proof never presented as
  factual truth, source reliability or sound reasoning.
- Built: InputRequest tokens+nonce+purpose committed; input/nonce/purpose change fails opening (anti-replay).
- Headline: inputRequestCommitment1923_canonical_check_PARTIAL
- Witness (Test A): witness_1923: nonce-distinct requests, cross-opening fails.
- NEGATIVE (Test B, same model, named leg dropped): request_nonce_hiding_drop_NEGATIVE: input-only commitment replays across nonces; identity leaks encoding.
- Composition (Test C, exact module/theorem): 1921 encodeWeights; 1890 identityCommitment; 1902 bindProof/verifyBound/bound_completeness via input_request_context_bridge1923.
- Hollow audit (Test D): request_not_supplied_hollow: token/purpose flip flips commitment. No conclusion is a supplied
  hypothesis, structure field or unfolded definition alone.
- Remaining gaps: Private-input hiding OPEN (registered at 1896, composed at 1928; not discharged).

## Semantic specification

1. Phenomenon: Bind an inference request to a specified input or private input commitment. Title checked against content: module contains
   exactly the objects/results above.
2. Ontologies and relation: VerifiableAI Wave VI ontology joining
   Wave II proof foundations (1889-1896) by import of 1893 (hence
   1890-1892), `UNVERSIONED — registry debt` (no registry identifier
   invented). Relation: composition on one canonical path (field 11);
   ontologies bridged by named theorems, not identified.
3. Context: none specified — abstract small model. No claim about any
   real AI system, provider or deployed proof system may be drawn.
4. Definitions: load-bearing definitions in Built above;
   operational-in-model, stipulative as a model of real inference.
   Identity commitment and recomputing verifier are abstract
   interfaces, explicitly not cryptographic constructions. New Wave VI
   names in namespace VerifiableAI; imported names none redefined.
5. Results inventory: (a) headline PROVED-in-model, conditional on the
   commitment interface and supplied manifest/request/semantics;
   (b) witness; (c) NEGATIVE boundary; (d) hollow theorem. Stage PARTIAL.
6. Validity domain: Epistemic: proof establishes execution of the
   specified computation over committed inputs, not output truth.
   Material: not established (weights/tokens are model values).
   Institutional: who may declare model identity/version OPEN.
   Normative: legitimacy of relying on the output OPEN (Waves VII/IX).
   Non-collapse per entry; execution ≠ truth is formalised at 1928.
7. ROIE layers: epistemic leg; material/institutional/normative
   explicitly separate and not covered.
8. Assumptions: identity commitment stands for a real binding (and,
   where privacy is needed, hiding) scheme; manifest, request,
   semantics and correct answer supplied as named inputs, never
   presented as derived; stage stays PARTIAL. Missing derivations:
   Private-input hiding OPEN (registered, not discharged).
9. Witness: witness_1923: nonce-distinct requests, cross-opening fails. Single canonical path by design (common-path
   requirement); heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-leg — request_nonce_hiding_drop_NEGATIVE: input-only commitment replays across nonces; identity leaks encoding. No declared field silently
    inert; every load-bearing field is shown or its residue stated.
11. Composition and imports: 1921 encodeWeights; 1890 identityCommitment; 1902 context bridge (requestContext1902). Method: manual proof-term reading
    plus scoped compile under shared lock, qualified `#print axioms`
    only propext/Classical.choice/Quot.sound (or none); linear Wave VI
    chain 1921->1928 importing Wave II 1893 (hence 1890-1892).
    Rewire: 1921 imports CryptographicAssumptionRegistry1896 (hence
    1895 composition/domain separation) and ContextBindingAndAntiReplay1902;
    bridges at 1923 (1902 context), 1925 (1891-1893 non-instance) and
    1928 (1895/1896 legs). No V->VI edge: Wave V is a parallel layer,
    not owed to VI.
12. Representational limitations: Private-input hiding OPEN (registered, not discharged). Excluded attributes borne by
    affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: weights/tokens/outputs are Nat model
    units with no exchange rate to real model parameters or text;
    encodings and semantics codes carry no security parameter.
    No ledger entry claimed.
14. Revision procedure (in-model): version bump changes identity and
    commitment (1922); nonce/purpose change rejects replay (1923);
    semantics change changes the statement proved (1924/1925).
15. Revision procedure (research): definitions revisable by programme
    owner under ROIE Sections 7.2/9.7/11 with downstream re-audit and
    four tests re-run; decision record: Wave VI rebuild follows
    recovered governing plan; reversal criterion is governing-plan
    change by shehzad.
16. Empirical claim made: none — no empirical claim made. FlashProve
    figures in the plan are not reproduced or relied on.
17. Representational-adequacy requirements: adequacy would require a
    concrete proof system's assumption registry, error bounds,
    measured prover/verifier costs, numerical-semantics fidelity and
    substitution/tamper/replay tests showing the named distinctions;
    revision trigger is evidence a stage distinction cannot represent
    a real inference-execution state. No falsifier invented for
    in-model results.
18. Changed statements: programme-level restatement — Wave VI follows
    the recovered-plan objectives; label PARTIAL, no upgrade.
    Baseline 2026-12-19.

## Supplied vs derived (explicit) and rewire bridges

Supplied: the request (tokens, nonce, purpose code), the
commitment randomness, and -- for the Stage 1902 bridge -- the
verifier and rule version, which the request does not carry and
which are therefore named supplied legs of `requestContext1902`,
not derived. Derived: `encodeRequest`, the commitment and its
opening failures under input/nonce/purpose change, the bridged
context, the sealed proof `requestBoundProof1902`, and its
verification in its own context (Stage 1902 `bound_completeness`
composed in `input_request_context_bridge1923`). Not derived:
private-input hiding (identity commitment leaks the encoding).
Bridge tests: `witness_bridge1923` (replay across nonce/purpose
rejected), `request_context_verifier_drop_NEGATIVE` (dropping the
supplied verifier leg replays across verifiers),
`request_context_not_supplied_hollow` (nonce/purpose flips flip
the context).
