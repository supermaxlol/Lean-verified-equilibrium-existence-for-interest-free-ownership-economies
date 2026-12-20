# Stage 1926 — OutputTranscriptBinding1926

Module: `OutputTranscriptBinding1926.lean` (rebuild1921-1928, Wave VI). Label: **PARTIAL**
(conditional; in-model legs proved, gaps in fields 5/8/12). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged. No repo
edit, push, merge, CI or publish. Plan read full verbatim
(FULL_PLAN_1881_1960_RECOVERED.md Wave VI table, R_AI relation,
Theorem C, tests table, failure mode 5): item confirmed against task steer.

## Plan spec vs built

- Plan: Bind generated output to the model computation.
- Cross-cutting: four tests; one canonical model/input/semantics/output
  path across 1921-1928; honest PARTIAL conditional (small deterministic
  model, identity commitment interface, recomputing verifier — not a
  concrete ZK inference system); execution proof never presented as
  factual truth, source reliability or sound reasoning.
- Built: OutputTranscript tokens+steps committed; tampered token/steps fail opening.
- Headline: outputTranscriptBinding1926_canonical_check_PARTIAL
- Witness (Test A): witness_1926: transcript commitment differs from tampered; relation holds.
- NEGATIVE (Test B, same model, named leg dropped): transcript_binding_drop_NEGATIVE: constant commitment accepts tampered transcript.
- Composition (Test C, exact module/theorem): 1925 canonicalStatement1925/checkInference; 1890 constantCommitment.
- Hollow audit (Test D): transcript_not_supplied_hollow: token/steps flip flips commitment. No conclusion is a supplied
  hypothesis, structure field or unfolded definition alone.
- Remaining gaps: Multi-token autoregressive/streaming transcript semantics OPEN.

## Semantic specification

1. Phenomenon: Bind generated output to the model computation. Title checked against content: module contains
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
   Multi-token autoregressive/streaming transcript semantics OPEN.
9. Witness: witness_1926: transcript commitment differs from tampered; relation holds. Single canonical path by design (common-path
   requirement); heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-leg — transcript_binding_drop_NEGATIVE: constant commitment accepts tampered transcript. No declared field silently
    inert; every load-bearing field is shown or its residue stated.
11. Composition and imports: 1925 canonicalStatement1925/checkInference; 1890 constantCommitment. Method: manual proof-term reading
    plus scoped compile under shared lock, qualified `#print axioms`
    only propext/Classical.choice/Quot.sound (or none); linear Wave VI
    chain 1921->1928 importing Wave II 1893 (hence 1890-1892).
    Rewire: 1921 imports CryptographicAssumptionRegistry1896 (hence
    1895 composition/domain separation) and ContextBindingAndAntiReplay1902;
    bridges at 1923 (1902 context), 1925 (1891-1893 non-instance) and
    1928 (1895/1896 legs). No V->VI edge: Wave V is a parallel layer,
    not owed to VI.
12. Representational limitations: Multi-token autoregressive/streaming transcript semantics OPEN. Excluded attributes borne by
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

Supplied: the transcript (output tokens, step count) and the
Stage 1890 identity commitment interface. Derived:
`encodeTranscript`, the transcript commitment, its opening, the
equality of the canonical token with the executed output of
1924/1925, and tamper rejection. Not derived: multi-token
autoregressive, streaming and partial-output transcript semantics
-- OPEN; one greedy token with a step count is the in-model case.
Binding is at encoding level and hiding is not claimed.
