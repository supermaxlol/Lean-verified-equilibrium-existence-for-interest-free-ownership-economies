# Stage 1909 — GateDecisionFromProof1909

Module: `GateDecisionFromProof1909.lean` (rebuild1905-1912, Wave IV). Label: **PARTIAL**
(conditional; in-model legs proved, gaps in fields 5/8/12). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged. No repo
edit, push, merge or publish. Superseded index drafts untouched; salvage
0 keep as-is. Plan read full verbatim (FULL_PLAN_1881_1960_RECOVERED.md
Wave IV table, five outcomes, Theorem B, tests table): item confirmed
against task steer.

## Plan spec vs built

- Plan: Derive a gate outcome from valid proof and policy conditions; five outcomes, valid proof does not compel approval.
- Cross-cutting: four tests plus privacy/replay/correlation-facing tests;
  one canonical request/context/credential/receipt path across 1905-1912
  joined to the 1813-1880 gate path and 1897-1904 proof path; honest
  PARTIAL conditional (abstract tag interface, not a concrete scheme);
  proof validity never presented as claim truth, admission, or rule
  legitimacy.
- Built: PolicyConditions, canonicalPolicy, proofValidFor, gateDecisionFromProof (unlawful->referred, version mismatch->pending, invalid proof->denied, human review->referred, verification incomplete->pending, facility outstanding->conditional, else approved), canonicalGateOutcome.
- Headline: gateDecisionFromProof1909_canonical_check_PARTIAL
- Witness (Test A): witness_1909 + five_outcomes_from_proof: canonical approved; all five outcomes exhibited
- NEGATIVE (Test B, same model, named hypothesis dropped): valid_proof_not_must_approve_NEGATIVE: valid proof conditional/pending/referred under policy legs; over-asking referred; version mismatch pending
- Composition (Test C, exact module/theorem): 1907 minimumDisclosureAccepted; 1908 exactVersionCheck; 1904 privateEligibilityAccepted; 1822 outcome_semantics_partition/witness_1822 over 1818 GateOutcome/evaluate. No superseded draft, 0 keep.
- Hollow audit (Test D): gate_decision_not_supplied_hollow: under-age proof invalid and denies; partition leg from 1822. No conclusion is a supplied
  hypothesis, structure field or unfolded definition alone.
- Privacy test: gate_decision_privacy_not_determining: age35 proof valid, identical view, exact age undetermined.
- Remaining gaps: policy conditions supplied not derived; legitimacy of underlying rule Wave IX.

## Semantic specification

1. Phenomenon: Derive a gate outcome from valid proof and policy conditions; five outcomes, valid proof does not compel approval. Title checked against content: module contains
   exactly the objects/results above.
2. Ontologies and relation: PrivacyGate Wave IV ontology joining
   PrivateEligibility (1897-1904) and InstitutionalAccessControl
   (1813-1880) objects by import, `UNVERSIONED — registry debt` (no
   registry identifier invented). Relation: composition on one canonical
   path (field 11); ontologies bridged by named theorems, not identified.
3. Context: none specified — abstract model. No claim about any real
   person, issuer, institution or deployed system may be drawn.
4. Definitions: load-bearing definitions in Built above;
   operational-in-model, stipulative as a model of real gates/proofs.
   Tag arithmetic is an abstract interface, explicitly not a
   cryptographic construction. Name collisions: `ProofRequest`,
   `DecisionReceipt`, `ProofDecisionAppeal` are new Wave IV names in
   namespace PrivacyGate; `GateOutcome`, `Purpose`, `AppealGround` are
   imported 1813-1880 names, `Predicate`, `Credential`, `ProofContext`
   imported 1897-1904 names, none redefined.
5. Results inventory: (a) headline gateDecisionFromProof1909_canonical_check_PARTIAL PROVED-in-model,
   conditional on the tag interface and supplied policy/governance
   inputs; (b) witness; (c) NEGATIVE boundary; (d) hollow theorem;
   (e) privacy test. Stage PARTIAL.
6. Validity domain: Institutional: gate, purpose, rule version, receipt
   and appeal legs in-model. Epistemic: proof establishes the relation
   over recorded attributes, not observation truth. Material: not
   established (attributes are model values). Normative: legitimacy of
   demanding the proof and of the underlying rule OPEN (Wave IX).
   Non-collapse per entry.
7. ROIE layers: institutional and epistemic legs; material/normative
   explicitly separate and not covered.
8. Assumptions: tag interface stands for a real signature/ZK scheme;
   policy conditions, governance structure, snapshot and registry entry
   supplied as named inputs, never presented as derived; stage stays
   PARTIAL. Missing derivations: policy conditions supplied not derived; legitimacy of underlying rule Wave IX.
9. Witness: witness_1909 + five_outcomes_from_proof: canonical approved; all five outcomes exhibited. Single canonical path by design
   (common-path requirement); heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — valid_proof_not_must_approve_NEGATIVE: valid proof conditional/pending/referred under policy legs; over-asking referred; version mismatch pending. No declared field
    silently inert; every request/context/policy/receipt field is shown
    load-bearing or its residue stated.
11. Composition and imports: 1907 minimumDisclosureAccepted; 1908 exactVersionCheck; 1904 privateEligibilityAccepted; 1822 outcome_semantics_partition/witness_1822 over 1818 GateOutcome/evaluate. Method: manual proof-term reading
    plus scoped compile 0 errors / 0 warnings under shared lock,
    qualified `#print axioms` only propext/Classical.choice/Quot.sound
    (or none); linear Wave IV chain 1905->1912 with gate/proof imports.
12. Representational limitations: policy conditions supplied not derived; legitimacy of underlying rule Wave IX. Excluded attributes borne by
    affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: attribute values are Nat model units
    with no exchange rate to real ages/incomes; tag values and purpose
    codes carry no security parameter. No ledger entry claimed.
14. Revision procedure (in-model): rule-version change pends old proofs
    for re-proof (1908/1909); request, receipt and appeal objects are
    revisable only outside this stage; correction path is 1911.
15. Revision procedure (research): definitions revisable by programme
    owner under ROIE Sections 7.2/9.7/11 with downstream re-audit and
    four tests re-run; decision record: Wave IV rebuild follows
    recovered governing plan over superseded index drafts (0 keep);
    reversal criterion is governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require a
    concrete scheme's assumption registry, error bounds, measured
    prover/verifier costs and cross-institution correlation tests
    showing the named distinctions; revision trigger is evidence a
    stage distinction cannot represent a real gate/proof state. No
    falsifier invented for in-model results.
18. Changed statements: programme-level restatement — superseded
    index-based stage 1909 topic replaced by recovered-plan Wave IV
    objective; label PARTIAL retained, no upgrade. Baseline 2026-12-19.
