/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MilestoneEvidenceAndPayment1958
import PrivacyPreservingGateCapstone1912

/-!
# Stage 1959 — ESCPrivacyPreservingTransaction1959 (PARTIAL)

**Status: PARTIAL.**

Plan confirmation (FULL_PLAN_1881_1960, Wave X 1953-1960, read in full):
1953 asset provenance credential; 1954 private ownership; 1955 collateral;
1956 income/capacity; 1957 versioned contract compliance with Shariah scope
limit (formal rulebook version only, never universal acceptance); 1958
milestone evidence to payment; 1959 ESC transaction integration; 1960
capstone = Demonstration 3, one dated productive-finance transaction.
Label: PARTIAL ONLY. Counts unchanged 0/2/10. Local rewire only:
no push/CI/merge/publish. Originals remain in workspace/drafts-1953-1960.

## Semantic specification (ROIE Section 12, 18 fields)
1. Phenomenon: event, evidence, recognised state, rights, proof and contract execution integrated on one transaction
2. Ontologies and relation: ESC Stage 1060 ontology composed with Stages 1953-1958; recognised state is `Finset ℕ` as in `EscPrimitives`; relation `composition` where a prior
   theorem is applied in a proof term, otherwise `single`. Registry:
   UNVERSIONED — registry debt (no invented tag).
3. Context: none specified — abstract model; no claim about any real
   jurisdiction, institution, issuer, contract or period.
4. Definitions: `Transaction`, `Executed`. Stipulative as code; constitutive only inside the
   modelled rule system, never for a real institution.
5. Results inventory: (a) headline `executed_spec`; (b) `settlement_bridge`; (c) NEGATIVE `unrecognised_NEGATIVE`. All PARTIAL as a stage; NEGATIVE entries
   labelled NEGATIVE; cryptographic soundness/zero-knowledge OPEN.
   Rewire bridge results (2026-12-19): `executed_gate_bridge`, `bridge_witness_1959`, `bridge_unrecognised_NEGATIVE`, `bridge_not_supplied_hollow`.
6. Validity domain: institutional/epistemic inside the model only;
   material and normative validity NOT established (non-collapse).
7. ROIE layers: recognition/evidence and institutional gate layers;
   material layer explicitly not covered; invariants by construction:
   recognition does not establish existence or truth.
8. Assumptions: recognised state supplied by the institution; rights are the derived ESC obligation, not a real legal right. Supplied outcomes are named, never derived
   silently; each supplied field keeps the stage PARTIAL.
9. Witness: the Stage 1958 witness transaction, recognised state {100}. Headline applied in the witness statement.
10. NEGATIVEs: event not recognised (kind a): evidence and proof alone execute nothing. Kind (a) dropped-hypothesis unless stated.
11. Composition and imports: `Stage1958.payment_spec`,
   `Stage1958.esc_triggered_payment`, `EscPrimitives.settle_of` (kept);
   rewire imports `PrivacyPreservingGateCapstone1912`.
   `gateOutcomeOf`/`executed_gate_bridge` compose 1909
   `gateDecisionFromProof` (lawful request, exact version from the
   1957/1958 bridge, 1904 proof validity, canonical policy) and the
   1912 capstone headline. Gate approval alone does not execute:
   recognition leg remains load-bearing (NEGATIVE below).
12. Representational limitations: no finality, dispute or appeal mechanism in-model (Stages 1945-1952 territory, not claimed here).
13. Translation and loss audit: the gate outcome translates lawful
   request, exact version, proof validity and policy into one
   `GateOutcome`; it does not translate recognised state, milestone
   evidence or ESC settlement, which stay on the 1958/1959 side.
14. Revision procedure (in-model): none — absence disclosed;
    contestability inside the model is not established.
15. Revision procedure (research): revise only with re-audit of every
    downstream stage 1953-1960 and label re-check; no ontology decision
    recorded beyond composition over juxtaposition.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: a concrete credential/proof
    implementation with measured soundness and leakage would be required
    before any adequacy claim; revision trigger is such an implementation
    disagreeing with these relations.
18. Changed statements: rewire 2026-12-19 — module renamed with stage
   suffix, moved to rebuild1953-1960, imports repointed to Waves I-IX/main
   and bridge theorems added (fields 5/11/13); original headline,
   witness and NEGATIVE statements unchanged. Baseline 2026-12-19.

Four tests: positive witness applying headline; same-model NEGATIVE
dropping one named hypothesis; composition applying an earlier theorem;
hollow test — conclusions are derived bounds/equalities, not a supplied
field restated. Qualified axiom audits close the file.
-/
namespace Stage1959

structure Transaction where
  milestone : Stage1958.Milestone
  recognised : Finset ℕ

/-- Execution: payment due under Stage 1958 on this recognised state. -/
def Executed (t : Transaction) : Prop :=
  Stage1958.PaymentDue t.milestone t.recognised

theorem executed_spec {t : Transaction} (h : Executed t) :
    t.milestone.evidence.authorised = true ∧
    t.milestone.event.id ∈ t.recognised ∧
    t.milestone.terms.claimedVersion = t.milestone.terms.rulebook.version :=
  ⟨(Stage1958.payment_spec h).2.1, (Stage1958.payment_spec h).2.2.1,
   (Stage1958.payment_spec h).1⟩

/-- Rights leg: settling the triggered obligation pays the contract amount
    between the contract parties and names the milestone event. -/
theorem settlement_bridge {t : Transaction} (h : Executed t)
    {o : EscPrimitives.Obligation ℕ}
    (ho : o ∈ EscPrimitives.triggered t.milestone.contract
      [t.milestone.event] t.recognised) :
    (EscPrimitives.settle o).amount = t.milestone.contract.amount ∧
    (EscPrimitives.settle o).payer = t.milestone.contract.payer ∧
    (EscPrimitives.settle o).source ∈ t.recognised := by
  have htrig := Stage1958.esc_triggered_payment h ho
  have hset := EscPrimitives.settle_of o
  exact ⟨by rw [hset.2.2.1, htrig.2.2.1], by rw [hset.1, htrig.1],
    by rw [hset.2.2.2]; exact htrig.2.2.2⟩

def witnessTx : Transaction := ⟨Stage1958.witnessMilestone, {100}⟩

theorem witness_executed : Executed witnessTx := Stage1958.witness_due

theorem witness_headline :
    witnessTx.milestone.evidence.authorised = true ∧
    witnessTx.milestone.event.id ∈ witnessTx.recognised ∧
    witnessTx.milestone.terms.claimedVersion =
      witnessTx.milestone.terms.rulebook.version :=
  executed_spec witness_executed

/-- NEGATIVE (dropped recognition): same evidence, proof and contract,
    empty recognised state — nothing executes. Recognition, not the
    proof alone, creates the duty inside the ESC rule system. -/
theorem unrecognised_NEGATIVE :
    ¬ Executed ⟨Stage1958.witnessMilestone, ∅⟩ := by
  intro h
  exact absurd (Stage1958.payment_spec h).2.2.1 (by decide)

/-- Rewire bridge to the Stage 1912 gate: the five-outcome gate
    decision for this transaction's terms, from lawful request, exact
    rule version, Stage 1904 proof validity and canonical policy.
    Recognised state and settlement do not enter this outcome. -/
def gateOutcomeOf (t : Transaction) :
    InstitutionalAccessControl.GateOutcome :=
  PrivacyGate.gateDecisionFromProof
    (PrivacyGate.minimumDisclosureAccepted
      PrivacyGate.canonicalProofRequest)
    (PrivacyGate.exactVersionCheck
      (Stage1957.gateSpecOf t.milestone.terms)
      (Stage1957.requestOf t.milestone.terms)
      (Stage1957.contextOf t.milestone.terms))
    (PrivacyGate.proofValidFor PrivateEligibility.witnessCred)
    PrivacyGate.canonicalPolicy

/-- Bridge headline: an executed transaction's gate decision is
    approved, composing the 1958 exact-version bridge, 1909 proof
    validity and the lawful-request leg of the 1912 witness. -/
theorem executed_gate_bridge {t : Transaction} (h : Executed t) :
    gateOutcomeOf t =
      InstitutionalAccessControl.GateOutcome.approved ∧
    t.milestone.event.id ∈ t.recognised := by
  have hexact := (Stage1958.payment_exact_version_bridge h).1
  have hlawful := PrivacyGate.witness_1912.2.1
  have hproof := PrivacyGate.witness_1909.2.2.2
  refine ⟨?_, (executed_spec h).2.1⟩
  unfold gateOutcomeOf PrivacyGate.gateDecisionFromProof
  simp [hlawful, hexact, hproof, PrivacyGate.canonicalPolicy]

/-- Bridge witness composing the 1912 capstone headline. -/
theorem bridge_witness_1959 :
    gateOutcomeOf witnessTx =
      InstitutionalAccessControl.GateOutcome.approved ∧
    PrivacyGate.canonicalGateOutcome =
      InstitutionalAccessControl.GateOutcome.approved :=
  ⟨(executed_gate_bridge witness_executed).1,
   PrivacyGate.privacyPreservingGateCapstone1912_PARTIAL.1⟩

/-- Bridge NEGATIVE (dropped hypothesis: recognition): the gate
    decision is approved on the same terms, yet with an empty
    recognised state nothing executes. Gate approval alone creates
    no ESC duty. -/
theorem bridge_unrecognised_NEGATIVE :
    gateOutcomeOf ⟨Stage1958.witnessMilestone, ∅⟩ =
      InstitutionalAccessControl.GateOutcome.approved ∧
    ¬ Executed ⟨Stage1958.witnessMilestone, ∅⟩ :=
  ⟨(executed_gate_bridge witness_executed).1,
   unrecognised_NEGATIVE⟩

/-- Bridge hollow audit: withdrawing the facility flips the gate
    outcome to conditional while the transaction still executes, so
    neither outcome is a supplied field of the other. Composes the
    1912 capstone conditional leg. -/
theorem bridge_not_supplied_hollow :
    Executed witnessTx ∧
    PrivacyGate.gateDecisionFromProof true true
        (PrivacyGate.proofValidFor PrivateEligibility.witnessCred)
        { PrivacyGate.canonicalPolicy with
          facilityAvailable := false } =
      InstitutionalAccessControl.GateOutcome.conditional :=
  ⟨witness_executed,
   PrivacyGate.privacyPreservingGateCapstone1912_PARTIAL
     |>.2.2.2.2.2.2.1⟩

end Stage1959

#print axioms Stage1959.executed_spec
#print axioms Stage1959.settlement_bridge
#print axioms Stage1959.witness_headline
#print axioms Stage1959.unrecognised_NEGATIVE
#print axioms Stage1959.executed_gate_bridge
#print axioms Stage1959.bridge_witness_1959
#print axioms Stage1959.bridge_unrecognised_NEGATIVE
#print axioms Stage1959.bridge_not_supplied_hollow
