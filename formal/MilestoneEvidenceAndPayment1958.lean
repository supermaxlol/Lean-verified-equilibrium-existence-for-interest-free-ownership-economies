/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import VersionedContractComplianceProof1957
import EscPrimitives

/-!
# Stage 1958 — MilestoneEvidenceAndPayment1958 (PARTIAL)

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
1. Phenomenon: verified milestone connected to contractual payment condition
2. Ontologies and relation: Stage 1953 credential + Stage 1957 contract composed with ESC Stage 1060 `EscPrimitives` (Event/Contract/Obligation/triggered/settle); relation `composition` where a prior
   theorem is applied in a proof term, otherwise `single`. Registry:
   UNVERSIONED — registry debt (no invented tag).
3. Context: none specified — abstract model; no claim about any real
   jurisdiction, institution, issuer, contract or period.
4. Definitions: `Milestone`, `PaymentDue`, bridge to `EscPrimitives.Obligation`. Stipulative as code; constitutive only inside the
   modelled rule system, never for a real institution.
5. Results inventory: (a) headline `payment_spec`; (b) `esc_obligation_bridge`, `esc_triggered_payment`; (c) NEGATIVE `unverified_NEGATIVE`. All PARTIAL as a stage; NEGATIVE entries
   labelled NEGATIVE; cryptographic soundness/zero-knowledge OPEN.
   Rewire bridge results (2026-12-19): `payment_exact_version_bridge`, `bridge_witness_1958`, `bridge_unverified_NEGATIVE`, `bridge_not_supplied_hollow`.
6. Validity domain: institutional/epistemic inside the model only;
   material and normative validity NOT established (non-collapse).
7. ROIE layers: recognition/evidence and institutional gate layers;
   material layer explicitly not covered; invariants by construction:
   recognition does not establish existence or truth.
8. Assumptions: milestone evidence supplied as a Stage 1953 credential; payment amount/parties from the ESC contract, derived obligation via `EscPrimitives.triggered`. Supplied outcomes are named, never derived
   silently; each supplied field keeps the stage PARTIAL.
9. Witness: milestone at date 20, amount 45, payer 1 payee 2. Headline applied in the witness statement.
10. NEGATIVEs: unverified (unauthorised) milestone evidence (kind a). Kind (a) dropped-hypothesis unless stated.
11. Composition and imports: `Stage1957.compliant_spec` and
   `EscPrimitives.triggered_source` in proof terms (kept);
   `payment_exact_version_bridge` composes the 1957 rewire bridge to
   1908 exact-version verification on the same terms.
12. Representational limitations: no real-world milestone inspection; recognition is not occurrence (ESC boundary kept).
13. Translation and loss audit: ESC obligation bridge is
   field-for-field; the exact-version bridge translates only the
   version number into the 1908 check, not milestone evidence or
   payment terms.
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
namespace Stage1958

structure Milestone where
  terms : Stage1957.ContractTerms
  evidence : Stage1953.AssetCredential
  verifiedAt : ℕ
  contract : EscPrimitives.Contract ℕ ℕ
  event : EscPrimitives.Event ℕ

/-- Payment is due only on a compliant contract, accepted milestone
    evidence, and an ESC trigger event recognised in the state. -/
def PaymentDue (m : Milestone) (recognised : Finset ℕ) : Prop :=
  Stage1957.Compliant m.terms ∧ Stage1953.Accepted m.evidence m.verifiedAt ∧
  EscPrimitives.Fires m.contract recognised m.event

theorem payment_spec {m : Milestone} {recognised : Finset ℕ}
    (h : PaymentDue m recognised) :
    m.terms.claimedVersion = m.terms.rulebook.version ∧
    m.evidence.authorised = true ∧ m.event.id ∈ recognised ∧
    m.event.kind = m.contract.trigger :=
  ⟨(Stage1957.compliant_spec h.1).1, (Stage1953.accepted_spec h.2.1).2.1,
   h.2.2.1, h.2.2.2⟩

/-- Exact ESC overlap: the due payment is the ESC obligation of the
    contract at the milestone event, field for field. -/
theorem esc_obligation_bridge (m : Milestone) :
    EscPrimitives.oblig m.contract m.event =
      ⟨m.contract.payer, m.contract.payee, m.contract.amount, m.event.id⟩ := rfl

/-- Composition with ESC: every triggered obligation on the recognised
    history carries the contract parties, amount and a recognised source. -/
theorem esc_triggered_payment {m : Milestone} {recognised : Finset ℕ}
    (h : PaymentDue m recognised) {o : EscPrimitives.Obligation ℕ}
    (ho : o ∈ EscPrimitives.triggered m.contract [m.event] recognised) :
    o.payer = m.contract.payer ∧ o.payee = m.contract.payee ∧
    o.amount = m.contract.amount ∧ o.source ∈ recognised := by
  have _hdue := payment_spec h
  obtain ⟨e, -, hid, -, rfl⟩ := EscPrimitives.triggered_source ho
  exact ⟨rfl, rfl, rfl, hid⟩

def witnessMilestone : Milestone :=
  ⟨Stage1957.witnessTerms, Stage1953.witnessCred, 20, ⟨1, 2, 9, 45⟩, ⟨100, 20, 9⟩⟩

theorem witness_due : PaymentDue witnessMilestone {100} :=
  ⟨Stage1957.witness_compliant, Stage1953.witness_accepted, by decide, rfl⟩

theorem witness_headline :
    witnessMilestone.terms.claimedVersion =
      witnessMilestone.terms.rulebook.version ∧
    witnessMilestone.evidence.authorised = true ∧
    witnessMilestone.event.id ∈ ({100} : Finset ℕ) ∧
    witnessMilestone.event.kind = witnessMilestone.contract.trigger :=
  payment_spec witness_due

/-- NEGATIVE (dropped verification): unauthorised milestone evidence
    creates no payment duty, contract and event unchanged. -/
theorem unverified_NEGATIVE :
    ¬ PaymentDue ⟨Stage1957.witnessTerms,
        ⟨⟨7, 9, 10, true, 2⟩, false, 10, 30, true⟩, 20, ⟨1, 2, 9, 45⟩,
        ⟨100, 20, 9⟩⟩ {100} := by
  intro h; exact Bool.noConfusion (Stage1953.accepted_spec h.2.1).2.1

/-- Rewire bridge: payment due on compliant terms passes the 1908
    exact-version check for those terms, composing the Stage 1957
    bridge, and the milestone event is recognised. -/
theorem payment_exact_version_bridge {m : Milestone}
    {recognised : Finset ℕ} (h : PaymentDue m recognised) :
    PrivacyGate.exactVersionCheck (Stage1957.gateSpecOf m.terms)
        (Stage1957.requestOf m.terms)
        (Stage1957.contextOf m.terms) = true ∧
    m.event.id ∈ recognised :=
  ⟨(Stage1957.compliant_exact_version_bridge h.1).1,
   (payment_spec h).2.2.1⟩

/-- Bridge witness on the dated tuple, ESC composition kept. -/
theorem bridge_witness_1958 :
    PrivacyGate.exactVersionCheck
        (Stage1957.gateSpecOf witnessMilestone.terms)
        (Stage1957.requestOf witnessMilestone.terms)
        (Stage1957.contextOf witnessMilestone.terms) = true ∧
    witnessMilestone.event.id ∈ ({100} : Finset ℕ) :=
  payment_exact_version_bridge witness_due

/-- Bridge NEGATIVE (dropped hypothesis: verified evidence): the
    exact-version leg passes on the same terms, yet unauthorised
    milestone evidence creates no payment duty. -/
theorem bridge_unverified_NEGATIVE :
    PrivacyGate.exactVersionCheck
        (Stage1957.gateSpecOf Stage1957.witnessTerms)
        (Stage1957.requestOf Stage1957.witnessTerms)
        (Stage1957.contextOf Stage1957.witnessTerms) = true ∧
    ¬ PaymentDue ⟨Stage1957.witnessTerms,
        ⟨⟨7, 9, 10, true, 2⟩, false, 10, 30, true⟩, 20,
        ⟨1, 2, 9, 45⟩, ⟨100, 20, 9⟩⟩ {100} :=
  ⟨Stage1957.bridge_witness_1957.1, unverified_NEGATIVE⟩

/-- Bridge hollow audit: identical terms, event and recognised state;
    flipping evidence authority flips payment due, so the duty is not
    a supplied field of the terms. -/
theorem bridge_not_supplied_hollow :
    PaymentDue witnessMilestone {100} ∧
    ¬ PaymentDue ⟨Stage1957.witnessTerms,
        ⟨⟨7, 9, 10, true, 2⟩, false, 10, 30, true⟩, 20,
        ⟨1, 2, 9, 45⟩, ⟨100, 20, 9⟩⟩ {100} :=
  ⟨witness_due, unverified_NEGATIVE⟩

end Stage1958

#print axioms Stage1958.payment_spec
#print axioms Stage1958.esc_triggered_payment
#print axioms Stage1958.witness_headline
#print axioms Stage1958.unverified_NEGATIVE
#print axioms Stage1958.payment_exact_version_bridge
#print axioms Stage1958.bridge_witness_1958
#print axioms Stage1958.bridge_unverified_NEGATIVE
#print axioms Stage1958.bridge_not_supplied_hollow
