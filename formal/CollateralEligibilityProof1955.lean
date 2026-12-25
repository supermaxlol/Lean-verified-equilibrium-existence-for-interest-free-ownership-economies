/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PrivateOwnershipProof1954
import PredicateEligibilityProof1899

/-!

**Status: PARTIAL.**
# Stage 1955 — CollateralEligibilityProof1955 (PARTIAL)

Plan confirmation (FULL_PLAN_1881_1960, Wave X 1953-1960, read in full):
1953 asset provenance credential; 1954 private ownership; 1955 collateral;
1956 income/capacity; 1957 versioned contract compliance with Shariah scope
limit (formal rulebook version only, never universal acceptance); 1958
milestone evidence to payment; 1959 ESC transaction integration; 1960
capstone = Demonstration 3, one dated productive-finance transaction.
Label: PARTIAL ONLY. Counts unchanged 0/2/10. Local rewire only:
no push/CI/merge/publish. Originals remain in workspace/drafts-1953-1960.

## Semantic specification (ROIE Section 12, 18 fields)
1. Phenomenon: collateral condition without exposing unrelated assets
2. Ontologies and relation: Stage 1954 ownership ontology; exact overlap with existing `CollateralConstraint` (borrowing bound from pledged land) and `ClaimPriorityAndAssetEncumbrance` (prior claims) named, not duplicated; relation `composition` where a prior
   theorem is applied in a proof term, otherwise `single`. Registry:
   UNVERSIONED — registry debt (no invented tag).
3. Context: none specified — abstract model; no claim about any real
   jurisdiction, institution, issuer, contract or period.
4. Definitions: `CollateralClaim`, `Coverage`, `Eligible`. Stipulative as code; constitutive only inside the
   modelled rule system, never for a real institution.
5. Results inventory: (a) headline `eligible_spec`; (b) `eligible_view`; (c) NEGATIVEs `encumbered_NEGATIVE`, `shortfall_NEGATIVE`. All PARTIAL as a stage; NEGATIVE entries
   labelled NEGATIVE; cryptographic soundness/zero-knowledge OPEN.
   Rewire bridge results (2026-12-19): `eligible_predicate_bridge`, `bridge_witness_1955`, `bridge_encumbered_NEGATIVE`, `bridge_not_supplied_hollow`.
6. Validity domain: institutional/epistemic inside the model only;
   material and normative validity NOT established (non-collapse).
7. ROIE layers: recognition/evidence and institutional gate layers;
   material layer explicitly not covered; invariants by construction:
   recognition does not establish existence or truth.
8. Assumptions: value, haircut, prior claim and required coverage supplied; valuation truth OPEN. Supplied outcomes are named, never derived
   silently; each supplied field keeps the stage PARTIAL.
9. Witness: value 100, haircut 20, prior claim 10, required 60. Headline applied in the witness statement.
10. NEGATIVEs: prior encumbrance dropped from the calculation (kind a); shortfall. Kind (a) dropped-hypothesis unless stated.
11. Composition and imports: `Stage1954.proof_spec` in `eligible_spec`;
   rewire imports `PredicateEligibilityProof1899`. Bridge
   `collateralCredOf` encodes net coverage as the `Attr.balance`
   attribute; `eligible_predicate_bridge` composes 1899
   `predicateView_result_iff` and 1898 disclosure exclusion.
12. Representational limitations: no price formation, liquidation, or legal enforceability; coverage is arithmetic on supplied values.
13. Translation and loss audit: only net coverage crosses as a
   balance attribute; value, haircut and prior claim separately, and
   the ownership portfolio, stay private-side. Predicate view reveals
   threshold and Boolean only.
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
namespace Stage1955

structure CollateralClaim where
  ownership : Stage1954.OwnershipProof
  value : Nat
  haircut : Nat
  priorClaim : Nat
  required : Nat

/-- Net coverage after haircut and prior encumbrance. -/
def Coverage (c : CollateralClaim) : Nat := c.value - c.haircut - c.priorClaim

def Eligible (c : CollateralClaim) : Prop :=
  Stage1954.Valid c.ownership ∧ c.required ≤ Coverage c

theorem eligible_spec {c : CollateralClaim} (h : Eligible c) :
    c.ownership.credential.authorised = true ∧ c.required ≤ Coverage c ∧
    c.ownership.threshold ≤
      Stage1954.shareOf c.ownership.portfolio c.ownership.asset :=
  ⟨(Stage1954.proof_spec h.1).1, h.2, (Stage1954.proof_spec h.1).2.1⟩

theorem eligible_view {c : CollateralClaim} (h : Eligible c) :
    (Stage1954.viewOf c.ownership.portfolio c.ownership.asset
      c.ownership.threshold).thresholdMet = true :=
  (Stage1954.proof_spec h.1).2.2

def witnessClaim : CollateralClaim :=
  ⟨Stage1954.witnessProof, 100, 20, 10, 60⟩

theorem witness_eligible : Eligible witnessClaim :=
  ⟨Stage1954.witness_valid, by decide⟩

theorem witness_headline :
    witnessClaim.ownership.credential.authorised = true ∧
    60 ≤ Coverage witnessClaim ∧
    25 ≤ Stage1954.shareOf Stage1954.witnessPortfolio 7 :=
  eligible_spec witness_eligible

/-- NEGATIVE (dropped encumbrance): gross value suffices, net does not. -/
theorem encumbered_NEGATIVE :
    ∃ c : CollateralClaim, Stage1954.Valid c.ownership ∧
      c.required ≤ c.value - c.haircut ∧ ¬ Eligible c :=
  ⟨⟨Stage1954.witnessProof, 100, 20, 50, 60⟩, Stage1954.witness_valid,
   by decide, by intro h; exact absurd h.2 (by decide)⟩

theorem shortfall_NEGATIVE : ¬ Eligible ⟨Stage1954.witnessProof, 50, 20, 10, 60⟩ := by
  intro h; exact absurd h.2 (by decide)

/-- Rewire bridge to Stage 1899: net coverage as the private
    `Attr.balance` attribute. Value, haircut and prior claim do not
    cross separately. -/
def collateralCredOf (c : CollateralClaim) :
    PrivateEligibility.Credential :=
  ⟨7, c.ownership.credential.evidence.issuer, 11, 2,
   PrivateEligibility.publicKeyOf 42,
   [(PrivateEligibility.Attr.balance, Coverage c),
    (PrivateEligibility.Attr.govId, 999111)]⟩

/-- Bridge headline: eligible collateral gives an accepting 1899
    predicate view at the required coverage and never discloses the
    government id. Composes 1899 `predicateView_result_iff`. -/
theorem eligible_predicate_bridge {c : CollateralClaim}
    (h : Eligible c) :
    (PrivateEligibility.predicateView (collateralCredOf c)
      ⟨PrivateEligibility.Attr.balance, c.required⟩).result =
        true ∧
    ∀ v : Nat, (PrivateEligibility.Attr.govId, v) ∉
      PrivateEligibility.disclose [PrivateEligibility.Attr.balance]
        (collateralCredOf c).attrs := by
  refine ⟨PrivateEligibility.predicateView_result_iff _ _ |>.mpr ?_,
    fun v => PrivateEligibility.disclose_excludes_unpermitted
      _ _ _ _ (by decide)⟩
  unfold PrivateEligibility.predicateHolds
  simp [collateralCredOf, PrivateEligibility.lookupAttr,
    (eligible_spec h).2.1]

/-- Bridge witness: coverage 70 against required 60. -/
theorem bridge_witness_1955 :
    (PrivateEligibility.predicateView (collateralCredOf witnessClaim)
      ⟨PrivateEligibility.Attr.balance, 60⟩).result = true :=
  (eligible_predicate_bridge witness_eligible).1

/-- Bridge NEGATIVE (dropped hypothesis: encumbrance): gross value
    suffices, net coverage does not; the predicate view rejects and
    the claim is ineligible. -/
theorem bridge_encumbered_NEGATIVE :
    Stage1954.Valid Stage1954.witnessProof ∧
    (PrivateEligibility.predicateView
      (collateralCredOf ⟨Stage1954.witnessProof, 100, 20, 50, 60⟩)
      ⟨PrivateEligibility.Attr.balance, 60⟩).result = false ∧
    ¬ Eligible ⟨Stage1954.witnessProof, 100, 20, 50, 60⟩ :=
  ⟨Stage1954.witness_valid, by decide,
   by intro h; exact absurd h.2 (by decide)⟩

/-- Bridge hollow audit: different value/haircut pairs with the same
    net coverage give the same bridged credential and predicate view;
    the outcome is computed from coverage, not supplied. -/
theorem bridge_not_supplied_hollow :
    collateralCredOf witnessClaim =
      collateralCredOf ⟨Stage1954.witnessProof, 110, 30, 10, 60⟩ ∧
    witnessClaim ≠ ⟨Stage1954.witnessProof, 110, 30, 10, 60⟩ :=
  ⟨rfl, by
    intro h
    have hv := congrArg CollateralClaim.value h
    simp [witnessClaim] at hv⟩

end Stage1955

#print axioms Stage1955.eligible_spec
#print axioms Stage1955.witness_headline
#print axioms Stage1955.encumbered_NEGATIVE
#print axioms Stage1955.eligible_predicate_bridge
#print axioms Stage1955.bridge_witness_1955
#print axioms Stage1955.bridge_encumbered_NEGATIVE
#print axioms Stage1955.bridge_not_supplied_hollow
