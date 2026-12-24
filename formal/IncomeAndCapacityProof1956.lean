/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CollateralEligibilityProof1955
import RangeAndThresholdProof1900

/-!
# Stage 1956 — IncomeAndCapacityProof1956 (PARTIAL)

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
1. Phenomenon: income/repayment-capacity condition without exact financial records
2. Ontologies and relation: Stage 1900 range/threshold ontology (plan) composed with Stage 1955 eligibility; relation `composition` where a prior
   theorem is applied in a proof term, otherwise `single`. Registry:
   UNVERSIONED — registry debt (no invented tag).
3. Context: none specified — abstract model; no claim about any real
   jurisdiction, institution, issuer, contract or period.
4. Definitions: `CapacityClaim`, `CapacityView`, `CapacityValid`. Stipulative as code; constitutive only inside the
   modelled rule system, never for a real institution.
5. Results inventory: (a) headline `capacity_spec`; (b) `view_income_independent`; (c) NEGATIVE `obligations_NEGATIVE`. All PARTIAL as a stage; NEGATIVE entries
   labelled NEGATIVE; cryptographic soundness/zero-knowledge OPEN.
   Rewire bridge results (2026-12-19): `capacity_range_bridge`, `bridge_witness_1956`, `bridge_obligations_NEGATIVE`, `bridge_not_supplied_hollow`.
6. Validity domain: institutional/epistemic inside the model only;
   material and normative validity NOT established (non-collapse).
7. ROIE layers: recognition/evidence and institutional gate layers;
   material layer explicitly not covered; invariants by construction:
   recognition does not establish existence or truth.
8. Assumptions: income, obligations, required payment supplied; income truth and stability OPEN. Supplied outcomes are named, never derived
   silently; each supplied field keeps the stage PARTIAL.
9. Witness: income 90, obligations 30, required 50, beside Stage 1955 witness. Headline applied in the witness statement.
10. NEGATIVEs: obligations ignored (kind a). Kind (a) dropped-hypothesis unless stated.
11. Composition and imports: `Stage1955.eligible_spec` in
   `capacity_spec`; rewire imports `RangeAndThresholdProof1900`.
   Bridge `capacityCredOf` encodes exact income as the `Attr.income`
   attribute (private side only); `capacity_range_bridge` composes
   1900 `rangeView_result_iff` with `capacity_spec`.
12. Representational limitations: no household budget derivation from the dated path; capacity is one-period arithmetic, PARTIAL.
13. Translation and loss audit: exact income crosses only into the
   private attribute list; the 1900 range view and the 1956 view both
   reveal bounds/Boolean, never the exact income. Obligations enter
   through the lower bound, not as a disclosed attribute.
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
namespace Stage1956

structure CapacityClaim where
  collateral : Stage1955.CollateralClaim
  income : Nat
  obligations : Nat
  requiredPayment : Nat

/-- Verifier view: required payment and one Boolean, never exact income. -/
structure CapacityView where
  requiredPayment : Nat
  capacityMet : Bool
deriving DecidableEq

def viewOf (c : CapacityClaim) : CapacityView :=
  ⟨c.requiredPayment, decide (c.requiredPayment + c.obligations ≤ c.income)⟩

def CapacityValid (c : CapacityClaim) : Prop :=
  Stage1955.Eligible c.collateral ∧ c.requiredPayment + c.obligations ≤ c.income

theorem capacity_spec {c : CapacityClaim} (h : CapacityValid c) :
    c.collateral.required ≤ Stage1955.Coverage c.collateral ∧
    c.requiredPayment ≤ c.income ∧ (viewOf c).capacityMet = true := by
  refine ⟨(Stage1955.eligible_spec h.1).2.1, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) h.2
  · simp [viewOf, h.2]

/-- Two different exact incomes above the bound give the same view. -/
theorem view_income_independent {c d : CapacityClaim}
    (hreq : c.requiredPayment = d.requiredPayment)
    (hc : c.requiredPayment + c.obligations ≤ c.income)
    (hd : d.requiredPayment + d.obligations ≤ d.income) :
    viewOf c = viewOf d := by
  unfold viewOf
  rw [decide_eq_true_eq.mpr hc, decide_eq_true_eq.mpr hd, hreq]

def witnessClaim : CapacityClaim := ⟨Stage1955.witnessClaim, 90, 30, 50⟩

theorem witness_valid : CapacityValid witnessClaim :=
  ⟨Stage1955.witness_eligible, by decide⟩

theorem witness_headline :
    60 ≤ Stage1955.Coverage Stage1955.witnessClaim ∧ 50 ≤ 90 ∧
    (viewOf witnessClaim).capacityMet = true :=
  capacity_spec witness_valid

/-- NEGATIVE (dropped obligations): income covers payment alone, not both. -/
theorem obligations_NEGATIVE :
    ∃ c : CapacityClaim, Stage1955.Eligible c.collateral ∧
      c.requiredPayment ≤ c.income ∧ ¬ CapacityValid c :=
  ⟨⟨Stage1955.witnessClaim, 90, 60, 50⟩, Stage1955.witness_eligible, by decide,
   by intro h; exact absurd h.2 (by decide)⟩

/-- Rewire bridge to Stage 1900: exact income as the private
    `Attr.income` attribute. It crosses only private-side; views
    reveal bounds and a Boolean. -/
def capacityCredOf (c : CapacityClaim) :
    PrivateEligibility.Credential :=
  ⟨7, c.collateral.ownership.credential.evidence.issuer, 11, 2,
   PrivateEligibility.publicKeyOf 42,
   [(PrivateEligibility.Attr.income, c.income),
    (PrivateEligibility.Attr.govId, 999111)]⟩

/-- Bridge headline: valid capacity gives an accepting 1900 income
    range view from required payment plus obligations to exact income,
    with the derived payment bound from `capacity_spec`. -/
theorem capacity_range_bridge {c : CapacityClaim}
    (h : CapacityValid c) :
    (PrivateEligibility.rangeView (capacityCredOf c)
      ⟨PrivateEligibility.RangeKind.income,
       c.requiredPayment + c.obligations, c.income⟩).result =
        true ∧
    c.requiredPayment ≤ c.income ∧
    ∀ v : Nat, (PrivateEligibility.Attr.govId, v) ∉
      PrivateEligibility.disclose [PrivateEligibility.Attr.income]
        (capacityCredOf c).attrs := by
  refine ⟨PrivateEligibility.rangeView_result_iff _ _ |>.mpr ?_,
    (capacity_spec h).2.1,
    fun v => PrivateEligibility.disclose_excludes_unpermitted
      _ _ _ _ (by decide)⟩
  unfold PrivateEligibility.rangeHolds
  simp [capacityCredOf, PrivateEligibility.lookupAttr,
    PrivateEligibility.rangeAttr, h.2]

/-- Bridge witness: payment 50 plus obligations 30 within income 90. -/
theorem bridge_witness_1956 :
    (PrivateEligibility.rangeView (capacityCredOf witnessClaim)
      ⟨PrivateEligibility.RangeKind.income, 80, 90⟩).result =
        true :=
  (capacity_range_bridge witness_valid).1

/-- Bridge NEGATIVE (dropped hypothesis: obligations): income covers
    the payment alone, the range view with obligations included
    rejects, and capacity is invalid. -/
theorem bridge_obligations_NEGATIVE :
    Stage1955.Eligible Stage1955.witnessClaim ∧
    (PrivateEligibility.rangeView
      (capacityCredOf ⟨Stage1955.witnessClaim, 90, 60, 50⟩)
      ⟨PrivateEligibility.RangeKind.income, 110, 90⟩).result =
        false ∧
    ¬ CapacityValid ⟨Stage1955.witnessClaim, 90, 60, 50⟩ :=
  ⟨Stage1955.witness_eligible, by decide,
   by intro h; exact absurd h.2 (by decide)⟩

/-- Bridge hollow audit: incomes 90 and 120 above the bound give the
    same capacity view and the same accepting range view at common
    bounds, so neither view determines exact income. -/
theorem bridge_not_supplied_hollow :
    viewOf witnessClaim =
      viewOf ⟨Stage1955.witnessClaim, 120, 30, 50⟩ ∧
    PrivateEligibility.rangeView (capacityCredOf witnessClaim)
        ⟨PrivateEligibility.RangeKind.income, 80, 200⟩ =
      PrivateEligibility.rangeView
        (capacityCredOf ⟨Stage1955.witnessClaim, 120, 30, 50⟩)
        ⟨PrivateEligibility.RangeKind.income, 80, 200⟩ ∧
    witnessClaim.income ≠
      (⟨Stage1955.witnessClaim, 120, 30, 50⟩ :
        CapacityClaim).income :=
  ⟨view_income_independent rfl (by decide) (by decide), by decide,
   by decide⟩

end Stage1956

#print axioms Stage1956.capacity_spec
#print axioms Stage1956.view_income_independent
#print axioms Stage1956.witness_headline
#print axioms Stage1956.obligations_NEGATIVE
#print axioms Stage1956.capacity_range_bridge
#print axioms Stage1956.bridge_witness_1956
#print axioms Stage1956.bridge_obligations_NEGATIVE
#print axioms Stage1956.bridge_not_supplied_hollow
