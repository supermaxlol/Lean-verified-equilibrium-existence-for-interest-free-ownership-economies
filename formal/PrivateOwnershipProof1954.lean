/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AssetProvenanceCredential1953
import SelectiveDisclosure1898
import RangeAndThresholdProof1900

/-!

**Status: PARTIAL.**
# Stage 1954 — PrivateOwnershipProof1954 (PARTIAL)

Plan confirmation (FULL_PLAN_1881_1960, Wave X 1953-1960, read in full):
1953 asset provenance credential; 1954 private ownership; 1955 collateral;
1956 income/capacity; 1957 versioned contract compliance with Shariah scope
limit (formal rulebook version only, never universal acceptance); 1958
milestone evidence to payment; 1959 ESC transaction integration; 1960
capstone = Demonstration 3, one dated productive-finance transaction.
Label: PARTIAL ONLY. Counts unchanged 0/2/10. Local rewire only:
no push/CI/merge/publish. Originals remain in workspace/drafts-1953-1960.

## Semantic specification (ROIE Section 12, 18 fields)
1. Phenomenon: ownership/share proof without disclosing an entire portfolio
2. Ontologies and relation: Stage 1953 credential ontology composed with a portfolio ontology; relation `composition` where a prior
   theorem is applied in a proof term, otherwise `single`. Registry:
   UNVERSIONED — registry debt (no invented tag).
3. Context: none specified — abstract model; no claim about any real
   jurisdiction, institution, issuer, contract or period.
4. Definitions: `Holding`, `Portfolio`, `shareOf`, `PublicView`, `OwnershipProof`. Stipulative as code; constitutive only inside the
   modelled rule system, never for a real institution.
5. Results inventory: (a) headline `proof_spec`; (b) `view_portfolio_independent`; (c) NEGATIVE `below_threshold_NEGATIVE`. All PARTIAL as a stage; NEGATIVE entries
   labelled NEGATIVE; cryptographic soundness/zero-knowledge OPEN.
   Rewire bridge results (2026-12-19): `valid_range_bridge`, `bridge_witness_1954`, `bridge_below_threshold_NEGATIVE`, `bridge_not_supplied_hollow`.
6. Validity domain: institutional/epistemic inside the model only;
   material and normative validity NOT established (non-collapse).
7. ROIE layers: recognition/evidence and institutional gate layers;
   material layer explicitly not covered; invariants by construction:
   recognition does not establish existence or truth.
8. Assumptions: share and threshold supplied naturals; credential acceptance derived from Stage 1953, ownership truth not established. Supplied outcomes are named, never derived
   silently; each supplied field keeps the stage PARTIAL.
9. Witness: concrete two-holding portfolio, share 40 of threshold 25. Headline applied in the witness statement.
10. NEGATIVEs: share below threshold with valid credential (kind a). Kind (a) dropped-hypothesis unless stated.
11. Composition and imports: `Stage1953.accepted_spec` in `proof_spec`;
   rewire imports `SelectiveDisclosure1898` and
   `RangeAndThresholdProof1900`. Bridge `ownershipCredOf` encodes the
   named-asset share as the 1897 `Attr.asset` attribute;
   `valid_range_bridge` composes 1900 `rangeView_result_iff` and 1898
   `disclose_excludes_unpermitted`. Portfolio itself never disclosed.
12. Representational limitations: view independence is definitional leakage modelling, not a zero-knowledge simulator proof (OPEN).
13. Translation and loss audit: only the named-asset share crosses
   into the 1897 credential attribute list; other holdings, credential
   provenance and dates stay on the 1953/1954 side. The range view
   reveals threshold and Boolean, not the share.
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
namespace Stage1954

structure Holding where
  asset : Nat
  share : Nat
deriving DecidableEq

/-- Share held in one named asset; other holdings stay private. -/
def shareOf (p : List Holding) (asset : Nat) : Nat :=
  match p with
  | [] => 0
  | h :: t => if h.asset = asset then h.share + shareOf t asset else shareOf t asset

/-- What the verifier may see: asset, threshold, one Boolean. No portfolio. -/
structure PublicView where
  asset : Nat
  threshold : Nat
  thresholdMet : Bool
deriving DecidableEq

def viewOf (p : List Holding) (asset threshold : Nat) : PublicView :=
  ⟨asset, threshold, decide (threshold ≤ shareOf p asset)⟩

structure OwnershipProof where
  credential : Stage1953.AssetCredential
  portfolio : List Holding
  asset : Nat
  threshold : Nat
  now : Nat

def Valid (pr : OwnershipProof) : Prop :=
  Stage1953.Accepted pr.credential pr.now ∧
  pr.credential.evidence.asset = pr.asset ∧
  pr.threshold ≤ shareOf pr.portfolio pr.asset

theorem proof_spec {pr : OwnershipProof} (h : Valid pr) :
    pr.credential.authorised = true ∧ pr.threshold ≤ shareOf pr.portfolio pr.asset ∧
    (viewOf pr.portfolio pr.asset pr.threshold).thresholdMet = true := by
  refine ⟨(Stage1953.accepted_spec h.1).2.1, h.2.2, ?_⟩
  simp [viewOf, h.2.2]

/-- Privacy leg: portfolios agreeing on the named asset share give the
    same public view, whatever else they hold. -/
theorem view_portfolio_independent {p q : List Holding} {asset threshold : Nat}
    (h : shareOf p asset = shareOf q asset) :
    viewOf p asset threshold = viewOf q asset threshold := by
  simp [viewOf, h]

def witnessPortfolio : List Holding := [⟨7, 40⟩, ⟨11, 5⟩]

def witnessProof : OwnershipProof :=
  ⟨Stage1953.witnessCred, witnessPortfolio, 7, 25, 20⟩

theorem witness_valid : Valid witnessProof :=
  ⟨Stage1953.witness_accepted, rfl, by decide⟩

theorem witness_headline :
    witnessProof.credential.authorised = true ∧
    25 ≤ shareOf witnessPortfolio 7 ∧
    (viewOf witnessPortfolio 7 25).thresholdMet = true :=
  proof_spec witness_valid

/-- NEGATIVE (dropped share condition): valid credential, share too small. -/
theorem below_threshold_NEGATIVE :
    ∃ pr : OwnershipProof, Stage1953.Accepted pr.credential pr.now ∧ ¬ Valid pr :=
  ⟨⟨Stage1953.witnessCred, [⟨7, 10⟩], 7, 25, 20⟩, Stage1953.witness_accepted,
   by intro h; exact absurd h.2.2 (by decide)⟩

/-- Rewire bridge to Waves III: the named-asset share as the private
    `Attr.asset` attribute of a Stage 1897 credential. Other holdings
    do not cross; a government-id attribute is present private-side to
    test disclosure exclusion. -/
def ownershipCredOf (pr : OwnershipProof) :
    PrivateEligibility.Credential :=
  ⟨pr.asset, pr.credential.evidence.issuer, 11, 2,
   PrivateEligibility.publicKeyOf 42,
   [(PrivateEligibility.Attr.asset,
      shareOf pr.portfolio pr.asset),
    (PrivateEligibility.Attr.govId, 999111)]⟩

/-- Bridge headline: a valid ownership proof gives an accepting 1900
    asset range view at its threshold, discloses exactly the asset
    attribute when only that is permitted, and never discloses the
    government id. Composes 1900 `rangeView_result_iff` and 1898
    `disclose_excludes_unpermitted`. -/
theorem valid_range_bridge {pr : OwnershipProof} (h : Valid pr) :
    (PrivateEligibility.rangeView (ownershipCredOf pr)
      ⟨PrivateEligibility.RangeKind.asset, pr.threshold,
       shareOf pr.portfolio pr.asset⟩).result = true ∧
    PrivateEligibility.disclose [PrivateEligibility.Attr.asset]
        (ownershipCredOf pr).attrs =
      [(PrivateEligibility.Attr.asset,
        shareOf pr.portfolio pr.asset)] ∧
    ∀ v : Nat, (PrivateEligibility.Attr.govId, v) ∉
      PrivateEligibility.disclose [PrivateEligibility.Attr.asset]
        (ownershipCredOf pr).attrs := by
  refine ⟨PrivateEligibility.rangeView_result_iff _ _ |>.mpr ?_,
    by simp [ownershipCredOf, PrivateEligibility.disclose],
    fun v => PrivateEligibility.disclose_excludes_unpermitted
      _ _ _ _ (by decide)⟩
  unfold PrivateEligibility.rangeHolds
  simp [ownershipCredOf, PrivateEligibility.lookupAttr,
    PrivateEligibility.rangeAttr, (proof_spec h).2.1]

/-- Bridge witness on the dated tuple: share 40 at threshold 25. -/
theorem bridge_witness_1954 :
    (PrivateEligibility.rangeView (ownershipCredOf witnessProof)
      ⟨PrivateEligibility.RangeKind.asset, 25, 40⟩).result = true ∧
    PrivateEligibility.disclose [PrivateEligibility.Attr.asset]
        (ownershipCredOf witnessProof).attrs =
      [(PrivateEligibility.Attr.asset, 40)] :=
  ⟨by decide, by decide⟩

/-- Bridge NEGATIVE (dropped hypothesis: threshold share): the
    credential is accepted, yet the 1900 range view rejects and the
    ownership proof is invalid. -/
theorem bridge_below_threshold_NEGATIVE :
    Stage1953.Accepted Stage1953.witnessCred 20 ∧
    (PrivateEligibility.rangeView
      (ownershipCredOf
        ⟨Stage1953.witnessCred, [⟨7, 10⟩], 7, 25, 20⟩)
      ⟨PrivateEligibility.RangeKind.asset, 25, 10⟩).result =
        false ∧
    ¬ Valid ⟨Stage1953.witnessCred, [⟨7, 10⟩], 7, 25, 20⟩ :=
  ⟨Stage1953.witness_accepted, by decide,
   by intro h; exact absurd h.2.2 (by decide)⟩

/-- Bridge hollow audit: portfolios differing outside the named asset
    give the same public view and the same bridged credential, so the
    view is computed from the named share, not supplied, and does not
    determine the portfolio. -/
theorem bridge_not_supplied_hollow :
    viewOf witnessPortfolio 7 25 =
      viewOf [⟨7, 40⟩, ⟨13, 99⟩] 7 25 ∧
    ownershipCredOf witnessProof =
      ownershipCredOf
        ⟨Stage1953.witnessCred, [⟨7, 40⟩, ⟨13, 99⟩], 7, 25, 20⟩ ∧
    witnessPortfolio ≠ [⟨7, 40⟩, ⟨13, 99⟩] :=
  ⟨view_portfolio_independent (by decide), rfl, by decide⟩

end Stage1954

#print axioms Stage1954.proof_spec
#print axioms Stage1954.view_portfolio_independent
#print axioms Stage1954.witness_headline
#print axioms Stage1954.below_threshold_NEGATIVE
#print axioms Stage1954.valid_range_bridge
#print axioms Stage1954.bridge_witness_1954
#print axioms Stage1954.bridge_below_threshold_NEGATIVE
#print axioms Stage1954.bridge_not_supplied_hollow
