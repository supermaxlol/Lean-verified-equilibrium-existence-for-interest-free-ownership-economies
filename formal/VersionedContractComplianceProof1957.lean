/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import IncomeAndCapacityProof1956
import RuleVersionBoundVerification1908

/-!

**Status: PARTIAL.**
# Stage 1957 — VersionedContractComplianceProof1957 (PARTIAL)

Plan confirmation (FULL_PLAN_1881_1960, Wave X 1953-1960, read in full):
1953 asset provenance credential; 1954 private ownership; 1955 collateral;
1956 income/capacity; 1957 versioned contract compliance with Shariah scope
limit (formal rulebook version only, never universal acceptance); 1958
milestone evidence to payment; 1959 ESC transaction integration; 1960
capstone = Demonstration 3, one dated productive-finance transaction.
Label: PARTIAL ONLY. Counts unchanged 0/2/10. Local rewire only:
no push/CI/merge/publish. Originals remain in workspace/drafts-1953-1960.

## Semantic specification (ROIE Section 12, 18 fields)
1. Phenomenon: contract satisfying specified rules under an identified rulebook version; Shariah scope: formal versioned requirements only
2. Ontologies and relation: Stage 1908 rule-version ontology (plan) and existing `ContractLifecycle` version discipline; authority/interpretation kept visible; relation `composition` where a prior
   theorem is applied in a proof term, otherwise `single`. Registry:
   UNVERSIONED — registry debt (no invented tag).
3. Context: none specified — abstract model; no claim about any real
   jurisdiction, institution, issuer, contract or period.
4. Definitions: `Rulebook`, `ContractTerms`, `Compliant`. Stipulative as code; constitutive only inside the
   modelled rule system, never for a real institution.
5. Results inventory: (a) headline `compliant_spec`; (b) `compliant_capacity`; (c) NEGATIVEs `version_mismatch_NEGATIVE`, `universal_acceptance_NEGATIVE`. All PARTIAL as a stage; NEGATIVE entries
   labelled NEGATIVE; cryptographic soundness/zero-knowledge OPEN.
   Rewire bridge results (2026-12-19): `compliant_exact_version_bridge`, `bridge_witness_1957`, `bridge_version_mismatch_NEGATIVE`, `bridge_not_supplied_hollow`.
6. Validity domain: institutional/epistemic inside the model only;
   material and normative validity NOT established (non-collapse).
7. ROIE layers: recognition/evidence and institutional gate layers;
   material layer explicitly not covered; invariants by construction:
   recognition does not establish existence or truth.
8. Assumptions: rule checks supplied Booleans under a named authority and version; religious judgment and universal acceptance NOT established, by design. Supplied outcomes are named, never derived
   silently; each supplied field keeps the stage PARTIAL.
9. Witness: rulebook version 2, three passing checks, beside Stage 1956 witness. Headline applied in the witness statement.
10. NEGATIVEs: version mismatch; compliance under one version failing another (kind a/c). Kind (a) dropped-hypothesis unless stated.
11. Composition and imports: `Stage1956.capacity_spec` in
   `compliant_capacity`; rewire imports
   `RuleVersionBoundVerification1908`. Bridges `mainRuleVersionOf`/
   `mainRulebookOf` to main `InstitutionalAccessControl.RuleVersion`/
   `Rulebook` (1815) and `gateSpecOf`/`requestOf`/`contextOf` to 1908
   `PrivacyGate.exactVersionCheck`; witness composes 1908 headline.
   Authority/checks have no main-Rulebook counterpart field-for-field:
   loss named in field 13, universal acceptance still NEGATIVE.
12. Representational limitations: no interpretation of any rule's content; a passing check is supplied, contestability of the authority is recorded, not resolved.
13. Translation and loss audit: version and authority translate to
   main `RuleVersion`/`Rulebook`; the formal checks list has no main
   counterpart (scope/origins/window are stipulated in
   `mainRulebookOf`), and no translation certifies that the checks are
   the right requirements for any authority.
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
namespace Stage1957

/-- A versioned rulebook: identified authority, version, formal checks.
    For Shariah requirements this records whose interpretation and which
    version; it cannot certify universal acceptance. -/
structure Rulebook where
  authority : Nat
  version : Nat
  checks : List Bool
deriving DecidableEq

structure ContractTerms where
  capacity : Stage1956.CapacityClaim
  rulebook : Rulebook
  claimedVersion : Nat

def AllPass (bs : List Bool) : Prop :=
  match bs with
  | [] => True
  | b :: t => b = true ∧ AllPass t

def Compliant (c : ContractTerms) : Prop :=
  Stage1956.CapacityValid c.capacity ∧
  c.claimedVersion = c.rulebook.version ∧ AllPass c.rulebook.checks

theorem compliant_spec {c : ContractTerms} (h : Compliant c) :
    c.claimedVersion = c.rulebook.version ∧ AllPass c.rulebook.checks ∧
    c.capacity.requiredPayment ≤ c.capacity.income :=
  ⟨h.2.1, h.2.2, (Stage1956.capacity_spec h.1).2.1⟩

theorem compliant_capacity {c : ContractTerms} (h : Compliant c) :
    (Stage1956.viewOf c.capacity).capacityMet = true :=
  (Stage1956.capacity_spec h.1).2.2

def witnessTerms : ContractTerms :=
  ⟨Stage1956.witnessClaim, ⟨5, 2, [true, true, true]⟩, 2⟩

theorem witness_compliant : Compliant witnessTerms :=
  ⟨Stage1956.witness_valid, rfl, rfl, rfl, rfl, trivial⟩

theorem witness_headline :
    witnessTerms.claimedVersion = witnessTerms.rulebook.version ∧
    AllPass witnessTerms.rulebook.checks ∧ 50 ≤ 90 :=
  compliant_spec witness_compliant

/-- NEGATIVE (dropped version identity): old-version proof, new rulebook. -/
theorem version_mismatch_NEGATIVE :
    ¬ Compliant ⟨Stage1956.witnessClaim, ⟨5, 3, [true]⟩, 2⟩ := by
  intro h; exact absurd h.2.1 (by decide)

/-- NEGATIVE (Shariah scope limit): compliance under one authority/version
    does not imply compliance under another, let alone universal acceptance. -/
theorem universal_acceptance_NEGATIVE :
    ∃ c : ContractTerms, Compliant c ∧
      ¬ Compliant ⟨c.capacity, ⟨6, 2, [true, false]⟩, 2⟩ :=
  ⟨witnessTerms, witness_compliant,
   by intro h; exact Bool.noConfusion h.2.2.2.1⟩

/-- Rewire bridge to main `RuleVersion`: the version number only. -/
def mainRuleVersionOf (r : Rulebook) :
    InstitutionalAccessControl.RuleVersion :=
  ⟨r.version⟩

/-- Rewire bridge to main Stage 1815 `Rulebook`: version and authority
    translate; scope, origins and window are stipulated and the formal
    checks list has no counterpart (field 13). -/
def mainRulebookOf (r : Rulebook) :
    InstitutionalAccessControl.Rulebook :=
  ⟨⟨r.version⟩, ⟨r.authority⟩,
   InstitutionalAccessControl.EvidenceScope.ownership,
   [⟨r.authority⟩], 10, true⟩

/-- Gate specification carrying the bridged rulebook, for the 1908
    exact-version check. -/
def gateSpecOf (c : ContractTerms) :
    InstitutionalAccessControl.GateSpec :=
  ⟨⟨1⟩, ⟨c.rulebook.authority⟩, mainRulebookOf c.rulebook,
   InstitutionalAccessControl.Action.financing⟩

/-- Proof request at the claimed version, for the 1908 check. -/
def requestOf (c : ContractTerms) : PrivacyGate.ProofRequest :=
  { PrivacyGate.canonicalProofRequest with
    institution := ⟨c.rulebook.authority⟩,
    ruleVersion := c.claimedVersion }

/-- Presentation context at the claimed version, for the 1908 check. -/
def contextOf (c : ContractTerms) :
    PrivateEligibility.ProofContext :=
  ⟨21, 5, c.claimedVersion, 12345⟩

/-- Bridge headline: compliance under the identified rulebook version
    passes the 1908 exact-version check across gate, request and
    context, and the bridged main rulebook carries that version. -/
theorem compliant_exact_version_bridge {c : ContractTerms}
    (h : Compliant c) :
    PrivacyGate.exactVersionCheck (gateSpecOf c) (requestOf c)
        (contextOf c) = true ∧
    (mainRulebookOf c.rulebook).version =
      ⟨c.claimedVersion⟩ ∧
    mainRuleVersionOf c.rulebook = ⟨c.claimedVersion⟩ := by
  have hv := (compliant_spec h).1
  refine ⟨?_, by simp [mainRulebookOf, hv],
    by simp [mainRuleVersionOf, hv]⟩
  unfold PrivacyGate.exactVersionCheck gateSpecOf requestOf contextOf
    mainRulebookOf
  simp [hv]

/-- Bridge witness composing the 1908 headline on the canonical path. -/
theorem bridge_witness_1957 :
    PrivacyGate.exactVersionCheck (gateSpecOf witnessTerms)
        (requestOf witnessTerms) (contextOf witnessTerms) = true ∧
    PrivacyGate.exactVersionCheck
        InstitutionalAccessControl.recognitionGateSpec
        PrivacyGate.canonicalProofRequest
        PrivacyGate.canonicalGateContext = true :=
  ⟨(compliant_exact_version_bridge witness_compliant).1,
   PrivacyGate.ruleVersionBoundVerification1908_PARTIAL.1⟩

/-- Bridge NEGATIVE (dropped hypothesis: exact version): a request at
    version 3 against the version-2 rulebook fails the 1908 check, and
    the mismatched terms are not compliant. -/
theorem bridge_version_mismatch_NEGATIVE :
    PrivacyGate.exactVersionCheck (gateSpecOf witnessTerms)
        { requestOf witnessTerms with ruleVersion := 3 }
        (contextOf witnessTerms) = false ∧
    ¬ Compliant ⟨Stage1956.witnessClaim, ⟨5, 3, [true]⟩, 2⟩ :=
  ⟨by decide, version_mismatch_NEGATIVE⟩

/-- Bridge hollow audit: the same version number under another
    authority with failing checks bridges to the same main
    `RuleVersion` yet is not compliant, so version identity is not
    acceptance and never universal acceptance. -/
theorem bridge_not_supplied_hollow :
    mainRuleVersionOf ⟨5, 2, [true, true, true]⟩ =
      mainRuleVersionOf ⟨6, 2, [true, false]⟩ ∧
    Compliant witnessTerms ∧
    ¬ Compliant
      ⟨Stage1956.witnessClaim, ⟨6, 2, [true, false]⟩, 2⟩ :=
  ⟨rfl, witness_compliant,
   by intro h; exact Bool.noConfusion h.2.2.2.1⟩

end Stage1957

#print axioms Stage1957.compliant_spec
#print axioms Stage1957.witness_headline
#print axioms Stage1957.universal_acceptance_NEGATIVE
#print axioms Stage1957.compliant_exact_version_bridge
#print axioms Stage1957.bridge_witness_1957
#print axioms Stage1957.bridge_version_mismatch_NEGATIVE
#print axioms Stage1957.bridge_not_supplied_hollow
