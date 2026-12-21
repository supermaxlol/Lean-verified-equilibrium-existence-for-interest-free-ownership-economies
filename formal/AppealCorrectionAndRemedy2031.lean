/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DemocraticAgendaAndParticipation2030

/-!
# Appeal, correction and remedy (Stage 2031, Wave IX)

Plan: contestation, evidence correction and institutional
remedies. This is Stages 1837-1844 composed, not rebuilt:
appeal object/standing (1837), evidence correction (1838),
independent review (1839), outcomes (1840), timeliness (1841),
trace disclosure (1842), meaningful appeal (1843), end-to-end
mechanism (1844). Remedy is effective only when meaningful
appeal actually reverses the incorrect denial to an approval;
an appeal that cannot change anything is not contestability
(ROIE Section 9.4). L8 seven questions in `appealAudit` --
Q7 (can affected parties challenge implementation) is this
stage's own mechanism, applied to every other intervention.

Overlap audit (exact): reuses Stage 1843 `MeaningfulAppeal`,
`canonical_meaningful_appeal`,
`captured_review_not_meaningful_NEGATIVE`,
`late_review_not_meaningful_NEGATIVE`; Stage 1844
`appeal_mechanism_PARTIAL`; Stage 1838 `correctEvidence`;
Stage 1840 `applyOutcome`, `correctedRedecision`. Stage 1911
proof-decision appeal is the credential form, bridged not
duplicated. `RemedyEffective` is new only as the conjunction
of meaningful appeal with a reversing outcome.

**Status: PARTIAL (conditional).** Mechanism proved in-model on
the canonical appeal; real appeal costs, access and remedy
enforcement OPEN. Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace CountervailingPower

open InstitutionalAccessControl SocialTemporalPower
  InstitutionalPower PowerArchitecture EpistemicPower

/-- Effective remedy under a governance structure: meaningful
appeal (1843) and reversal actually reaches an approval of the
challenged claim (1844). -/
def RemedyEffective (gov : Governance) : Prop :=
  MeaningfulAppeal recognitionGateSpec gov canonicalAppeal
      erroneousEvidence (correctEvidence erroneousEvidence 12)
      verifierInst 20 30 ∧
    (applyOutcome canonicalAppeal AppealOutcome.reversed
      correctedRedecision).outcome = GateOutcome.approved

/-- L8 audit: constrains legal-contractual power, bank loses
finality of its denial, farmer gains a reversing route, no
shift, no new bottleneck, capturable, challengeable -- Q7
answered by this stage itself. -/
def appealAudit : InterventionAudit :=
  ⟨PowerDomain.legalContractual, bank, registry,
    true, none, false, true, true⟩

/-- Effective remedy implies the challenged denial is reversed,
generally: remedy is outcome-changing, not merely procedural. -/
theorem remedy_reverses {gov : Governance}
    (h : RemedyEffective gov) :
    (applyOutcome canonicalAppeal AppealOutcome.reversed
      correctedRedecision).outcome = GateOutcome.approved := h.2

/-- Canonical check (witness check, not the headline;
PARTIAL as a stage, proved in-model): remedy
effective canonical, justified denial still upheld (1844 --
remedy is not automatic approval), L8 audit passes, democratic
agenda leg composed. -/
theorem appealCorrectionAndRemedy2031_canonical_check_PARTIAL :
    RemedyEffective canonicalGovernance ∧
      (applyOutcome justifiedDenialAppeal AppealOutcome.upheld
          (resubmit recognitionGateSpec overstatedClaim
            canonicalEvidence [] 20)).outcome =
        GateOutcome.denied ∧
      L8AuditPasses appealAudit ∧
      DemocraticAgenda canonicalParticipation :=
  ⟨⟨canonical_meaningful_appeal, appeal_mechanism_PARTIAL.1.2⟩,
    appeal_mechanism_PARTIAL.2.1.1, by decide,
    democraticAgendaAndParticipation2030_canonical_check_PARTIAL.1⟩

/-- Witness (Test A): headline applied -- challenged outcome was
denied, reversal approves, appeal domain named. -/
theorem witness_2031 :
    canonicalAppeal.challenged.outcome = GateOutcome.denied ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).outcome = GateOutcome.approved ∧
      RemedyEffective canonicalGovernance ∧
      appealAudit.constrained = PowerDomain.legalContractual :=
  ⟨appeal_mechanism_PARTIAL.1.1,
    remedy_reverses appealCorrectionAndRemedy2031_canonical_check_PARTIAL.1,
    appealCorrectionAndRemedy2031_canonical_check_PARTIAL.1, rfl⟩

/-- NEGATIVE (Test B, dropped hypotheses named): captured
review is not meaningful appeal though disclosure and
timeliness stand (1843); late review is not meaningful either
-- the remedy route itself can be captured or priced out by
delay, so contestability is conditional, never automatic. -/
theorem appeal_leg_drop_NEGATIVE :
    ¬ RemedyEffective capturedGovernance ∧
      DisclosureSufficient recognitionGateSpec
          canonicalAppeal.challenged erroneousEvidence ∧
      ¬ MeaningfulAppeal recognitionGateSpec canonicalGovernance
          canonicalAppeal erroneousEvidence
          (correctEvidence erroneousEvidence 12) verifierInst
          1012 30 :=
  ⟨(by
      intro h
      exact captured_review_not_meaningful_NEGATIVE.2.2 h.1),
    captured_review_not_meaningful_NEGATIVE.1,
    late_review_not_meaningful_NEGATIVE⟩

/-- Hollow audit (Test D): same appeal/evidence/outcome flips
with governance alone -- remedy is no supplied field. -/
theorem appeal_not_supplied_hollow :
    RemedyEffective canonicalGovernance ∧
      ¬ RemedyEffective capturedGovernance :=
  ⟨appealCorrectionAndRemedy2031_canonical_check_PARTIAL.1,
    appeal_leg_drop_NEGATIVE.1⟩

/-- General headline (Stage 2031, true generalisation,
PARTIAL): for ANY gate specification, governance
structure, appeal, examined evidence, corrected quantity,
reviewer, review and re-decision times and facilities,
under the named conditions that the appeal is meaningful
with the corrected evidence (`hmeaning`, Stage 1843), the
challenged decision was denied (`hdenied`), the examined
evidence is in scope, verified and intact (`hscope`,
`hver`, `hint`), the corrected evidence is admissible at
re-decision (`hadm`, Stage 1815), the corrected quantity
reaches the claimed quantity (`hq`) and the gate is not a
financing gate (`hfin`), reversal on the corrected
resubmission approves the same challenged claim -- the
approval is computed by the gate from those legs (Stage
1838 `resubmit_approved_of_legs` composed in the proof),
not supplied -- the outcome actually changes from the
denial, upholding would have left the denial standing
(Stage 1840 `upheld_preserves` composed), and correction
preserves the evidence's event, source and provenance.
The closed canonical conjunction is retained only as the
witness check
`appealCorrectionAndRemedy2031_canonical_check_PARTIAL`.
PARTIAL: real appeal costs, access and remedy enforcement
remain OPEN. -/
theorem appealCorrectionAndRemedy2031_PARTIAL
    (spec : GateSpec) (gov : Governance) (a : Appeal)
    (examined : EvidenceRecord) (q : Nat)
    (reviewer : Institution)
    (reviewDecidedAt bound redecisionAt : Time)
    (facilities : List Facility)
    (hmeaning : MeaningfulAppeal spec gov a examined
      (correctEvidence examined q) reviewer reviewDecidedAt
      bound)
    (hdenied : a.challenged.outcome = GateOutcome.denied)
    (hscope : examined.scope = spec.rulebook.requiredScope)
    (hver : examined.verification =
      VerificationStatus.verified)
    (hint : examined.integrity = IntegrityStatus.intact)
    (hadm : Admissible (correctEvidence examined q)
      spec.rulebook redecisionAt)
    (hq : a.challenged.claim.quantity ≤ q)
    (hfin : spec.action ≠ Action.financing) :
    MeaningfulAppeal spec gov a examined
          (correctEvidence examined q) reviewer
          reviewDecidedAt bound ∧
      (applyOutcome a AppealOutcome.reversed
          (resubmit spec a.challenged.claim
            (correctEvidence examined q) facilities
            redecisionAt)).outcome = GateOutcome.approved ∧
      (applyOutcome a AppealOutcome.reversed
          (resubmit spec a.challenged.claim
            (correctEvidence examined q) facilities
            redecisionAt)).claim = a.challenged.claim ∧
      (applyOutcome a AppealOutcome.reversed
          (resubmit spec a.challenged.claim
            (correctEvidence examined q) facilities
            redecisionAt)).outcome ≠ a.challenged.outcome ∧
      (applyOutcome a AppealOutcome.upheld
          (resubmit spec a.challenged.claim
            (correctEvidence examined q) facilities
            redecisionAt)).outcome = GateOutcome.denied ∧
      (correctEvidence examined q).event =
        a.challenged.claim.event ∧
      (correctEvidence examined q).source = examined.source ∧
      (correctEvidence examined q).provenance =
        examined.provenance := by
  have hresub : (resubmit spec a.challenged.claim
        (correctEvidence examined q) facilities
        redecisionAt).outcome = GateOutcome.approved :=
    resubmit_approved_of_legs spec a.challenged.claim
      (correctEvidence examined q) facilities redecisionAt
      hscope hver hint hadm hq hfin
  refine ⟨hmeaning, hresub, rfl, ?_, ?_, hmeaning.2.2.1, rfl,
    rfl⟩
  · show (resubmit spec a.challenged.claim
          (correctEvidence examined q) facilities
          redecisionAt).outcome ≠ a.challenged.outcome
    rw [hresub, hdenied]
    decide
  · rw [upheld_preserves]
    exact hdenied

/-- Witness (Test A): the canonical appeal -- erroneous
evidence corrected from five to the claimed twelve,
reviewed at 20 under bound 30, re-decided at 10; every
headline hypothesis holds and the headline is applied. -/
theorem appealCorrectionAndRemedy2031_PARTIAL_witness :
    ∃ (spec : GateSpec) (gov : Governance) (a : Appeal)
      (examined : EvidenceRecord) (q : Nat)
      (reviewer : Institution)
      (reviewDecidedAt bound redecisionAt : Time)
      (facilities : List Facility),
      MeaningfulAppeal spec gov a examined
            (correctEvidence examined q) reviewer
            reviewDecidedAt bound ∧
        a.challenged.outcome = GateOutcome.denied ∧
        examined.scope = spec.rulebook.requiredScope ∧
        examined.verification =
            VerificationStatus.verified ∧
        examined.integrity = IntegrityStatus.intact ∧
        Admissible (correctEvidence examined q) spec.rulebook
            redecisionAt ∧
        a.challenged.claim.quantity ≤ q ∧
        spec.action ≠ Action.financing ∧
        (MeaningfulAppeal spec gov a examined
              (correctEvidence examined q) reviewer
              reviewDecidedAt bound ∧
          (applyOutcome a AppealOutcome.reversed
              (resubmit spec a.challenged.claim
                (correctEvidence examined q) facilities
                redecisionAt)).outcome =
              GateOutcome.approved ∧
          (applyOutcome a AppealOutcome.reversed
              (resubmit spec a.challenged.claim
                (correctEvidence examined q) facilities
                redecisionAt)).claim = a.challenged.claim ∧
          (applyOutcome a AppealOutcome.reversed
              (resubmit spec a.challenged.claim
                (correctEvidence examined q) facilities
                redecisionAt)).outcome ≠
              a.challenged.outcome ∧
          (applyOutcome a AppealOutcome.upheld
              (resubmit spec a.challenged.claim
                (correctEvidence examined q) facilities
                redecisionAt)).outcome = GateOutcome.denied ∧
          (correctEvidence examined q).event =
              a.challenged.claim.event ∧
          (correctEvidence examined q).source =
              examined.source ∧
          (correctEvidence examined q).provenance =
              examined.provenance) :=
  ⟨recognitionGateSpec, canonicalGovernance, canonicalAppeal,
    erroneousEvidence, 12, verifierInst, 20, 30, 10, [],
    canonical_meaningful_appeal, appeal_mechanism_PARTIAL.1.1,
    rfl, rfl, rfl, admissibility_rule_dependent.1, by decide,
    by decide,
    appealCorrectionAndRemedy2031_PARTIAL recognitionGateSpec
      canonicalGovernance canonicalAppeal erroneousEvidence 12
      verifierInst 20 30 10 [] canonical_meaningful_appeal
      appeal_mechanism_PARTIAL.1.1 rfl rfl rfl
      admissibility_rule_dependent.1 (by decide) (by decide)⟩

/-- NEGATIVE (Test B, dropped hypothesis: the corrected
quantity reaches the claim, `hq`). Same model: the appeal
is still meaningful with evidence corrected only to seven,
the denial, scope, verification, integrity, admissibility
and non-financing legs all hold, but seven is below the
claimed twelve and reversal on that resubmission is
denied again. A correction that does not reach the claim
is not a remedy. -/
theorem appealCorrectionAndRemedy2031_general_NEGATIVE :
    MeaningfulAppeal recognitionGateSpec canonicalGovernance
          canonicalAppeal erroneousEvidence
          (correctEvidence erroneousEvidence 7) verifierInst
          20 30 ∧
      canonicalAppeal.challenged.outcome =
          GateOutcome.denied ∧
      erroneousEvidence.scope =
          recognitionGateSpec.rulebook.requiredScope ∧
      erroneousEvidence.verification =
          VerificationStatus.verified ∧
      erroneousEvidence.integrity =
          IntegrityStatus.intact ∧
      Admissible (correctEvidence erroneousEvidence 7)
          recognitionGateSpec.rulebook 10 ∧
      ¬ canonicalAppeal.challenged.claim.quantity ≤ 7 ∧
      recognitionGateSpec.action ≠ Action.financing ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
          (resubmit recognitionGateSpec
            canonicalAppeal.challenged.claim
            (correctEvidence erroneousEvidence 7) []
            10)).outcome = GateOutcome.denied ∧
      ¬ (applyOutcome canonicalAppeal AppealOutcome.reversed
          (resubmit recognitionGateSpec
            canonicalAppeal.challenged.claim
            (correctEvidence erroneousEvidence 7) []
            10)).outcome = GateOutcome.approved :=
  ⟨⟨canonical_meaningful_appeal.1,
      canonical_meaningful_appeal.2.1, rfl,
      (evaluate_trace_complete recognitionGateSpec herdClaim
        (correctEvidence erroneousEvidence 7) [] 20).1,
      canonical_meaningful_appeal.2.2.2.2.1,
      canonical_meaningful_appeal.2.2.2.2.2.1,
      canonical_meaningful_appeal.2.2.2.2.2.2⟩,
    appeal_mechanism_PARTIAL.1.1, rfl, rfl, rfl, by decide,
    by decide, by decide, uncorrected_resubmission_NEGATIVE.2,
    by decide⟩

end CountervailingPower

#print axioms CountervailingPower.remedy_reverses
#print axioms CountervailingPower.appealCorrectionAndRemedy2031_canonical_check_PARTIAL
#print axioms CountervailingPower.witness_2031
#print axioms CountervailingPower.appeal_leg_drop_NEGATIVE
#print axioms CountervailingPower.appeal_not_supplied_hollow
#print axioms CountervailingPower.appealCorrectionAndRemedy2031_PARTIAL
#print axioms CountervailingPower.appealCorrectionAndRemedy2031_PARTIAL_witness
#print axioms CountervailingPower.appealCorrectionAndRemedy2031_general_NEGATIVE
