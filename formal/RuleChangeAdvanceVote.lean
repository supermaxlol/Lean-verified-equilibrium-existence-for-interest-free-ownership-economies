/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import LegitimateRuleAmendment1849

/-!
# A rule change nobody voted for in advance

## 45. Rule change with no advance vote — PARTIAL
Stage 1849 (`LegitimateRuleAmendment1849`) proves a procedurally valid
amendment: amendment power held by proposer and adopter, independent
review, next version, append-only archive, prospective application. Its
times only require proposal and review not to come after adoption.

Proved here, applying `canonical_amendment_procedure` and
`witness_1849` by name: the canonical amendment was in fact proposed and
reviewed strictly before adoption, and decisions before adoption keep
the old version. But strict advance notice is not required by the
procedure: a variant proposed, reviewed and adopted all at the adoption
time is still procedurally valid and was not voted on in advance
(NEGATIVE). What the procedure does forbid is review after adoption
(NEGATIVE). So "nobody voted in advance" is possible inside the present
procedure; closing it needs a strict-advance condition in the charter,
not a new proof about the old one.

OPEN: an actual ballot in the core vote equilibrium choosing a charter
change before it takes effect, and normative legitimacy of the new rule
(OPEN already in Stage 1849). In this model the only trace of an advance
vote is the proposal and review times; who bears a bad unvoted change
is whoever the new rule then governs, with no receiver named here.
-/

namespace RuleChangeAdvanceVote

open InstitutionalAccessControl

/-- **Voted on in advance**, as far as this model records it: proposal
and independent review both strictly before adoption. -/
def VotedInAdvance (a : AmendmentProposal) : Prop :=
  a.proposedAt < a.adoptedAt ∧ a.reviewedAt < a.adoptedAt

/-- **The canonical amendment was voted on in advance (PROVED)**, by
`canonical_amendment_procedure` and `witness_1849` applied by name: it
is procedurally valid, proposed and reviewed strictly before adoption,
the bank and registry hold no amendment power, and the canonical
decision before adoption keeps rule version 1 with its provenance
resolving in the new archive. -/
theorem canonical_voted_in_advance :
    VotedInAdvance canonicalAmendment ∧
    ValidAmendmentProcedure canonicalGovernance canonicalMatrix
      archiveV1 archiveV2 canonicalAmendment ∧
    ¬ Controls canonicalMatrix bank Power.amendment ∧
    (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).decidedAt
      < canonicalAmendment.adoptedAt ∧
    (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).ruleVersion
      = ruleV1 ∧
    DecisionProvenanceResolves archiveV2
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10) :=
  ⟨⟨by decide, by decide⟩, canonical_amendment_procedure.1,
    witness_1849.2.1, canonical_amendment_procedure.2.2.1,
    canonical_amendment_procedure.2.2.2.1,
    canonical_amendment_procedure.2.2.2.2⟩

/-- The same amendment proposed, reviewed and adopted all at once. -/
def sameTimeAmendment : AmendmentProposal :=
  { canonicalAmendment with proposedAt := 17, reviewedAt := 17 }

/-- **NEGATIVE 45.** Procedural validity does not require an advance
vote: the same-time variant is procedurally valid and was not voted on
in advance. A rule change nobody voted for in advance can therefore
pass the present procedure; strict advance notice would have to be
added to the charter itself. -/
theorem same_time_NEGATIVE :
    ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 sameTimeAmendment ∧
    ¬ VotedInAdvance sameTimeAmendment := by
  refine ⟨⟨by decide, by decide, by decide, ?_, by decide, by decide,
    rfl, by decide, rfl⟩, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · intro h
    exact absurd h.1 (by decide)

/-- The same amendment reviewed only after it was adopted. -/
def lateReviewAmendment : AmendmentProposal :=
  { canonicalAmendment with reviewedAt := 18 }

/-- **NEGATIVE 45, other side.** Review after adoption is not
procedurally valid: the procedure forbids the review coming after the
change takes effect, even though it allows review at the same time. -/
theorem late_review_NEGATIVE :
    ¬ ValidAmendmentProcedure canonicalGovernance canonicalMatrix
      archiveV1 archiveV2 lateReviewAmendment := by
  intro h
  have hle := h.2.2.2.2.2.1
  exact absurd hle (by decide)

/-- Witness 45: an amendment exists that was voted on in advance, is
procedurally valid, and was not in the hands of the bank that operates
under the rules. The witness applies the headline at the canonical
numbers. -/
theorem advance_vote_witness :
    ∃ a : AmendmentProposal, VotedInAdvance a ∧
      ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 a ∧
      ¬ Controls canonicalMatrix bank Power.amendment :=
  ⟨canonicalAmendment, canonical_voted_in_advance.1,
    canonical_voted_in_advance.2.1, canonical_voted_in_advance.2.2.1⟩

end RuleChangeAdvanceVote

#print axioms RuleChangeAdvanceVote.canonical_voted_in_advance
#print axioms RuleChangeAdvanceVote.same_time_NEGATIVE
#print axioms RuleChangeAdvanceVote.late_review_NEGATIVE
#print axioms RuleChangeAdvanceVote.advance_vote_witness
