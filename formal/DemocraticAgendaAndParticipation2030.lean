/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstitutionalDivisionOfPower2029
import ConstitutionalChoiceAggregation1874

/-!
# Democratic agenda and participation (Stage 2030, Wave IX)

Plan: participation and collective influence over priorities.
Agenda power is Stage 1993's (scarce slots, setter, attended
issues); aggregation is Stage 1874's (Borda scores under
eligibility/veto constraints, majority cycle possible).
Democratic agenda here = agenda power exercised with a
participation quorum and the affected issue actually attended,
composed with the 1874 aggregate choice. Participation without
agenda access, and aggregation without eligibility discipline,
are the negatives. L8 seven questions in `agendaAudit`.

Overlap audit (exact): reuses Stage 1993 `Agenda`, `AgendaPower`,
`Attended`, `canonicalAgenda`, `alternativeAgenda`,
`agendaAttentionPower1993_canonical_check_PARTIAL`; Stage 1874 `aggregateChoice`,
`canonicalMechanism`, `canonicalRankings`, `canonicalProposals`,
`proposalA`, `constitutionalChoiceAggregation1874_PARTIAL`,
`majority_cycle_NEGATIVE`; Stage 2025 coalition membership as
the participant list. `Participation` is new only as the quorum
conjunction. Attention is not importance and a Borda winner is
not legitimacy (ROIE non-collapse).

**Status: PARTIAL (conditional).** Quorum/agenda/aggregation
arithmetic in-model; real representation, turnout and agenda
capture dynamics OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace CountervailingPower

open InstitutionalAccessControl SocialTemporalPower
  InstitutionalPower PowerArchitecture EpistemicPower

/-- Participation: an agenda, participants, and a quorum. -/
structure Participation where
  agenda : Agenda
  participants : List Actor
  quorum : Nat
  deriving DecidableEq, Repr

/-- Democratic agenda: agenda power (1993), quorum met, and the
financing-access issue actually attended -- participation that
never reaches the agenda is nominal. -/
def DemocraticAgenda (p : Participation) : Prop :=
  AgendaPower p.agenda ∧ p.quorum ≤ p.participants.length ∧
    Attended p.agenda Issue.financingAccess

/-- Canonical: canonical agenda, coalition members, quorum 3. -/
def canonicalParticipation : Participation :=
  ⟨canonicalAgenda, canonicalCoalition.members, 3⟩

/-- L8 audit: constrains agenda/attention power, bank loses
sole agenda-setting, participants gain, no shift, no new
bottleneck, capturable, challengeable. -/
def agendaAudit : InterventionAudit :=
  ⟨PowerDomain.agendaAttention, bank, registry,
    true, none, false, true, true⟩

/-- Adding a participant preserves a democratic agenda,
generally. -/
theorem democraticAgenda_mono_participant (p : Participation)
    (a : Actor) (h : DemocraticAgenda p) :
    DemocraticAgenda ⟨p.agenda, a :: p.participants, p.quorum⟩ := by
  refine ⟨h.1, ?_, h.2.2⟩
  have hlen := h.2.1
  simp only [List.length_cons]
  omega

/-- Canonical check (witness check, not the headline;
PARTIAL as a stage, proved in-model): democratic
agenda canonical, aggregate choice is proposal A under
eligibility constraints (1874), herd health still excluded by
scarce slots (1993), L8 audit passes, division leg composed. -/
theorem democraticAgendaAndParticipation2030_canonical_check_PARTIAL :
    DemocraticAgenda canonicalParticipation ∧
      aggregateChoice canonicalMechanism canonicalRankings
          canonicalProposals = some proposalA ∧
      ¬ Attended canonicalAgenda Issue.herdHealth ∧
      L8AuditPasses agendaAudit ∧
      DivisionOfPower canonicalGovernance canonicalMatrix
        selfDependence [auditorInst, ruleAuthority] :=
  ⟨⟨agendaAttentionPower1993_canonical_check_PARTIAL.1, by decide,
      agendaAttentionPower1993_canonical_check_PARTIAL.2.1⟩,
    constitutionalChoiceAggregation1874_PARTIAL.1,
    agendaAttentionPower1993_canonical_check_PARTIAL.2.2.1, by decide,
    constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1⟩

/-- Witness (Test A): farmer participates, financing attended,
aggregate choice explicit, agenda domain named. -/
theorem witness_2030 :
    farmer ∈ canonicalParticipation.participants ∧
      Attended canonicalAgenda Issue.financingAccess ∧
      DemocraticAgenda canonicalParticipation ∧
      agendaAudit.constrained = PowerDomain.agendaAttention :=
  ⟨by decide, agendaAttentionPower1993_canonical_check_PARTIAL.2.1,
    democraticAgendaAndParticipation2030_canonical_check_PARTIAL.1, rfl⟩

/-- NEGATIVE (Test B, dropped hypotheses named): quorum unmet
breaks it; an agenda where financing is not attended breaks it
even with quorum; pairwise majorities cycle (1874) --
participation and aggregation do not by themselves produce a
coherent or legitimate collective priority, and agenda-setting
can be captured by slot scarcity. -/
theorem agenda_leg_drop_NEGATIVE :
    ¬ DemocraticAgenda ⟨canonicalAgenda,
        canonicalCoalition.members, 4⟩ ∧
      ¬ DemocraticAgenda ⟨⟨bank, [Issue.ruleAmendment], 2⟩,
          canonicalCoalition.members, 3⟩ ∧
      pairwiseSupport [1, 1, 1] [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
          0 1 = 2 ∧
      pairwiseSupport [1, 1, 1] [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
          1 0 = 1 :=
  ⟨by intro h; exact absurd h.2.1 (by decide),
    by intro h; exact absurd h.2.2 (by decide),
    majority_cycle_NEGATIVE.1, majority_cycle_NEGATIVE.2.1⟩

/-- Hollow audit (Test D): same agenda flips with quorum alone;
same quorum flips with the agenda alone. -/
theorem agenda_not_supplied_hollow :
    DemocraticAgenda canonicalParticipation ∧
      ¬ DemocraticAgenda ⟨canonicalAgenda,
          canonicalCoalition.members, 4⟩ ∧
      ¬ DemocraticAgenda ⟨⟨bank, [Issue.ruleAmendment], 2⟩,
          canonicalCoalition.members, 3⟩ :=
  ⟨democraticAgendaAndParticipation2030_canonical_check_PARTIAL.1,
    agenda_leg_drop_NEGATIVE.1, agenda_leg_drop_NEGATIVE.2.1⟩

/-- General headline (Stage 2030, true generalisation,
PARTIAL): for ANY participation `p` whose agenda is exercised
within its slot bound (Stage 1993), whose quorum is met and
whose financing-access issue is attended, and ANY aggregation
mechanism, rankings and proposal list whose aggregate choice
is a proposal, adding ANY participant `a` preserves the
democratic agenda, the agenda attends no more issues than it
has slots (Stage 1993 `agenda_scarcity` composed in the
proof), the aggregated winner is among the proposals and is
eligible under the constitutional/veto/capacity constraints
(Stage 1874 `aggregateChoice_eligible` composed in the
proof), and `a` participates. This replaces the weaker
relabelled monotonicity lemma, retained as
`democraticAgenda_mono_participant`; the closed canonical
conjunction is retained only as the witness check
`democraticAgendaAndParticipation2030_canonical_check_PARTIAL`.
PARTIAL: real representation, turnout and agenda capture
dynamics remain OPEN; a Borda winner is not legitimacy. -/
theorem democraticAgendaAndParticipation2030_PARTIAL
    (p : Participation) (a : Actor)
    (m : GovernmentMechanism) (rankings : List (List Nat))
    (ps : List PolicyProposal) (proposal : PolicyProposal)
    (hagenda : AgendaPower p.agenda)
    (hquorum : p.quorum ≤ p.participants.length)
    (hatt : Attended p.agenda Issue.financingAccess)
    (hchoice : aggregateChoice m rankings ps = some proposal) :
    DemocraticAgenda ⟨p.agenda, a :: p.participants, p.quorum⟩ ∧
      p.agenda.items.length ≤ p.agenda.slots ∧
      proposal ∈ ps ∧
      proposalEligible m proposal = true ∧
      a ∈ a :: p.participants := by
  have hdem : DemocraticAgenda p := ⟨hagenda, hquorum, hatt⟩
  have helig := aggregateChoice_eligible m rankings ps proposal
    hchoice
  exact ⟨democraticAgenda_mono_participant p a hdem,
    agenda_scarcity hagenda, helig.1, helig.2,
    List.mem_cons_self⟩

/-- Witness (Test A): canonical participation (coalition
members, quorum 3, financing attended) and the canonical
aggregation choosing proposal A; every headline hypothesis
holds and the headline is applied. -/
theorem democraticAgendaAndParticipation2030_PARTIAL_witness :
    ∃ (p : Participation) (a : Actor)
      (m : GovernmentMechanism) (rankings : List (List Nat))
      (ps : List PolicyProposal) (proposal : PolicyProposal),
      AgendaPower p.agenda ∧
      p.quorum ≤ p.participants.length ∧
      Attended p.agenda Issue.financingAccess ∧
      aggregateChoice m rankings ps = some proposal ∧
      (DemocraticAgenda
          ⟨p.agenda, a :: p.participants, p.quorum⟩ ∧
        p.agenda.items.length ≤ p.agenda.slots ∧
        proposal ∈ ps ∧
        proposalEligible m proposal = true ∧
        a ∈ a :: p.participants) :=
  ⟨canonicalParticipation, farmer, canonicalMechanism,
    canonicalRankings, canonicalProposals, proposalA,
    democraticAgendaAndParticipation2030_canonical_check_PARTIAL.1.1,
    by decide,
    democraticAgendaAndParticipation2030_canonical_check_PARTIAL.1.2.2,
    constitutionalChoiceAggregation1874_PARTIAL.1,
    democraticAgendaAndParticipation2030_PARTIAL
      canonicalParticipation farmer canonicalMechanism
      canonicalRankings canonicalProposals proposalA
      democraticAgendaAndParticipation2030_canonical_check_PARTIAL.1.1
      (by decide)
      democraticAgendaAndParticipation2030_canonical_check_PARTIAL.1.2.2
      constitutionalChoiceAggregation1874_PARTIAL.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: quorum met,
`hquorum`). Same model: agenda power, financing attended and
aggregate choice all hold, but quorum 5 against three
participants (four after adding the farmer) is not a
democratic agenda. Participation below quorum is nominal. -/
theorem democraticAgendaAndParticipation2030_general_NEGATIVE :
    AgendaPower canonicalAgenda ∧
      Attended canonicalAgenda Issue.financingAccess ∧
      aggregateChoice canonicalMechanism canonicalRankings
          canonicalProposals = some proposalA ∧
      ¬ 5 ≤ canonicalCoalition.members.length ∧
      ¬ DemocraticAgenda
        ⟨canonicalAgenda, farmer :: canonicalCoalition.members,
          5⟩ :=
  ⟨democraticAgendaAndParticipation2030_canonical_check_PARTIAL.1.1,
    democraticAgendaAndParticipation2030_canonical_check_PARTIAL.1.2.2,
    constitutionalChoiceAggregation1874_PARTIAL.1,
    by decide,
    by intro h; exact absurd h.2.1 (by decide)⟩

end CountervailingPower

#print axioms CountervailingPower.democraticAgenda_mono_participant
#print axioms CountervailingPower.democraticAgendaAndParticipation2030_canonical_check_PARTIAL
#print axioms CountervailingPower.democraticAgendaAndParticipation2030_PARTIAL
#print axioms CountervailingPower.witness_2030
#print axioms CountervailingPower.agenda_leg_drop_NEGATIVE
#print axioms CountervailingPower.agenda_not_supplied_hollow
#print axioms CountervailingPower.democraticAgendaAndParticipation2030_PARTIAL_witness
#print axioms CountervailingPower.democraticAgendaAndParticipation2030_general_NEGATIVE
