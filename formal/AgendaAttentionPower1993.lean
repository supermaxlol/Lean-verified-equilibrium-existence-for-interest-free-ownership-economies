/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EpistemicPowerCapstone1984
import ContractualLegalPower1985
import InstitutionalPowerCapstone1992

/-!
# Agenda and attention power (Stage 1993, Wave V)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave V, read verbatim
entire with ROIE_SPECIFICATION.md): control over which problems,
issues and decisions receive attention. Attention is scarce:
an agenda has finitely many slots, so putting financing access
and rule amendment on the agenda excludes herd health from it
on the same canonical path where the herd claim is recognised
(Stage 1817) and classified by the operative bank rule
(Stage 1980, composed through the Stage 1984 capstone).
Recognition does not put an issue on the agenda, and agenda
presence does not establish the issue's material importance
(ROIE invariants 1-2, 6).

Overlap audit (exact): reuses Stage 1817 `RecognizedClaim`,
`herdClaim`, `rulebookV1`, `witness_1817`; Stage 1984
`epistemicPowerCapstone1984_PARTIAL` / `witness_1984`; Stage
1985 `contractualLegalPower1985_PARTIAL`; shared `Actor`,
`Institution`, `farmer`, `bank`, `registry`. No prior agenda
or attention type exists in 1813-1992, so `Issue`/`Agenda`
are new and named here; no second identity, gate or claim
system is defined (plan Part V). Part VII negatives: a
recognised claim does not guarantee attention; scarce slots
exclude even a materially real issue.

Cross-wave join (rewire 7.4, done): the Stage 1992
institutional capstone is imported here and its headline
composed at Stage 2000 as final conjunct; the 1984 capstone
and 1985 module remain imported directly.

**Status: PARTIAL (conditional).** Agenda membership proved
in-model over a supplied agenda and slot bound; who sets real
agendas, attention magnitude and normative legitimacy of the
selection are OPEN. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace SocialTemporalPower

open InstitutionalAccessControl EpistemicPower InstitutionalPower

/-- Issues competing for institutional attention on the common
path. Stipulative in-model; no claim these exhaust real
agendas (plan taxonomy is provisional, Part I.3). -/
inductive Issue where
  | financingAccess
  | herdHealth
  | landRecognition
  | ruleAmendment
  deriving DecidableEq, Repr

/-- An agenda: who sets it, which issues receive attention,
and the scarce slot bound. -/
structure Agenda where
  setter : Institution
  items : List Issue
  slots : Nat
  deriving DecidableEq, Repr

/-- An issue receives attention exactly when it is on the
agenda; attention is membership, not material importance. -/
def Attended (a : Agenda) (i : Issue) : Prop := i ∈ a.items

instance (a : Agenda) (i : Issue) : Decidable (Attended a i) :=
  inferInstanceAs (Decidable (i ∈ a.items))

/-- Agenda power exercised within scarcity: a nonempty agenda
respecting its slot bound. -/
def AgendaPower (a : Agenda) : Prop :=
  a.items.length ≤ a.slots ∧ a.items ≠ []

instance (a : Agenda) : Decidable (AgendaPower a) :=
  inferInstanceAs (Decidable (a.items.length ≤ a.slots ∧ a.items ≠ []))

/-- Canonical bank-set agenda: financing and rules attended,
herd health excluded by the two-slot bound. -/
def canonicalAgenda : Agenda :=
  ⟨bank, [Issue.financingAccess, Issue.ruleAmendment], 2⟩

/-- Alternative registry-set agenda on the same slot bound:
herd health attended instead of rule amendment. -/
def alternativeAgenda : Agenda :=
  ⟨registry, [Issue.herdHealth, Issue.financingAccess], 2⟩

/-- Scarcity bound, generally: exercised agenda power never
attends more issues than it has slots. -/
theorem agenda_scarcity {a : Agenda} (h : AgendaPower a) :
    a.items.length ≤ a.slots := h.1

/-- General headline (Stage 1993, true generalisation,
PARTIAL): for ANY agenda `a` (any setter, any slot bound),
ANY duplicate-free list `attended` of issues all attended
by `a` whose length fills every slot, and ANY issue `j`
outside `attended`, scarcity excludes `j`: agenda power is
exercised, every listed issue is attended, `j` is not
attended, the agenda is exactly full, and adjoining `j`
would break the slot bound. Named conditions: `hpower`
(scarcity respected, nonempty), `hattended`, `hnodup`,
`hfull`, `hj`. Exclusion of `j` is derived by counting
(`j :: attended` would be a duplicate-free sublist longer
than the slot bound), not supplied as a hypothesis.
PARTIAL: the agenda, slot bound and attended list are
supplied; who sets real agendas, attention magnitude and
legitimacy of the selection remain OPEN, and recognition
(composed in the canonical check) still does not put an
issue on the agenda. -/
theorem AgendaAttentionPower1993_PARTIAL
    (a : Agenda) (attended : List Issue) (j : Issue)
    (hpower : AgendaPower a)
    (hattended : ∀ i : Issue, i ∈ attended → Attended a i)
    (hnodup : attended.Nodup)
    (hfull : attended.length = a.slots)
    (hj : j ∉ attended) :
    AgendaPower a ∧
      (∀ i : Issue, i ∈ attended → Attended a i) ∧
      ¬ Attended a j ∧
      a.items.length = a.slots ∧
      ¬ AgendaPower ⟨a.setter, j :: a.items, a.slots⟩ := by
  have hsub : attended ⊆ a.items := hattended
  have hlen : attended.length ≤ a.items.length :=
    hnodup.length_le_of_subset hsub
  have hitems : a.items.length = a.slots := by
    have h1 := hpower.1
    omega
  have hexcl : ¬ Attended a j := by
    intro hjA
    have hsub' : j :: attended ⊆ a.items := by
      intro i hi
      cases List.mem_cons.mp hi with
      | inl h => exact h.symm ▸ hjA
      | inr h => exact hattended i h
    have hnodup' : (j :: attended).Nodup :=
      List.nodup_cons.mpr ⟨hj, hnodup⟩
    have hlen' : (j :: attended).length ≤ a.items.length :=
      hnodup'.length_le_of_subset hsub'
    simp at hlen'
    omega
  refine ⟨hpower, hattended, hexcl, hitems, ?_⟩
  intro hbig
  have h1 := hbig.1
  simp at h1
  omega

/-- Canonical check (witness check, not the headline;
PARTIAL as a stage, proved in-model): the general headline
applied to the bank agenda with attended list
[financingAccess, ruleAmendment] filling both slots --
herd health is excluded by scarcity -- beside the
alternative agenda attending herd health on the same bound
and the herd claim recognised throughout: recognition
without attention (Stage 1817 composed). -/
theorem agendaAttentionPower1993_canonical_check_PARTIAL :
    AgendaPower canonicalAgenda ∧
      Attended canonicalAgenda Issue.financingAccess ∧
      ¬ Attended canonicalAgenda Issue.herdHealth ∧
      Attended alternativeAgenda Issue.herdHealth ∧
      RecognizedClaim herdClaim rulebookV1 10 := by
  have h := AgendaAttentionPower1993_PARTIAL canonicalAgenda
    [Issue.financingAccess, Issue.ruleAmendment]
    Issue.herdHealth ⟨by decide, by decide⟩
    (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      cases hi with
      | inl h => exact h.symm ▸ (by decide)
      | inr h => exact h.symm ▸ (by decide))
    (by decide) rfl (by decide)
  exact ⟨h.1, h.2.1 Issue.financingAccess (by decide),
    h.2.2.1, by decide, witness_1817.1⟩

/-- Witness (Test A): headline applied with the epistemic
path explicit -- bank setter, financing attended, herd health
excluded, operative bank classification ineligible (1984). -/
theorem witness_1993 :
    canonicalAgenda.setter = bank ∧
      Attended canonicalAgenda Issue.financingAccess ∧
      ¬ Attended canonicalAgenda Issue.herdHealth ∧
      bankClassify farmerData = Classification.ineligible ∧
      EnforceableContract canonicalMatrix canonicalFacilities
        canonicalContract :=
  ⟨rfl, agendaAttentionPower1993_canonical_check_PARTIAL.2.1,
    agendaAttentionPower1993_canonical_check_PARTIAL.2.2.1, witness_1984.2.2.1,
    contractualLegalPower1985_PARTIAL.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named): drop one
slot and the same agenda exceeds scarcity; drop the items
and no issue is attended, while recognition still holds --
a legal right does not imply attention (Part VII). -/
theorem agenda_leg_drop_NEGATIVE :
    ¬ AgendaPower ⟨bank,
        [Issue.financingAccess, Issue.ruleAmendment], 1⟩ ∧
      ¬ Attended ⟨bank, [], 2⟩ Issue.financingAccess ∧
      RecognizedClaim herdClaim rulebookV1 10 :=
  ⟨by decide, by decide, witness_1817.1⟩

/-- NEGATIVE (Test B, dropped headline hypotheses, same
model: same setter bank, same issues). Drop `hfull` (three
slots, attended list fills only two) and herd health is
attended as well -- exclusion was scarcity, not the issue.
Drop `hnodup` (attended list [financingAccess,
financingAccess] nominally fills both slots) and herd
health is attended beside financing access. Drop `hpower`
scarcity (two items, one slot) and agenda power fails even
though both issues are attended. Each named condition is
load-bearing for the headline exclusion. -/
theorem agendaAttentionPower1993_general_NEGATIVE :
    AgendaPower ⟨bank, [Issue.financingAccess,
        Issue.ruleAmendment, Issue.herdHealth], 3⟩ ∧
      Attended ⟨bank, [Issue.financingAccess,
        Issue.ruleAmendment, Issue.herdHealth], 3⟩
        Issue.herdHealth ∧
      [Issue.financingAccess, Issue.financingAccess].length =
        2 ∧
      ¬ [Issue.financingAccess,
          Issue.financingAccess].Nodup ∧
      Attended ⟨bank, [Issue.financingAccess,
        Issue.herdHealth], 2⟩ Issue.herdHealth ∧
      ¬ AgendaPower ⟨bank, [Issue.financingAccess,
          Issue.ruleAmendment], 1⟩ :=
  ⟨by decide, by decide, rfl, by decide, by decide, by decide⟩

/-- Hollow audit (Test D): attention is not a field of the
issue. The same issue, herd health, on the same slot bound
is attended under the alternative agenda and excluded under
the canonical agenda; only the setter's selection flips it. -/
theorem agenda_not_supplied_hollow :
    Attended alternativeAgenda Issue.herdHealth ∧
      ¬ Attended canonicalAgenda Issue.herdHealth ∧
      alternativeAgenda.slots = canonicalAgenda.slots ∧
      AgendaPower alternativeAgenda ∧
      AgendaPower canonicalAgenda :=
  ⟨by decide, by decide, rfl, ⟨by decide, by decide⟩,
    agendaAttentionPower1993_canonical_check_PARTIAL.1⟩

/-- Bridge witness (Test A): Stage 1992 institutional
headline applied -- enforceable contract, coalition coverage
-- beside the scarce agenda excluding herd health. -/
theorem institutional1992_agenda_bridge_witness :
    EnforceableContract canonicalMatrix canonicalFacilities
        canonicalContract ∧
      CoalitionCovers canonicalMatrix canonicalHolders ∧
      AgendaPower canonicalAgenda ∧
      ¬ Attended canonicalAgenda Issue.herdHealth :=
  ⟨institutionalPowerCapstone1992_PARTIAL.1,
    institutionalPowerCapstone1992_PARTIAL.2.2.2.1,
    agendaAttentionPower1993_canonical_check_PARTIAL.1,
    agendaAttentionPower1993_canonical_check_PARTIAL.2.2.1⟩

/-- Bridge NEGATIVE (Test B, dropped hypotheses named: agenda
slot, coalition members). Same model: one slot fewer and the
agenda exceeds scarcity; the bank alone covers nothing like
the joint coalition. -/
theorem institutional1992_agenda_bridge_NEGATIVE :
    ¬ AgendaPower ⟨bank,
        [Issue.financingAccess, Issue.ruleAmendment], 1⟩ ∧
      ¬ CoalitionCovers canonicalMatrix [bank] ∧
      RecognizedClaim herdClaim rulebookV1 10 :=
  ⟨agenda_leg_drop_NEGATIVE.1, coordination_leg_drop_NEGATIVE.1,
    agenda_leg_drop_NEGATIVE.2.2⟩

/-- Bridge hollow audit (Test D): herd health attendance
flips with the setter's selection on the same slot bound;
coverage flips with membership. -/
theorem institutional1992_agenda_bridge_hollow :
    Attended alternativeAgenda Issue.herdHealth ∧
      ¬ Attended canonicalAgenda Issue.herdHealth ∧
      CoalitionCovers canonicalMatrix canonicalHolders ∧
      ¬ CoalitionCovers canonicalMatrix [bank] :=
  ⟨agenda_not_supplied_hollow.1, agenda_not_supplied_hollow.2.1,
    organisationalCoordinationPower1988_PARTIAL.1,
    coordination_leg_drop_NEGATIVE.1⟩

end SocialTemporalPower

#print axioms SocialTemporalPower.AgendaAttentionPower1993_PARTIAL
#print axioms SocialTemporalPower.agendaAttentionPower1993_general_NEGATIVE
#print axioms SocialTemporalPower.agenda_scarcity
#print axioms SocialTemporalPower.institutional1992_agenda_bridge_witness
#print axioms SocialTemporalPower.institutional1992_agenda_bridge_NEGATIVE
#print axioms SocialTemporalPower.institutional1992_agenda_bridge_hollow
#print axioms SocialTemporalPower.agendaAttentionPower1993_canonical_check_PARTIAL
#print axioms SocialTemporalPower.witness_1993
#print axioms SocialTemporalPower.agenda_leg_drop_NEGATIVE
#print axioms SocialTemporalPower.agenda_not_supplied_hollow
