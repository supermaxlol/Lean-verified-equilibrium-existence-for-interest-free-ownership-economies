/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AgendaAttentionPower1993

/-!
# Cultural and normative power (Stage 1994, Wave V)

Plan (FULL_PLAN_1961_2040_RECOVERED.md, Wave V): influence
over social norms, values, legitimacy and accepted conduct.
A norm profile accepts some conduct and sanctions other
conduct; normative acceptance is a fourth validity domain
(ROIE Section 3) and is not collapsed into institutional
recognition: the herd claim is recognised and its contract
enforceable (Stages 1817/1985) while distress sale of the
herd is norm-sanctioned, not norm-accepted, in the same
model. Conversely norm-accepted cooperative ownership does
not by itself authorise financing (Stage 1817 leg).

Overlap audit (exact): reuses Stage 1993 agenda path,
Stage 1817 `RecognizedClaim` / `FinancingAuthorized` /
`recognition_not_financing`, Stage 1985
`contractualLegalPower1985_PARTIAL`. No prior norm, value or
legitimacy type exists in 1813-1993 (`legitimacy` there is
the OPEN amendment-legitimacy label, not a norm object), so
`Conduct`/`NormProfile` are new and named here; no duplicate
claim or contract type (plan Part V). Part VII negatives:
legal recognition does not imply normative legitimacy;
normative acceptance does not imply practical capacity.

**Status: PARTIAL (conditional).** Norm membership proved
in-model over a supplied profile; how norms form, whose
values they are, and whether they are legitimate are OPEN
(normative validity established by no programme, ROIE
Section 13). Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace SocialTemporalPower

open InstitutionalAccessControl EpistemicPower InstitutionalPower

/-- Conduct a norm profile can accept or sanction on the
common path. Stipulative in-model. -/
inductive Conduct where
  | cooperativeOwnership
  | mutualAid
  | distressSale
  | speculativeHoarding
  deriving DecidableEq, Repr

/-- A norm profile: whose norms, which conduct is accepted,
which is sanctioned. -/
structure NormProfile where
  holder : Actor
  accepted : List Conduct
  sanctioned : List Conduct
  deriving DecidableEq, Repr

/-- Normative acceptance is membership in the accepted list;
it is not institutional recognition (ROIE Section 3). -/
def NormAccepted (p : NormProfile) (c : Conduct) : Prop :=
  c ∈ p.accepted

instance (p : NormProfile) (c : Conduct) :
    Decidable (NormAccepted p c) :=
  inferInstanceAs (Decidable (c ∈ p.accepted))

/-- Normative sanction is membership in the sanctioned list. -/
def NormSanctioned (p : NormProfile) (c : Conduct) : Prop :=
  c ∈ p.sanctioned

instance (p : NormProfile) (c : Conduct) :
    Decidable (NormSanctioned p c) :=
  inferInstanceAs (Decidable (c ∈ p.sanctioned))

/-- A coherent profile never both accepts and sanctions the
same conduct. -/
def CoherentNorms (p : NormProfile) : Prop :=
  ∀ c : Conduct, ¬ (NormAccepted p c ∧ NormSanctioned p c)

/-- Canonical profile: cooperative ownership and mutual aid
accepted, distress sale sanctioned. -/
def canonicalNorms : NormProfile :=
  ⟨farmer, [Conduct.cooperativeOwnership, Conduct.mutualAid],
    [Conduct.distressSale]⟩

/-- Coherence excludes joint acceptance and sanction,
generally. -/
theorem coherent_not_both {p : NormProfile}
    (h : CoherentNorms p) (c : Conduct) :
    ¬ (NormAccepted p c ∧ NormSanctioned p c) := h c

/-- The canonical profile is coherent, case by case. -/
theorem canonicalNorms_coherent : CoherentNorms canonicalNorms := by
  intro c
  cases c <;> decide

/-- General headline (Stage 1994, true generalisation,
PARTIAL): for ANY norm profile `p` (any holder), ANY
conduct `c` on its accepted list and ANY conduct `d` on
its sanctioned list, under the named condition `hcoh`
(coherence: no conduct is both accepted and sanctioned),
normative acceptance and sanction separate: `c` is
norm-accepted and not norm-sanctioned, `d` is
norm-sanctioned and not norm-accepted, `c ≠ d` is derived
(not supplied), and the same verdicts hold for every
holder `h` carrying the same accepted/sanctioned lists --
the normative verdict is the profile's lists, not the
holder's identity, and neither leg is institutional
recognition (composed beside it in the canonical check).
Named conditions: `hcoh`, `hacc`, `hsan`. PARTIAL: the
profile and its coherence are supplied; how norms form,
whose values they are, and whether they are legitimate
remain OPEN (normative validity established by no
programme, ROIE Section 13). -/
theorem CulturalNormativePower1994_PARTIAL
    (p : NormProfile) (c d : Conduct)
    (hcoh : CoherentNorms p)
    (hacc : c ∈ p.accepted) (hsan : d ∈ p.sanctioned) :
    NormAccepted p c ∧ ¬ NormSanctioned p c ∧
      NormSanctioned p d ∧ ¬ NormAccepted p d ∧
      c ≠ d ∧
      ∀ h : Actor,
        NormAccepted ⟨h, p.accepted, p.sanctioned⟩ c ∧
          ¬ NormSanctioned ⟨h, p.accepted, p.sanctioned⟩ c ∧
          NormSanctioned ⟨h, p.accepted, p.sanctioned⟩ d ∧
          ¬ NormAccepted ⟨h, p.accepted, p.sanctioned⟩ d := by
  have hnotsan : ¬ NormSanctioned p c := by
    intro hs
    exact hcoh c ⟨hacc, hs⟩
  have hnotacc : ¬ NormAccepted p d := by
    intro ha
    exact hcoh d ⟨ha, hsan⟩
  have hdistinct : c ≠ d := by
    intro hcd
    exact hnotsan (hcd.symm ▸ hsan)
  refine ⟨hacc, hnotsan, hsan, hnotacc, hdistinct, ?_⟩
  intro h
  exact ⟨hacc, hnotsan, hsan, hnotacc⟩

/-- Canonical check (witness check, not the headline;
PARTIAL as a stage, proved in-model): the general headline
applied to the canonical profile -- cooperative ownership
norm-accepted, distress sale norm-sanctioned and not
norm-accepted, profile coherent -- beside the herd claim
recognised (Stage 1817 composed): institutional validity
without normative acceptance of distress sale. -/
theorem culturalNormativePower1994_canonical_check_PARTIAL :
    NormAccepted canonicalNorms Conduct.cooperativeOwnership ∧
      NormSanctioned canonicalNorms Conduct.distressSale ∧
      ¬ NormAccepted canonicalNorms Conduct.distressSale ∧
      CoherentNorms canonicalNorms ∧
      RecognizedClaim herdClaim rulebookV1 10 := by
  have h := CulturalNormativePower1994_PARTIAL canonicalNorms
    Conduct.cooperativeOwnership Conduct.distressSale
    canonicalNorms_coherent (by decide) (by decide)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, canonicalNorms_coherent,
    witness_1817.1⟩

/-- Witness (Test A): headline applied on the common path --
norm-accepted cooperation, enforceable contract (1985),
financing attended on the agenda (1993), distress sale
sanctioned. -/
theorem witness_1994 :
    NormAccepted canonicalNorms Conduct.cooperativeOwnership ∧
      EnforceableContract canonicalMatrix canonicalFacilities
        canonicalContract ∧
      Attended canonicalAgenda Issue.financingAccess ∧
      NormSanctioned canonicalNorms Conduct.distressSale :=
  ⟨culturalNormativePower1994_canonical_check_PARTIAL.1,
    contractualLegalPower1985_PARTIAL.1,
    agendaAttentionPower1993_canonical_check_PARTIAL.2.1,
    culturalNormativePower1994_canonical_check_PARTIAL.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named): drop the
accepted list and cooperative ownership is not norm-accepted;
keep acceptance but drop the facility and financing is still
not authorised -- normative acceptance is not practical
capacity, and recognition is not legitimacy (Part VII). -/
theorem norm_leg_drop_NEGATIVE :
    ¬ NormAccepted ⟨farmer, [], [Conduct.distressSale]⟩
        Conduct.cooperativeOwnership ∧
      NormAccepted canonicalNorms
        Conduct.cooperativeOwnership ∧
      ¬ FinancingAuthorized [] herdClaim ∧
      RecognizedClaim herdClaim rulebookV1 10 :=
  ⟨by decide, by decide, recognition_not_financing.2,
    witness_1817.1⟩

/-- NEGATIVE (Test B, dropped headline hypotheses, same
model: same holder farmer, same conducts). Drop `hcoh`
coherence (distress sale on both lists) and the same
conduct is both norm-accepted and norm-sanctioned, so the
headline separation and derived `c ≠ d` fail. Drop `hacc`
(empty accepted list) and cooperative ownership is not
norm-accepted; drop `hsan` (empty sanctioned list) and
distress sale is not norm-sanctioned. Each named condition
is load-bearing. -/
theorem culturalNormativePower1994_general_NEGATIVE :
    NormAccepted ⟨farmer, [Conduct.cooperativeOwnership,
        Conduct.distressSale], [Conduct.distressSale]⟩
        Conduct.distressSale ∧
      NormSanctioned ⟨farmer, [Conduct.cooperativeOwnership,
        Conduct.distressSale], [Conduct.distressSale]⟩
        Conduct.distressSale ∧
      ¬ CoherentNorms ⟨farmer, [Conduct.cooperativeOwnership,
          Conduct.distressSale], [Conduct.distressSale]⟩ ∧
      ¬ NormAccepted ⟨farmer, [], [Conduct.distressSale]⟩
          Conduct.cooperativeOwnership ∧
      ¬ NormSanctioned
          ⟨farmer, [Conduct.cooperativeOwnership], []⟩
          Conduct.distressSale := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro hcoh
  exact hcoh Conduct.distressSale ⟨by decide, by decide⟩

/-- Hollow audit (Test D): acceptance is not a field of the
conduct. The same conduct flips between the canonical and
the empty profile while holder and sanction list stay fixed. -/
theorem norm_not_supplied_hollow :
    NormAccepted canonicalNorms Conduct.cooperativeOwnership ∧
      ¬ NormAccepted ⟨farmer, [], [Conduct.distressSale]⟩
          Conduct.cooperativeOwnership ∧
      canonicalNorms.holder = farmer :=
  ⟨by decide, by decide, rfl⟩

end SocialTemporalPower

#print axioms SocialTemporalPower.CulturalNormativePower1994_PARTIAL
#print axioms SocialTemporalPower.culturalNormativePower1994_general_NEGATIVE
#print axioms SocialTemporalPower.coherent_not_both
#print axioms SocialTemporalPower.canonicalNorms_coherent
#print axioms SocialTemporalPower.culturalNormativePower1994_canonical_check_PARTIAL
#print axioms SocialTemporalPower.witness_1994
#print axioms SocialTemporalPower.norm_leg_drop_NEGATIVE
#print axioms SocialTemporalPower.norm_not_supplied_hollow
