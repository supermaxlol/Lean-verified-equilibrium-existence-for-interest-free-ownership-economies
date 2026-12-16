/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import VotingRulesOnMenu

/-!
# CollectiveDecisionAndAmendment (Stage 1580)

TEER roadmap 1517--1616, Stage 1580: `CollectiveDecisionAndAmendment`. Integrated stage. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `VotingRulesOnMenu.majority_beats_characterisation` (imported from `VotingRulesOnMenu`): it is the successor characterisation leg of the majority-beats theorem. The earlier beats-characterisation leg was definitional (`Iff.rfl` in the imported proof) and has been replaced. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: shares `3 / 5, 1 / 5, 1 / 5`, agenda challenger adopted through holder `0`.

**NEGATIVE.** `menu_membership_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: status quo outside the menu makes the successor characterisation fail.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `menu_membership_dropped_NEGATIVE` above. Composition: the `headline` proof applies `VotingRulesOnMenu.majority_beats_characterisation`. Hollow test: the earlier definitional beats headline was replaced by the substantive successor leg of the same imported theorem.

**Results.** `witnessMenu`, `badMenu`, `headline`, `menu_membership_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `AmendmentVote`, `amendmentMargin`; replaced `support_below_quota_NEGATIVE` with `menu_membership_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; changed the `headline` statement as described above.

**Supplied:** the hypotheses of `VotingRulesOnMenu.majority_beats_characterisation` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `VotingRulesOnMenu`: `VotingRulesOnMenu.majority_beats_characterisation`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving collective-decision menus and agendas from primitives; this remains a duplicate bridge.

**Not claimed.** No new proof of `VotingRulesOnMenu.majority_beats_characterisation`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace CollectiveDecisionAndAmendment

/-- Headline bridge/interface corollary: applies
`VotingRulesOnMenu.majority_beats_characterisation` to the same objects. -/
theorem headline {I : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ) (x : I → ℝ) (c' c : ComputeConstitutionalAmendments.Constitution) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (r : ComputeParticipationAccessGovernance.AccessRegime I) (h1 : VotedOwnership.Simplex x) (h2 : 1 ≤ c.voteCap) (h3 : c.amendQuota = 1 / 2) (h4 : c ∈ menu.constitutions) :
    ((GovernanceFeedbackAndAmendment.ruleSuccessor menu x c r).1
        = menu.agenda c ↔
      menu.agenda c ∈ menu.constitutions ∧
        (menu.agenda c = c ∨
          VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
            (GovernanceFeedbackAndAmendment.amendmentPayoff menu x)
            x (menu.agenda c) c)) :=
  (VotingRulesOnMenu.majority_beats_characterisation pay x c' c menu r h1 h2 h3 h4).2
open Classical in
noncomputable def witnessMenu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 3) :=
  ⟨{VotingRulesOnMenu.witnessStatusQuo,
      VotingRulesOnMenu.witnessChallenger},
    {⟨∅, ∅, 1 / 2, 0⟩},
    fun _ => VotingRulesOnMenu.witnessChallenger, id,
    fun c => c.lo, fun _ => 0, fun _ => 0⟩

noncomputable def badMenu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 3) :=
  ⟨{VotingRulesOnMenu.witnessChallenger},
    {⟨∅, ∅, 1 / 2, 0⟩},
    id, id, fun c => c.lo, fun _ => 0, fun _ => 0⟩

/-- NEGATIVE (hypothesis drop): with only the challenger in the
menu and identity agenda, the status quo is outside the menu. The
successor is the status quo, equal to the agenda proposal, while
the agenda proposal is not in the menu, so the successor
characterisation fails. Shares, cap and quota are unchanged. -/
theorem menu_membership_dropped_NEGATIVE :
    VotingRulesOnMenu.witnessStatusQuo ∉ badMenu.constitutions ∧
      ¬ ((GovernanceFeedbackAndAmendment.ruleSuccessor badMenu
              VotingRulesOnMenu.witnessShares
              VotingRulesOnMenu.witnessStatusQuo ⟨∅, ∅, 1 / 2, 0⟩).1
            = badMenu.agenda VotingRulesOnMenu.witnessStatusQuo
          ↔ badMenu.agenda VotingRulesOnMenu.witnessStatusQuo
              ∈ badMenu.constitutions ∧
            (badMenu.agenda VotingRulesOnMenu.witnessStatusQuo
                = VotingRulesOnMenu.witnessStatusQuo ∨
              VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
                (GovernanceFeedbackAndAmendment.amendmentPayoff badMenu
                  VotingRulesOnMenu.witnessShares)
                VotingRulesOnMenu.witnessShares
                (badMenu.agenda VotingRulesOnMenu.witnessStatusQuo)
                VotingRulesOnMenu.witnessStatusQuo)) := by
  have hnotmem : VotingRulesOnMenu.witnessStatusQuo
      ∉ badMenu.constitutions := by
    intro hmem
    simp only [badMenu, Finset.mem_singleton] at hmem
    have h := congrArg
      ComputeConstitutionalAmendments.Constitution.lo hmem
    norm_num [VotingRulesOnMenu.witnessStatusQuo,
      VotingRulesOnMenu.witnessChallenger] at h
  refine ⟨hnotmem, ?_⟩
  have hsucc : (GovernanceFeedbackAndAmendment.ruleSuccessor badMenu
        VotingRulesOnMenu.witnessShares
        VotingRulesOnMenu.witnessStatusQuo ⟨∅, ∅, 1 / 2, 0⟩).1
      = badMenu.agenda VotingRulesOnMenu.witnessStatusQuo := by
    unfold GovernanceFeedbackAndAmendment.ruleSuccessor
    rw [ite_eq_right]
    · rfl
    · rintro ⟨hmem, -⟩
      exact hnotmem hmem
  intro hiff
  exact hnotmem (hiff.mp hsucc).1

/-- Non-vacuity witness: witness shares `3 / 5, 1 / 5, 1 / 5` on
the simplex, status quo and challenger in the menu, agenda always
the challenger, distribution channel `c.lo`. Holder `0` alone is
decisive at quota `1 / 2` and strictly prefers the challenger, so
`headline` gives adoption of the agenda proposal. -/
theorem witness_concrete :
    (GovernanceFeedbackAndAmendment.ruleSuccessor witnessMenu
          VotingRulesOnMenu.witnessShares
          VotingRulesOnMenu.witnessStatusQuo ⟨∅, ∅, 1 / 2, 0⟩).1
        = witnessMenu.agenda VotingRulesOnMenu.witnessStatusQuo ∧
      witnessMenu.agenda VotingRulesOnMenu.witnessStatusQuo
        = VotingRulesOnMenu.witnessChallenger := by
  have hbeats : VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
      (GovernanceFeedbackAndAmendment.amendmentPayoff witnessMenu
        VotingRulesOnMenu.witnessShares)
      VotingRulesOnMenu.witnessShares
      (witnessMenu.agenda VotingRulesOnMenu.witnessStatusQuo)
      VotingRulesOnMenu.witnessStatusQuo := by
    refine ⟨{0}, ?_, ?_⟩
    · norm_num [VotingPower.Decisive, VotingPower.weight,
        VotingRulesOnMenu.majorityRule,
        VotingRulesOnMenu.witnessShares, Fin.sum_univ_three]
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      norm_num [GovernanceFeedbackAndAmendment.amendmentPayoff,
        witnessMenu, VotingRulesOnMenu.witnessShares,
        VotingRulesOnMenu.witnessChallenger,
        VotingRulesOnMenu.witnessStatusQuo]
  have hiff := headline VotingRulesOnMenu.witnessPay
    VotingRulesOnMenu.witnessShares
    VotingRulesOnMenu.witnessChallenger
    VotingRulesOnMenu.witnessStatusQuo witnessMenu ⟨∅, ∅, 1 / 2, 0⟩
    VotingRulesOnMenu.voting_rules_witness.1
    (by norm_num [VotingRulesOnMenu.witnessStatusQuo])
    (by norm_num [VotingRulesOnMenu.witnessStatusQuo])
    (by simp [witnessMenu])
  exact ⟨hiff.mpr ⟨by simp [witnessMenu], Or.inr hbeats⟩, rfl⟩

end CollectiveDecisionAndAmendment

#print axioms CollectiveDecisionAndAmendment.witnessMenu
#print axioms CollectiveDecisionAndAmendment.badMenu
#print axioms CollectiveDecisionAndAmendment.headline
#print axioms CollectiveDecisionAndAmendment.menu_membership_dropped_NEGATIVE
#print axioms CollectiveDecisionAndAmendment.witness_concrete
