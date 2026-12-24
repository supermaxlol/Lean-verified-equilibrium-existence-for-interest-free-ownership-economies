/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousRuleTransition1872
import MarkovGovernance

/-!
# Rules over many dates: voted, admitted, repeated

Stage 1872 changes the rule once, from stocks that are given. Stage 1287 has a vote over
rules with no last date, for a menu with no content. This file puts the two together.
Each item of a finite menu is a state of Stage 1872, with its rule, its proposal, its
procedure and its money in politics. A proposal can be voted on only when the step of
Stage 1872 admits it, and voters look at all later dates.

## Results

- `voted_and_admitted` (**PROVED**): for every finite menu, nonnegative votes, quotas of
  at least one half and patience below one, there is a consistent way to vote. Each
  adopted move is the step of Stage 1872, each voter's value counts every later date,
  and the rules in force have a long run law.
- `rules_settle` (**PROVED**): when votes are yes or no, the rule in force ends in a
  fixed rule or a cycle, reached within as many dates as the menu has items.
- `numbered_rest` (**PROVED**): Stage 1849 gives each new rule a new number. So numbered
  rules never come back, and only what they say can go round.
- `veto_by_weight` (**PROVED**): a voter whose weight is at least the part of the votes
  above the quota can stop every move that voter does not gain from.
- `kept_for_good` (**PROVED**): a rule that a deciding group prefers to the proposal is
  kept at every date. So a rule can entrench itself through the quota it sets.

## Witness and NEGATIVE

- `cycle_witness`: three voters and three rules in a circle, each step admitted, and the
  rule in force never rests.
- `lower_quota_NEGATIVE`: the same voter, the same weights, and a quota of one half. The
  veto is gone.
- `refused_step_NEGATIVE`: with captured oversight the step is not admitted, and then no
  vote moves the rule.

## Limits

- One proposal in each state. Who writes it is given. `AgendaAndTurnout` shows how much
  that matters.
- The menu is finite. A rule not yet thought of is not on it.
- There may be many consistent ways to vote, as `equilibrium_not_unique` shows. So no
  forecast of one path is claimed.
-/

namespace RulesOverManyDates

open Finset InstitutionalAccessControl MarkovGovernance

variable {G I : Type*} [Fintype G] [DecidableEq G] [Nonempty G] [Fintype I] [DecidableEq I]
  [Nonempty I]

/-- What a rulebook says, apart from its number: who issues it, the scope it asks for,
whose records it takes, how old they may be, and whether they must be checked. -/
def content (r : Rulebook) : Institution × EvidenceScope × List Institution × ℕ × Bool :=
  (r.issuer, r.requiredScope, r.authorisedOrigins, r.maxAge, r.requireVerified)

/-- A menu of rules, each as a state of Stage 1872. The proposal made in state `g` says
what the rule of state `prop g` says. Its number may differ: a rule that comes back
comes back under a new number. -/
structure Menu (G : Type*) where
  st : G → RuleTransitionState
  prop : G → G
  match_ : ∀ g, content (st g).amendment.newRulebook = content (st (prop g)).rule

/-- The step of Stage 1872 admits the proposal: valid procedure, the right old rule, and
money in politics within what oversight can bear. -/
def Admitted (s : RuleTransitionState) : Prop :=
  ValidAmendmentProcedure s.gov s.matrix s.archiveBefore s.archiveAfter s.amendment ∧
    s.amendment.oldRulebook = s.rule ∧
    politicalInfluence s ≤ oversightCapacity s.gov + s.stateCapacity

instance (s : RuleTransitionState) : Decidable (Admitted s) := by
  unfold Admitted; infer_instance

/-- What is voted on: the proposal when it is admitted, and otherwise no change. -/
def Menu.vote (M : Menu G) (g : G) : G := if Admitted (M.st g) then M.prop g else g

omit [Fintype G] [DecidableEq G] [Nonempty G] in
/-- Adopting what is voted on is the step of Stage 1872. -/
theorem vote_is_step (M : Menu G) (g : G) :
    content (M.st (M.vote g)).rule = content (gammaRuleTransition (M.st g)) := by
  unfold Menu.vote gammaRuleTransition Admitted
  split_ifs with h
  · exact (M.match_ g).symm
  · rfl

omit [Nonempty I] in
/-- **Rules voted on for ever (PROVED).** -/
theorem voted_and_admitted (M : Menu G) {w : G → I → ℝ} {q : G → ℝ} {pay : G → I → ℝ} {β B : ℝ}
    (hw : ∀ c i, 0 ≤ w c i) (hq : ∀ c, 1 / 2 ≤ q c) (hβ : 0 ≤ β) (hβ1 : β < 1) (hB0 : 0 ≤ B)
    (hB : ∀ c i, |pay c i| ≤ B) :
    ∃ e : MixedStationaryVotingEquilibrium w q M.vote pay β,
      (∀ g, content (M.st (M.vote g)).rule = content (gammaRuleTransition (M.st g))) ∧
      (∀ g i, e.V g i = pay g i + β * ((1 - e.p g) * e.V g i + e.p g * e.V (M.vote g) i)) ∧
      (∀ g, BeatsG w q e.V (M.vote g) g → e.p g = 1) ∧
      ∃ μ : G → ℝ, MarkovStationary.Law μ ∧
        InvariantLaws.Stationary (kernelOf M.vote e.p) μ := by
  obtain ⟨e⟩ := mixed_stationary_equilibrium_exists (prop := M.vote) hw hq hβ hβ1 B hB0 hB
  exact ⟨e, vote_is_step M, fun g i => congrFun (congrFun e.value_eq g) i, e.adopt_of_beats,
    invariant_law_of_equilibrium e⟩

omit [DecidableEq G] [Nonempty G] in
/-- **Where rules end (PROVED).** On a finite menu the rule in force, moved by any fixed
rule of change, repeats from some date on. The date is below the size of the menu. -/
theorem rules_settle (next : G → G) (g : G) :
    ∃ n < Fintype.card G, ∃ k, 1 ≤ k ∧ k ≤ Fintype.card G ∧
      ∀ t, n ≤ t → next^[t + k] g = next^[t] g := by
  obtain ⟨a, b, hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card G + 1) => next^[i.1] g) (by simp)
  have key : ∀ a b : Fin (Fintype.card G + 1), a < b → next^[a.1] g = next^[b.1] g →
      ∃ n < Fintype.card G, ∃ k, 1 ≤ k ∧ k ≤ Fintype.card G ∧
        ∀ t, n ≤ t → next^[t + k] g = next^[t] g := by
    intro a b hab h
    have h1 : a.1 < b.1 := hab
    have h2 := b.2
    refine ⟨a.1, by omega, b.1 - a.1, by omega, by omega, fun t ht => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show a.1 + m + (b.1 - a.1) = m + b.1 by omega, Function.iterate_add_apply, ← h,
      ← Function.iterate_add_apply, add_comm]
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact key a b h' h
  · exact key b a h' h.symm

omit [DecidableEq G] [Nonempty G] in
/-- **Numbers never come back (PROVED).** Let each state carry the number of its rule, so
that a state is a rule and a number. An admitted step raises the number by one. So on a
finite list of numbered rules every path stops, within as many dates as the list has
items. What can go round for ever is what the rules say, not the record of them. -/
theorem numbered_rest (M : Menu G)
    (hnum : ∀ g, (M.st (M.prop g)).rule.version.version
      = (M.st g).amendment.newRulebook.version.version) (g : G) :
    ∃ n < Fintype.card G, ∀ t, n ≤ t → M.vote^[t] g = M.vote^[n] g := by
  set v : G → ℕ := fun g => (M.st g).rule.version.version with hv
  have up : ∀ g, v g ≤ v (M.vote g) ∧ (M.vote g ≠ g → v g < v (M.vote g)) := by
    intro g
    unfold Menu.vote
    split_ifs with h
    · have h1 := h.1.2.2.2.2.2.2.1
      rw [h.2.1] at h1
      have : v (M.prop g) = v g + 1 := by simp only [hv]; rw [hnum, h1]
      exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨le_rfl, fun h => absurd rfl h⟩
  have mono : ∀ (k : ℕ) (g : G), v g ≤ v (M.vote^[k] g) := by
    intro k
    induction k with
    | zero => exact fun g => le_rfl
    | succ k ih => exact fun g => (up g).1.trans (by rw [Function.iterate_succ_apply]; exact ih _)
  obtain ⟨n, hn, k, hk, -, hp⟩ := rules_settle M.vote g
  have hfix : M.vote (M.vote^[n] g) = M.vote^[n] g := by
    by_contra hne
    have h1 := (up _).2 hne
    have h2 := mono (k - 1) (M.vote (M.vote^[n] g))
    rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hk,
      ← Function.iterate_add_apply, add_comm, hp n le_rfl] at h2
    omega
  refine ⟨n, hn, fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed hfix m

omit [Fintype G] [DecidableEq G] [Nonempty G] [Nonempty I] in
/-- **Who has a veto (PROVED).** The quota asks for more than a part `q` of all votes. A
voter with at least the rest stops every move that does not make that voter better
off. -/
theorem veto_by_weight {w : G → I → ℝ} {q : G → ℝ} {V : G → I → ℝ} (hw : ∀ c i, 0 ≤ w c i)
    {c c' : G} {i : I} (hi : (1 - q c) * VotingPower.weight (w c) univ ≤ w c i)
    (hV : V c' i ≤ V c i) : ¬ BeatsG w q V c' c := by
  rintro ⟨S, hS, hall⟩
  have hiS : i ∉ S := fun h => absurd (hall i h) (not_lt.2 hV)
  have : VotingPower.weight (w c) S + w c i ≤ VotingPower.weight (w c) univ := by
    unfold VotingPower.weight
    rw [add_comm, ← sum_insert hiS]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hw c j
  unfold VotingPower.Decisive at hS
  linarith

omit [Fintype G] [Nonempty G] [DecidableEq I] [Nonempty I] in
/-- **Kept for good (PROVED).** A deciding group prefers the rule in force to the
proposal, counting all later dates. Then the rule stays with chance one, now and at
every later date. -/
theorem kept_for_good {w : G → I → ℝ} {q : G → ℝ} {prop : G → G} {pay : G → I → ℝ} {β : ℝ}
    (e : MixedStationaryVotingEquilibrium w q prop pay β) {c : G}
    (h : StatusQuoBeats w q prop e.V c) : e.p c = 0 ∧ kernelOf prop e.p c c = 1 ∧
      ∀ c', c' ≠ c → kernelOf prop e.p c c' = 0 := by
  have hp := e.reject_of_beats c h
  refine ⟨hp, ?_, fun c' hc => ?_⟩
  · simp [kernelOf, hp]
  · simp [kernelOf, hp, hc]

/-! ## Witness and NEGATIVE -/

/-- Three states, each with the admitted step of the common path, and proposals in a
circle. The rules differ in the age of the records they take. -/
def ring : Menu (Fin 3) where
  st i :=
    { canonicalTransitionState with
      rule := { rulebookV1 with maxAge := i.1 }
      amendment := { canonicalAmendment with
        oldRulebook := { rulebookV1 with maxAge := i.1 }
        newRulebook := { rulebookV2 with maxAge := (cyclePropG i).1 } }
      archiveBefore := [{ rulebookV1 with maxAge := i.1 }]
      archiveAfter := [{ rulebookV1 with maxAge := i.1 },
        { rulebookV2 with maxAge := (cyclePropG i).1 }] }
  prop := cyclePropG
  match_ _ := rfl

/-- **Witness (PROVED).** Three voters with equal votes, quota one half, and payoffs in a
circle. A consistent way to vote exists on the admitted steps. When each step is
taken, the state after three dates is the first one again, and it moved in between. -/
theorem cycle_witness :
    (∃ _e : MixedStationaryVotingEquilibrium (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2) ring.vote
      cyclePayG (1 / 2), ∀ g, content (ring.st (ring.vote g)).rule = content (gammaRuleTransition (ring.st g))) ∧
    (∀ g, Admitted (ring.st g)) ∧ cyclePropG^[3] 0 = 0 ∧ cyclePropG 0 ≠ 0 := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := markov_governance_witness
  obtain ⟨e, he, -⟩ := voted_and_admitted ring h1 h2 h3 h4 (by norm_num) h5
  exact ⟨⟨e, he⟩, by decide, by decide, by decide⟩

/-- **NEGATIVE: the quota makes the veto (PROVED).** Three voters with equal votes. One of
them loses by the move and two gain. Under a quota of two thirds the one can stop it.
Under one half the move beats the rule in force. -/
theorem lower_quota_NEGATIVE :
    let V : Fin 2 → Fin 3 → ℝ := ![![0, 0, 1], ![1, 1, 0]]
    ¬ BeatsG (fun _ _ => (1 : ℝ)) (fun _ => 2 / 3) V 1 0 ∧
      BeatsG (fun _ _ => (1 : ℝ)) (fun _ => 1 / 2) V 1 0 := by
  refine ⟨veto_by_weight (i := 2) (fun _ _ => zero_le_one) ?_ (by norm_num), {0, 1}, ?_, ?_⟩
  · norm_num [VotingPower.weight]
  · norm_num [VotingPower.Decisive, VotingPower.weight]
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num

/-- **NEGATIVE: a step that is not admitted (PROVED).** The same state with captured
oversight. The step is refused, so what is voted on is the rule in force. -/
theorem refused_step_NEGATIVE : Admitted canonicalTransitionState ∧
    ¬ Admitted { canonicalTransitionState with gov := capturedGovernance } := by
  constructor <;> decide

end RulesOverManyDates

#print axioms RulesOverManyDates.voted_and_admitted
#print axioms RulesOverManyDates.rules_settle
#print axioms RulesOverManyDates.numbered_rest
#print axioms RulesOverManyDates.veto_by_weight
#print axioms RulesOverManyDates.kept_for_good
#print axioms RulesOverManyDates.cycle_witness
#print axioms RulesOverManyDates.lower_quota_NEGATIVE
#print axioms RulesOverManyDates.refused_step_NEGATIVE
