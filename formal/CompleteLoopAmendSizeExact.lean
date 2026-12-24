/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmendSize

/-!
# The exact size of the levy: the smallest allowed size is derived

`CompleteLoopAmendSize` puts the size of the levy on the ballot and shows
the levy in force stands exactly when no size on the menu is smaller. That
leaves an audit question. If the menu is handed to the voters with its lower
end already set, then "the vote picks the smallest allowed size" only
restates the lower end. This file removes that reading. The menu here is
not defined by a lower bound. It is defined by an outcome: a size is on the
menu when, after a quiet date, financing is still open. The lower end is
then derived, from `repair_iff`: financing stays open exactly when the levy
covers the realised cost of repair. So the least size on the menu is the
repair cost, in units, and nobody supplied it as a bound.

## PROVED

- `openMenu_iff`: a size keeps financing open after a quiet date exactly
  when it covers the repair cost. The bound is the conclusion, not the
  definition of the menu.
- `least_openMenu`: the repair cost, times the unit, is on the menu and is
  its least element.
- `size_exact_equilibrium`: from primitives, an equilibrium with no last
  date in which people vote on who pays, on investment and on the exact
  size of the levy. At every node the least size that keeps financing open
  after a quiet date is unbeaten, and the sizes that beat it are exactly
  the smaller ones, each of which closes financing after a quiet date.
- `ySize_sub`: between two sizes, a household's income at the node differs
  by the size difference times output times the part it bears. A larger
  allowed size is worse for every household that bears a positive part, so
  the least allowed size is not merely unbeaten at the profile in force.
- `size_exact_witness`: yearly numbers. The least size keeping financing
  open at the first date is 100 units, 1% of output, and exactly the sizes
  below 100 beat it, each closing financing.

## NEGATIVE

- `unrestricted_menu_NEGATIVE`: drop the outcome restriction on the menu
  and put zero on it. Zero wins the vote at the first date and closes
  financing. This ballot, with voters looking at their own dues, does not
  guard its own lower end. Who guards it is a separate question.

## Limits

- Voters see their own dues. Gates, output, returns and the split are
  taken as given in the size counterfactual `ySize`, as in
  `CompleteLoopAmendSize`. A size that changes hours, output or later
  splits is not priced here.
- The vote is at one node, on that node's size. A vote on the whole future
  rule, and voters foreseeing later size votes, are not covered.
- The menu is restricted by an outcome, financing open after a quiet date.
  Why that restriction itself stands is not proved here.
- Shocks that raise the running costs of the institution are left out, as
  in `CompleteLoopAmendSize`.
-/

namespace CompleteLoopAmendSizeExact

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteMarket CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange
  CompleteLoopVoteTreeCut CompleteLoopAmend CompleteLoopAmendMotion CompleteLoopAmendForever
  CompleteLoopAmendSize CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (IChance)
open CompleteLoopRepairInfinite (ihl reach_all)

universe u

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The menu, defined by its outcome.** A size is on the menu at state `x`
when it is a whole number of units and, after a quiet date, financing is
still open. No lower bound is written into the definition. -/
def openMenu (x0 x : InstitutionalState) (u : ℝ) : Set ℝ :=
  {l | ∃ g : ℕ, FinancingOpen (riskStep x0 x g Disturbance.none) ∧ l = g * u}

/-- **The lower end is derived (PROVED).** A size is on the outcome menu
exactly when it covers the realised cost of repair after a quiet date. This
is `repair_iff` read as a statement about the menu: the bound
`repairCost x Disturbance.none` is what the outcome condition amounts to,
not a condition supplied with the menu. -/
theorem openMenu_iff {x0 x : InstitutionalState} (hx0 : InstitutionalViability x0)
    (hch : SameCharter x0 x) (u : ℝ) {l : ℝ} :
    l ∈ openMenu x0 x u ↔
      ∃ g : ℕ, repairCost x Disturbance.none ≤ g ∧ l = g * u := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, (repair_iff hx0 hch g Disturbance.none).2.1 hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, (repair_iff hx0 hch g Disturbance.none).2.2 hg, rfl⟩

/-- **The least allowed size (PROVED).** The repair cost after a quiet date,
in units, is on the menu and no size on the menu is smaller. -/
theorem least_openMenu {x0 x : InstitutionalState} (hx0 : InstitutionalViability x0)
    (hch : SameCharter x0 x) {u : ℝ} (hu : 0 ≤ u) :
    (repairCost x Disturbance.none : ℝ) * u ∈ openMenu x0 x u ∧
      ∀ l ∈ openMenu x0 x u, (repairCost x Disturbance.none : ℝ) * u ≤ l := by
  refine ⟨(openMenu_iff hx0 hch u).2 ⟨_, le_rfl, rfl⟩, fun l hl => ?_⟩
  obtain ⟨g, hg, rfl⟩ := (openMenu_iff hx0 hch u).1 hl
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hu

/-- **What a larger size costs a household (PROVED).** At the node, income
under size `l` less income under size `l'` is the size difference times
output times the part the household bears. So every household bearing a
positive part is strictly worse off at every larger size, and no household
bearing a nonnegative part is better off. The least allowed size is the
best allowed size for the payers, not only the unbeaten one. -/
theorem ySize_sub {S : Type u} [Fintype S] {V : VTree (IHist S) I κ J} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} {n : IHist S} {l l' : ℝ} {j : I} :
    ySize V z a n l j n - ySize V z a n l' j n
      = (l' - l) * yN V plain z n * bears V z a n j := by
  unfold ySize
  rw [ite_eq_left rfl, ite_eq_left rfl]
  ring

section Equilibrium

variable {St : Type u} [Fintype St] {e : St → Disturbance} {x0 : InstitutionalState}
  {P : List St → St → ℝ} {D : VData I κ J} {u lbar : ℝ}

/-- **An equilibrium in which the exact size is voted, and the vote gives
the least size that keeps financing open (PROVED).** From primitives, with
no last date. At every node: the least size on the outcome menu is the
repair cost there, in units; no size on that menu beats the levy in force;
and a whole number of units beats it exactly when it is below the repair
cost, in which case it closes financing after a quiet date. The smallest
allowed size is therefore derived twice over. Its value comes from the
outcome condition through `repair_iff`, and its standing comes from the
ballot through `levy_size_equilibrium`. Neither step assumes the bound. -/
theorem size_exact_equilibrium [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hℓ : ∀ j, 0 < D.ℓ j) (hr : D.rule = VotingRulesOnMenu.majorityRule)
    (hx0 : InstitutionalViability x0) (hbud : x0.budget ≤ adminCost x0)
    (hs : ∀ s, e s ≠ Disturbance.costSurge) (hP : ∀ h s, 0 < P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) (hu : 0 < u)
    (hl : ((2 * adminCost x0 : ℕ) : ℝ) * u ≤ lbar) :
    ∃ m0 cT z a, 0 < m0 ∧
      (instV D e x0 (tightRule x0) P u).VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0) ∧
      ∀ n : IHist St,
        (repairCost (stateAt e x0 (tightRule x0) (ihl n)) Disturbance.none : ℝ) * u
            ∈ openMenu x0 (stateAt e x0 (tightRule x0) (ihl n)) u ∧
          (∀ l ∈ openMenu x0 (stateAt e x0 (tightRule x0) (ihl n)) u,
            (repairCost (stateAt e x0 (tightRule x0) (ihl n)) Disturbance.none : ℝ) * u ≤ l ∧
            ¬ (instV D e x0 (tightRule x0) P u).Moves cT z a n
              (ySize ((instV D e x0 (tightRule x0) P u).full cT) z a n l)) ∧
          ∀ g : ℕ,
            ((instV D e x0 (tightRule x0) P u).Moves cT z a n
                (ySize ((instV D e x0 (tightRule x0) P u).full cT) z a n (g * u)) ↔
              g < repairCost (stateAt e x0 (tightRule x0) (ihl n)) Disturbance.none) ∧
            (g < repairCost (stateAt e x0 (tightRule x0) (ihl n)) Disturbance.none →
              ¬ FinancingOpen
                (riskStep x0 (stateAt e x0 (tightRule x0) (ihl n)) g Disturbance.none)) := by
  obtain ⟨m0, cT, z, a, h1, h2, h3, h4⟩ :=
    levy_size_equilibrium b hℓ hr hx0 hbud hs hP hP1 hu hl
  refine ⟨m0, cT, z, a, h1, h2, h3, fun n => ?_⟩
  have hch : SameCharter x0 (stateAt e x0 (tightRule x0) (ihl n)) :=
    stateAt_charter (ihl n)
  obtain ⟨hmem, hleast⟩ := least_openMenu hx0 hch hu.le
  refine ⟨hmem, fun l hlmenu => ⟨hleast l hlmenu, ?_⟩, fun g => ⟨?_, fun hg => ?_⟩⟩
  · obtain ⟨g, hg, rfl⟩ := (openMenu_iff hx0 hch u).1 hlmenu
    exact (h4 n g).2 hg
  · rw [← not_iff_not, h4 n g, not_lt]
  · intro hopen
    have hle := (repair_iff hx0 hch g Disturbance.none).2.1 hopen
    omega

/-- **NEGATIVE: without the outcome restriction, zero wins and closes
financing.** In the same equilibrium, at the first date, the size zero
carries the vote and financing is shut after a quiet date. So the result
above does not say the ballot guards its own lower end. It says that, given
the menu of sizes that keep financing open, the vote picks its least
element, and that least element is derived from the repair cost rather
than supplied. Guarding the menu is a separate question. -/
theorem unrestricted_menu_NEGATIVE [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hℓ : ∀ j, 0 < D.ℓ j) (hr : D.rule = VotingRulesOnMenu.majorityRule)
    (hx0 : InstitutionalViability x0) (hbud : x0.budget ≤ adminCost x0)
    (ha : 0 < adminCost x0) (hs : ∀ s, e s ≠ Disturbance.costSurge)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) (hu : 0 < u)
    (hl : ((2 * adminCost x0 : ℕ) : ℝ) * u ≤ lbar) :
    ∃ (m0 cT : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧
      (instV D e x0 (tightRule x0) P u).VoteEq cT z a ∧
      (instV D e x0 (tightRule x0) P u).Moves cT z a ⟨0, Fin.elim0⟩
        (ySize ((instV D e x0 (tightRule x0) P u).full cT) z a ⟨0, Fin.elim0⟩ 0) ∧
      ¬ FinancingOpen (riskStep x0 x0 0 Disturbance.none) := by
  obtain ⟨m0, cT, z, a, h1, h2, -, h4⟩ :=
    size_exact_equilibrium b hℓ hr hx0 hbud hs hP hP1 hu hl
  have hcost : 0 < repairCost x0 Disturbance.none := by
    unfold repairCost
    rw [adminCost_disturbed, budget_disturbed]
    simp
    omega
  have hroot : ihl (⟨0, Fin.elim0⟩ : IHist St) = [] := rfl
  obtain ⟨-, -, hbeat⟩ := h4 ⟨0, Fin.elim0⟩
  rw [hroot] at hbeat
  simp only [stateAt] at hbeat
  obtain ⟨hmoves, hcloses⟩ := hbeat 0
  refine ⟨m0, cT, z, a, h1, h2, ?_, hcloses hcost⟩
  have h0 : ((0 : ℕ) : ℝ) * u = 0 := by simp
  rw [← h0]
  exact hmoves.2 hcost

end Equilibrium

/-! ## Numbers -/

section Numbers

open CompleteLoopVoteTight CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness

/-- **Witness (PROVED).** The yearly economy of `yearD`, with a cut of
chance `1/4` a year and no last date. At the first date the least size that
keeps financing open after a quiet date is 100 units, 1% of output. No
size on the outcome menu beats the levy in force. Exactly the sizes below
100 units beat it, and each of those closes financing. -/
theorem size_exact_witness : ∃ (m0 cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ), 0 < m0 ∧
    (instV yearD shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (1 / 10000)).VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0) ∧
    (100 : ℝ) * (1 / 10000)
      ∈ openMenu canonicalInstitutionalState canonicalInstitutionalState (1 / 10000) ∧
    (∀ l ∈ openMenu canonicalInstitutionalState canonicalInstitutionalState (1 / 10000),
      (100 : ℝ) * (1 / 10000) ≤ l) ∧
    ∀ g : ℕ,
      ((instV yearD shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP (1 / 10000)).Moves cT z a ⟨0, Fin.elim0⟩
        (ySize ((instV yearD shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP (1 / 10000)).full cT) z a ⟨0, Fin.elim0⟩
          (g * (1 / 10000))) ↔ g < 100) ∧
      (g < 100 → ¬ FinancingOpen
        (riskStep canonicalInstitutionalState canonicalInstitutionalState g
          Disturbance.none)) := by
  obtain ⟨m0, cT, z, a, h1, h2, h3, h4⟩ := size_exact_equilibrium (St := Bool)
    (e := shock) (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
    yearD_base (fun _ => by norm_num [CompleteLoopVoteTreeWitness.yearD]) rfl canonical_institutional_viability canonical_tight.1
    (fun s => by cases s <;> decide) (fun _ s => by cases s <;> norm_num [cutP])
    cutP_law.2 (by norm_num) (by rw [canonical_tight.2]; norm_num)
  have hcost : repairCost canonicalInstitutionalState Disturbance.none = 100 := by decide
  obtain ⟨hmem, hmenu, hbeat⟩ := h4 ⟨0, Fin.elim0⟩
  have hroot : ihl (⟨0, Fin.elim0⟩ : IHist Bool) = [] := rfl
  rw [hroot] at hmem hmenu hbeat
  simp only [stateAt, hcost] at hmem hmenu hbeat
  refine ⟨m0, cT, z, a, h1, h2, h3, hmem, fun l hl => (hmenu l hl).1, hbeat⟩

end Numbers

end CompleteLoopAmendSizeExact

#print axioms CompleteLoopAmendSizeExact.openMenu_iff
#print axioms CompleteLoopAmendSizeExact.least_openMenu
#print axioms CompleteLoopAmendSizeExact.ySize_sub
#print axioms CompleteLoopAmendSizeExact.size_exact_equilibrium
#print axioms CompleteLoopAmendSizeExact.unrestricted_menu_NEGATIVE
#print axioms CompleteLoopAmendSizeExact.size_exact_witness
