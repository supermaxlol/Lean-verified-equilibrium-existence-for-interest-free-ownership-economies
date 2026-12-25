/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmendForever

/-!
# The exact size of the levy on the ballot

So far people could replace the levy rule. Here the size of the levy itself is
on the ballot at every node, next to who pays and how much is invested, and
the economy has no last date. Voters look at their own dues.

## PROVED

- `size_ballot`: under votes by claims, the levy in force at a node stands
  against a menu of sizes exactly when no size on the menu is smaller.
- `tight_least`: the tight levy is the least that keeps financing open after a
  quiet date.
- `levy_size_equilibrium`: from primitives there is a vote equilibrium with no
  last date in which the tight levy also stands on this ballot. At each node a
  number of units beats it exactly when it would leave financing shut after a
  quiet date.
- `size_witness`: yearly numbers. At the first date the sizes that win against
  100 units are those below 100.

## NEGATIVE

- `zero_on_menu_NEGATIVE`: put zero on the menu and zero wins, at every node. So
  this ballot does not guard its own lower end. `CompleteLoopAmendForever`
  does, for voters who compare whole economies.

## Limits

- The menu holds the sizes that keep financing open after a quiet date.
  `CompleteLoopAmendSizeExact` defines it by that outcome and derives its
  lower end.
- Voters take the gates as given, and also output, returns and the split. A
  levy above the tight one could also cover a cut. These voters do not count
  that in its favour.
- Sizes are whole units of administration, and one unit costs the given share
  `u` of output.
- Votes go by claims with a simple majority.
- Every shock has a positive chance, shocks to the running costs of the
  institution are left out, and every household has some labour.
-/

namespace CompleteLoopAmendSize

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteMarket CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange
  CompleteLoopVoteTreeCut CompleteLoopAmend CompleteLoopAmendMotion CompleteLoopAmendForever
  CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (IChance)
open CompleteLoopRepairInfinite (ihl reach_all)

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

open Classical in
/-- **Incomes when the size of the levy at node `n` becomes `l`**: each household
saves or pays its part of the difference there. Gates, output, returns and
the split are taken as given. -/
noncomputable def ySize (V : VTree (IHist S) I κ J) (z : Plan (IHist S)) (a : I → IHist S → ℝ)
    (n : IHist S) (l : ℝ) (j : I) (k : IHist S) : ℝ :=
  (nums V plain z).2 j k + if k = n then (V.lam n - l) * yN V plain z n * bears V z a n j else 0

section Ballot

variable {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- Nobody who owes a part that is not negative gains from a larger levy. -/
theorem larger_no_gain (b : VoteBase W.toVData lbar) (h : InfOK W lbar k) (hA : W.Alloc c z a)
    {n : IHist S} {l : ℝ} (hl : W.lam n ≤ l) {j : I} (hY : 0 ≤ yN (W.full c) plain z n)
    (hB : 0 ≤ bears (W.full c) z a n j) : ¬ W.Gains c z a j n (ySize (W.full c) z a n l) := by
  classical
  intro hG
  have h1 := gain_pos_inf (N0 := n.1 + 1) hA b.σ_gt_one (fun i m =>
    mul_pos (pow_pos (b.reg.β_pos i) _) (h.pr_pos m)) h.open_or (fun m hm => by
      show (nums (W.full c) plain z).2 j m + _ - (nums (W.full c) plain z).2 j m = 0
      rw [ite_eq_right (fun e => by rw [e] at hm; omega)]; ring) hG
  rw [dsum_one (Nat.lt_succ_self n.1) _ fun m hm => by
    show mu _ _ _ _ _ _ * ((nums (W.full c) plain z).2 j m + _ - (nums (W.full c) plain z).2 j m) = 0
    rw [ite_eq_right hm]; ring] at h1
  refine absurd h1 (not_lt.2 ?_)
  have h2 : 0 ≤ mu (W.full c) plain z a j n := mul_nonneg
    (mul_pos (pow_pos (b.reg.β_pos j) _) (h.pr_pos n)).le (Real.rpow_nonneg (hA.pos j n).le _)
  refine mul_nonpos_of_nonneg_of_nonpos h2 ?_
  show (nums (W.full c) plain z).2 j n + (if n = n then _ else _) - (nums (W.full c) plain z).2 j n ≤ 0
  rw [ite_eq_left rfl]
  have h3 : (W.full c).lam n - l ≤ 0 := sub_nonpos.2 hl
  have h4 := mul_nonneg (mul_nonneg (neg_nonneg.2 h3) hY) hB
  linarith

/-- Everybody who owes part of the levy gains from a smaller one. -/
theorem smaller_gain (b : VoteBase W.toVData lbar) (h : InfOK W lbar k) (hA : W.Alloc c z a)
    {n : IHist S} {l : ℝ} (hl : l < W.lam n) {j : I} (hY : 0 < yN (W.full c) plain z n)
    (hB : 0 < bears (W.full c) z a n j) : W.Gains c z a j n (ySize (W.full c) z a n l) := by
  classical
  have h0 : 0 < ((W.full c).lam n - l) * yN (W.full c) plain z n * bears (W.full c) z a n j :=
    mul_pos (mul_pos (sub_pos.2 hl) hY) hB
  refine raise_gain hA (b.σ_gt_one j) (b.reg.β_pos j) h.pr_pos (fun m => ?_) ?_
  · refine le_add_of_nonneg_right ?_
    split_ifs
    · exact h0.le
    · exact le_rfl
  · refine lt_add_of_pos_right _ ?_
    rw [ite_eq_left rfl]; exact h0

/-- **The vote picks the least size on the menu (PROVED).** Votes go by claims and
voters see their own dues. In an equilibrium with no last date and with
capital everywhere, the levy in force at a node stands against every size on a
menu exactly when no size on the menu is smaller. -/
theorem size_ballot [Nonempty S] [W.Plain] (b : VoteBase W.toVData lbar) (hℓ : ∀ j, 0 < W.ℓ j)
    (h : InfOK W lbar k)
    (hr : W.rule = VotingRulesOnMenu.majorityRule) (hA : W.Alloc c z a) (hz : ∀ n, 0 < z n 0)
    (n : IHist S) (menu : Set ℝ) :
    (∀ l ∈ menu, ¬ W.Moves c z a n (ySize (W.full c) z a n l)) ↔ ∀ l ∈ menu, W.lam n ≤ l := by
  have hK := kN_pos_inf (c := c) b hz n
  have hY : 0 < yN (W.full c) plain z n :=
    b.mreg.Y_pos (cap_pos_inf (c := c) b hz hA.build hA.share_mem n).1 hK
  have hx := share_nonneg_inf b hA hz n
  have hτ := (W.full c).wide (hA.split_mem n)
  have hℓ' : ∀ j, W.ℓ j = (W.full c).lab j n := fun j => by
    show _ = W.lab j n; rw [VInf.Plain.lab (W := W)]
  have hr' : ∀ n, (W.full c).rl n = VotingRulesOnMenu.majorityRule := fun n => by
    show W.rl n = _; rw [VInf.Plain.rl (W := W)]; exact hr
  have hx1 : ∑ j, xN (W.full c) plain z a n j = 1 := by
    have h1 := owned_inf (c := c) b hA.clear n
    unfold xN
    rw [← sum_div]
    exact (congrArg (· / _) h1).trans (div_self hK.ne')
  refine forall₂_congr fun l _ => ⟨fun hn => ?_, fun hl => ?_⟩
  · by_contra hlt
    obtain ⟨G, hG, hpay⟩ := payers_decide (V := W.full c) (hr' n) (fun j => hℓ' j ▸ hℓ j) hx hx1
      ⟨b.tlo_nonneg.trans hτ.1, hτ.2.trans b.thi_le_one⟩
    exact hn ⟨G, hG, fun i hi => smaller_gain b h hA (not_le.1 hlt) hY (hpay i hi)⟩
  · rintro ⟨G, hG, hg⟩
    obtain ⟨i, hi⟩ := decisive_nonempty (W.keep.quota b.quota n) hx hG
    refine larger_no_gain b h hA hl hY.le ?_ (hg i hi)
    exact add_nonneg (mul_nonneg (hx i) (b.tlo_nonneg.trans hτ.1))
      (mul_nonneg (hℓ' i ▸ b.ℓ_nonneg i) (sub_nonneg.2 (hτ.2.trans b.thi_le_one)))

end Ballot

/-! ## The tight levy is what the ballot gives -/

section Tight

variable {St : Type u} [Fintype St] {e : St → Disturbance} {x0 : InstitutionalState}
  {P : List St → St → ℝ} {D : VData I κ J} {u lbar : ℝ}

omit [Fintype St] in
/-- **The tight levy is the least one that keeps financing open after a quiet
date (PROVED).** -/
theorem tight_least (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0)
    (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St) :
    levyAt e x0 (tightRule x0) h
      = repairCost (stateAt e x0 (tightRule x0) h) Disturbance.none := by
  obtain ⟨h1, h2, h3, -⟩ := tight_stock hx0 hb hs h
  have h4 := raise_levy (e := e) hx0 (adminCost x0) (2 * adminCost x0) h
  have h5 : repairCost (stateAt e x0 (tightRule x0) h) Disturbance.none
      = 2 * adminCost (stateAt e x0 (tightRule x0) h) - (stateAt e x0 (tightRule x0) h).budget := by
    unfold repairCost; rfl
  rw [h5, h1]
  by_cases ho : FinancingOpen (stateAt e x0 (tightRule x0) h)
  · rw [h2 ho]
    refine (h4.1 ho).trans ?_
    omega
  · rw [h3 ho]
    exact (h4.2 ho).trans (Nat.sub_zero _).symm

/-- **An equilibrium with the size of the levy on the ballot, and no last date
(PROVED).** From primitives. At every node people vote on who pays, on
investment, and on how many units the levy raises. The menu holds every
number of units that keeps financing open after a quiet date. The levy in
force is the tight one, and no size on the menu beats it. Put on the menu
one size that would let financing shut after a quiet date, zero for
instance, and it wins the vote at that node. -/
theorem levy_size_equilibrium [DecidableEq St] [Nonempty St] [Nonempty I] (b : VoteBase D lbar)
    (hℓ : ∀ j, 0 < D.ℓ j) (hr : D.rule = VotingRulesOnMenu.majorityRule) (hx0 : InstitutionalViability x0)
    (hbud : x0.budget ≤ adminCost x0) (hs : ∀ s, e s ≠ Disturbance.costSurge)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) (hu : 0 < u)
    (hl : ((2 * adminCost x0 : ℕ) : ℝ) * u ≤ lbar) :
    ∃ m0 cT z a, 0 < m0 ∧ (instV D e x0 (tightRule x0) P u).VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0) ∧
      ∀ (n : IHist St) (g : ℕ),
        ¬ (instV D e x0 (tightRule x0) P u).Moves cT z a n
            (ySize ((instV D e x0 (tightRule x0) P u).full cT) z a n (g * u)) ↔
          repairCost (stateAt e x0 (tightRule x0) (ihl n)) Disturbance.none ≤ g := by
  have hf : tightRule x0 ∈ Keeps (St := St) (adminCost x0) (2 * adminCost x0) := fun h x => by
    unfold tightRule raiseRule
    split_ifs with hx
    · exact ⟨le_rfl, fun _ => le_rfl⟩
    · exact ⟨by omega, fun h => absurd h hx⟩
  have hok := inst_ok (D := D) hx0 hs hP hP1 hu.le hl hf
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5⟩ :=
    vote_equilibrium_no_last_date (W := instV D e x0 (tightRule x0) P u) b hok (fun j => Or.inl (hℓ j))
  refine ⟨m0, cT, z, a, h1, h3, fun n => (h4 n).1, fun n g => ?_⟩
  have h6 := size_ballot (W := instV D e x0 (tightRule x0) P u) b hℓ hok hr h3.toAlloc
    (fun n => h1.trans_le (h4 n).1) n {(g : ℝ) * u}
  simp only [Set.mem_singleton_iff, forall_eq] at h6
  rw [h6, ← tight_least hx0 hbud hs]
  show (levyAt e x0 (tightRule x0) (ihl n) : ℝ) * u ≤ g * u ↔ _
  rw [mul_le_mul_iff_left₀ hu, Nat.cast_le]

/-- **NEGATIVE: zero on the menu ends the levy.** In the same equilibrium the
size zero wins the vote at every node, for a cost of administration above
zero. So this ballot does not guard its own lower end. Voters who compare
whole economies do, by `voters_guard_the_limit`. -/
theorem zero_on_menu_NEGATIVE [Nonempty St] (b : VoteBase D lbar)
    (hℓ : ∀ j, 0 < D.ℓ j) (hr : D.rule = VotingRulesOnMenu.majorityRule) (ha : 0 < adminCost x0) {k : ℕ} (hu : 0 < u)
    (hok : InfOK (instV D e x0 (tightRule x0) P u) lbar k) {c : ℝ} {z : Plan (IHist St)}
    {a : I → IHist St → ℝ} (hA : (instV D e x0 (tightRule x0) P u).Alloc c z a)
    (hz : ∀ n, 0 < z n 0) (n : IHist St) :
    (instV D e x0 (tightRule x0) P u).Moves c z a n
      (ySize ((instV D e x0 (tightRule x0) P u).full c) z a n 0) := by
  by_contra hn
  have h1 := (size_ballot (W := instV D e x0 (tightRule x0) P u) b hℓ hok hr hA hz n {0}).1
    (fun l hl => by rw [Set.mem_singleton_iff.1 hl]; exact hn) 0 rfl
  have h2 : 0 < levyAt e x0 (tightRule x0) (ihl n) := by
    unfold levyAt tightRule raiseRule
    split_ifs <;> omega
  have h3 : (0 : ℝ) < levyAt e x0 (tightRule x0) (ihl n) * u := mul_pos (Nat.cast_pos.2 h2) hu
  exact absurd h1 (not_le.2 h3)

end Tight

/-! ## Numbers -/

section Numbers

open CompleteLoopVoteTight CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness

/-- **Witness (PROVED).** The yearly economy of `yearD`, with a cut of chance
`1/4` a year and no last date. At the first date the levy is 100 units, 1% of
output. The sizes that beat it at that node are exactly those below 100. -/
theorem size_witness : ∃ m0 cT z a, 0 < m0 ∧
    (instV yearD shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (1 / 10000)).VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0) ∧ ∀ g : ℕ,
      (instV yearD shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        (1 / 10000)).Moves cT z a ⟨0, Fin.elim0⟩
          (ySize ((instV yearD shock canonicalInstitutionalState
            (tightRule canonicalInstitutionalState) cutP (1 / 10000)).full cT) z a ⟨0, Fin.elim0⟩
            (g * (1 / 10000))) ↔ g < 100 := by
  obtain ⟨m0, cT, z, a, h1, h2, h3, h4⟩ := levy_size_equilibrium (St := Bool) (e := shock)
    (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000) yearD_base (fun _ => by norm_num [CompleteLoopVoteTreeWitness.yearD]) rfl
    canonical_institutional_viability canonical_tight.1 (fun s => by cases s <;> decide)
    (fun _ s => by cases s <;> norm_num [cutP]) cutP_law.2 (by norm_num)
    (by rw [canonical_tight.2]; norm_num)
  refine ⟨m0, cT, z, a, h1, h2, h3, fun g => ?_⟩
  rw [← not_iff_not, h4]
  have h5 : repairCost (stateAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) (ihl (⟨0, Fin.elim0⟩ : IHist Bool))) Disturbance.none
      = 100 := by
    show repairCost canonicalInstitutionalState Disturbance.none = 100
    decide
  rw [h5, not_lt]

end Numbers

end CompleteLoopAmendSize

#print axioms CompleteLoopAmendSize.larger_no_gain
#print axioms CompleteLoopAmendSize.smaller_gain
#print axioms CompleteLoopAmendSize.size_ballot
#print axioms CompleteLoopAmendSize.tight_least
#print axioms CompleteLoopAmendSize.levy_size_equilibrium
#print axioms CompleteLoopAmendSize.zero_on_menu_NEGATIVE
#print axioms CompleteLoopAmendSize.size_witness
