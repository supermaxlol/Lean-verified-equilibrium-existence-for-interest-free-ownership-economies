/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreFirstCharter

/-!
# A clause that claims can't close

A **clause** says how the voting rule may be changed: weights and a quota. It covers itself. `CoreFirstCharter` shows that a rule by claims, changed by claims, never
goes. Here the clause is written apart from the rule.

## PROVED

- `clause_open`: a clause that counts heads, labour or any other weights that claims don't move is **open** for every group above its quota: the group is
  decisive under it at every division of claims. Then the clause stays unless some member of the group agrees to change it, along every history (`clause_stays`).
- `claims_clause_closes`: a clause that counts claims is open for no group but everybody, at any quota.
- `heads_clause_opens`: in the town of `CoreFirstCharter`, run by claims, the workers all gain from the other path at every node with a levy. So a clause by
  heads lets them carry it at every node, while the clause by claims never does (`by_claims`). The clause decides, not the rule.
- `heads_clause_witness`: the same at yearly numbers.

## NEGATIVE

- `no_neutral_clause_NEGATIVE`: no clause is open for two groups that have no member in common. When the weights don't move, whoever is decisive once is decisive for ever.
  So where two groups always disagree, at each division of claims at most one of the two can carry a change.
  If the weights don't move with claims, it is the same one for ever.

## Limits

- A clause is weights and a quota of at least a half. Clauses by lot, by turns or with two chambers are not covered.
- `heads_clause_opens` judges the other path as `CoreRuleKeepsItself` does: prices are given to each voter, and capital stays as it is.
- That people obey the clause is assumed. Law and force are not modelled.
-/

namespace CoreOpenClause

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CrraGeneralSigma CoreRuleKeepsItself CoreFirstCharter VotingRulesOnMenu
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq)
open CoreOneWhenUnlike (odds eats_pay)

universe u

/-! ## Clauses -/

section Clause

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Open for `B`**: `B` is decisive under the clause at every division of claims. -/
def OpenFor (cl : VotingRule I) (B : Finset I) : Prop :=
  ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → VotingPower.Decisive (cl.weights x) cl.quota B

/-- **A clause whose weights don't move with claims is open for every group above its quota (PROVED).** Nothing passes under it when all of the group are
against. -/
theorem clause_open {cl : VotingRule I} {w : I → ℝ} (hw : ∀ x, cl.weights x = w) {B : Finset I} (hB : cl.quota * ∑ i, w i < ∑ i ∈ B, w i)
    (hq : 1 / 2 ≤ cl.quota) :
    OpenFor cl B ∧ ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → ∀ G : Finset I, (∀ i ∈ B, i ∉ G) → ¬ VotingPower.Decisive (cl.weights x) cl.quota G := by
  have h : ∀ x, VotingPower.Decisive (cl.weights x) cl.quota B := fun x => by rw [hw]; exact hB
  refine ⟨fun x _ _ => h x, fun x hx G hG hd => ?_⟩
  obtain ⟨i, h1, h2⟩ := decisive_meet (cl.weights_nonneg x hx) hq (h x) hd
  exact hG i h1 h2

/-- **A clause that counts claims is open for no group but everybody (PROVED)**, at any quota. Give all claims to somebody outside. -/
theorem claims_clause_closes {cl : VotingRule I} (hw : ∀ x, cl.weights x = x) (hq : 0 ≤ cl.quota) {B : Finset I} (hB : B ≠ univ) :
    ¬ OpenFor cl B := by
  intro h
  obtain ⟨i, hi⟩ : ∃ i, i ∉ B := by
    by_contra hno
    push Not at hno
    exact hB (eq_univ_of_forall hno)
  have h1 := h (fun j => if j = i then 1 else 0) (fun j => by split_ifs <;> norm_num) (by simp)
  rw [hw] at h1
  unfold VotingPower.Decisive VotingPower.weight at h1
  have h2 : ∑ j ∈ B, (if j = i then (1 : ℝ) else 0) = 0 := sum_eq_zero fun j hj => ite_eq_right (by rintro rfl; exact hi hj)
  have h3 : ∑ j, (if j = i then (1 : ℝ) else 0) = 1 := by simp
  rw [h2, h3] at h1
  linarith

/-- **No clause is open for all (NEGATIVE).** Take any clause with a quota of at least a half, and two groups with no member in common.

1. It is not open for both. At no division of claims are both decisive.
2. If its weights don't move with claims, whoever is decisive at one division is decisive at every other. -/
theorem no_neutral_clause_NEGATIVE [Nonempty I] (cl : VotingRule I) (hq : 1 / 2 ≤ cl.quota) {G B : Finset I} (hGB : Disjoint G B) :
    ¬ (OpenFor cl G ∧ OpenFor cl B) ∧
      (∀ x : I → ℝ, (∀ i, 0 ≤ x i) → ¬ (VotingPower.Decisive (cl.weights x) cl.quota G ∧ VotingPower.Decisive (cl.weights x) cl.quota B)) ∧
      ∀ w : I → ℝ, (∀ x, cl.weights x = w) → ∀ x y : I → ℝ,
        VotingPower.Decisive (cl.weights x) cl.quota G → VotingPower.Decisive (cl.weights y) cl.quota G := by
  have h2 : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → ¬ (VotingPower.Decisive (cl.weights x) cl.quota G ∧ VotingPower.Decisive (cl.weights x) cl.quota B) :=
    fun x hx => VotingPower.quota_proper (cl.weights_nonneg x hx) hq hGB
  refine ⟨fun h => ?_, h2, fun w hw x y h => by rw [hw] at h ⊢; exact h⟩
  obtain ⟨i⟩ := id ‹Nonempty I›
  have h3 : ∀ j, (0 : ℝ) ≤ if j = i then 1 else 0 := fun j => by split_ifs <;> norm_num
  have h4 : ∑ j, (if j = i then (1 : ℝ) else 0) = 1 := by simp
  exact h2 _ h3 ⟨h.1 _ h3 h4, h.2 _ h3 h4⟩

/-- **A history of clauses.** The clause may differ after every shock. It changes from a node to the next only when a group that is decisive under the clause in
force agrees. `x` are the parts of all claims and `yes n i` says that `i` agrees at `n`. -/
def Lawful {S : Type u} (cl : IHist S → VotingRule I) (x : IHist S → I → ℝ) (yes : IHist S → I → Prop) : Prop :=
  ∀ n s, cl (ich n s) ≠ cl n → ∃ G : Finset I, VotingPower.Decisive ((cl n).weights (x n)) (cl n).quota G ∧ ∀ i ∈ G, yes n i

/-- **An open clause stays (PROVED)** along every history in which nobody of the group agrees to change it, however claims move. -/
theorem clause_stays {S : Type u} {cl : IHist S → VotingRule I} {x : IHist S → I → ℝ} {yes : IHist S → I → Prop} (h : Lawful cl x yes)
    (hx : ∀ n i, 0 ≤ x n i) (hx1 : ∀ n, ∑ i, x n i = 1) {B : Finset I} {c0 : VotingRule I} (h0 : ∀ n, ipar n = none → cl n = c0)
    (hq : 1 / 2 ≤ c0.quota) (ho : OpenFor c0 B) (hno : ∀ n, ∀ i ∈ B, ¬ yes n i) (n : IHist S) : cl n = c0 := by
  refine (itree S).induction (fun n => cl n = c0) h0 (fun n m hn ih => ?_) n
  obtain ⟨s, rfl⟩ := ich_of_par hn
  by_contra hne
  obtain ⟨G, h1, h2⟩ := h m s (by rw [ih]; exact hne)
  rw [ih] at h1
  obtain ⟨i, h3, h4⟩ := decisive_meet (c0.weights_nonneg _ (hx m)) hq (ho _ (hx m) (hx1 m)) h1
  exact hno m i h3 (h2 i h4)

end Clause

/-! ## In the town -/

section Town

variable {S : Type u} [Fintype S] [Nonempty S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} [W.Plain] {lbar Kb : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ} {P : I → Prop}

/-- **A worker who never saves gains from every path that puts more of the levy on claims (PROVED).** -/
theorem worker_gains (T : Town W P lbar k Kb) (h : W.VoteEq (capTot W.P) z a) {j : I} (hj : ¬ P j) {n : IHist S} (hn : 0 < W.lam n)
    {t : IHist S → ℝ} (ht : ∀ m, z m 2 ≤ t m) (htn : z n 2 < t n) : PathGains W (capTot W.P) z a j n t := by
  have b := T.base
  have hx := T.owners.rest j hj
  have ha : a j = fun _ => 0 := funext fun m => workers_idle T h hj m
  have hy : ∀ m, 0 < W.y (capTot W.P) z j m := fun m => by
    rw [VInf.Plain.y]; exact mul_pos (T.works hj) (all_links T h m).covers.2
  have hlab : ∀ m, 0 < W.lab j m := fun m => by rw [VInf.Plain.lab]; exact T.works hj
  have hle : ∀ m, W.y (capTot W.P) z j m ≤ W.y (capTot W.P) (withSplit z t) j m := fun m => by
    rw [pay_split]
    linarith [mul_nonneg (hlab m).le (mul_nonneg (mul_nonneg (sub_nonneg.2 (ht m)) (T.ok.lam_nonneg m)) (out_pos T h m).le)]
  have hlt : W.y (capTot W.P) z j n < W.y (capTot W.P) (withSplit z t) j n := by
    rw [pay_split]
    linarith [mul_pos (hlab n) (mul_pos (mul_pos (sub_pos.2 htn) hn) (out_pos T h n))]
  have hy' : ∀ m, 0 < W.y (capTot W.P) (withSplit z t) j m := fun m => (hy m).trans_le (hle m)
  have hσ := b.σ_gt_one j
  have hπ : ∀ m, 0 < odds W j m := fun m => mul_pos (pow_pos (b.reg.β_pos j) _) (T.ok.pr_pos m)
  set v : IHist S → ℝ := fun m => odds W j m * (crraUtility (W.σ j) (W.y (capTot W.P) (withSplit z t) j m)
    - crraUtility (W.σ j) (W.y (capTot W.P) z j m)) with hv
  have hv0 : ∀ m, 0 ≤ v m := fun m => mul_nonneg (hπ m).le
    (sub_nonneg.2 (CompleteLoopTreeRange.crra_mono (by linarith) (by linarith) (hy m) (hle m)))
  have hvn : 0 < v n := mul_pos (hπ n) (sub_pos.2 (by
    obtain ⟨h6, h7⟩ := crra_supergradient_general (by linarith : 0 < W.σ j) (by linarith) (hy' n)
    have h8 := h7 _ (hy n)
    have h9 := mul_pos h6 (sub_pos.2 hlt)
    linarith))
  refine ⟨a j, h.limits j, fun _ _ => rfl, fun m => ?_, v n, hvn, ?_⟩
  · rw [ha, eats_pay hx]; exact hy' m
  refine (eventually_gt_atTop n.1).frequently.mono fun N hN => ?_
  have h1 : v n ≤ dsum N v := by
    unfold dsum
    have h5 : ∑ w : Fin n.1 → S, v ⟨n.1, w⟩ ≤ ∑ t ∈ range N, ∑ w : Fin t → S, v ⟨t, w⟩ :=
      single_le_sum (f := fun t => ∑ w : Fin t → S, v ⟨t, w⟩) (fun t _ => sum_nonneg fun w _ => hv0 _) (mem_range.2 hN)
    exact (single_le_sum (f := fun w : Fin n.1 → S => v ⟨n.1, w⟩) (fun w _ => hv0 _) (mem_univ n.2)).trans h5
  have h2 : valN (W.at (capTot W.P) (withSplit z t) (W.y (capTot W.P) (withSplit z t))) 0 j (a j) N
      = valN (W.at (capTot W.P) z (W.y (capTot W.P) z)) 0 j (a j) N + dsum N v := by
    unfold valN dsum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    show odds W j ⟨r, w⟩ * crraE (W.σ j) (cN (W.house (capTot W.P)) (W.r (capTot W.P) (withSplit z t))
        (W.y (capTot W.P) (withSplit z t)) j (a j) ⟨r, w⟩)
      = odds W j ⟨r, w⟩ * crraE (W.σ j) (cN (W.house (capTot W.P)) (W.r (capTot W.P) z) (W.y (capTot W.P) z) j (a j) ⟨r, w⟩) + v ⟨r, w⟩
    rw [ha, eats_pay hx, eats_pay hx, crraE_eq (hy' _), crraE_eq (hy _), hv]
    ring
  rw [h2]; linarith

/-- **A clause by heads opens a town run by claims (PROVED).** The rule in force is votes by claims, and it puts the levy on work. At every node with a levy there is a path of splits, on the
ballot everywhere, from which every worker gains. The workers are decisive under a clause by heads, at that node and at every other. Under the clause by claims no such path is
ever carried. -/
theorem heads_clause_opens [DecidablePred P] (T : Town W P lbar k Kb) (hr : W.rule = majorityRule)
    (hm : Fintype.card I < 2 * (univ.filter fun j => ¬ P j).card) (hlt : W.tlo < W.thi) (h : W.VoteEq (capTot W.P) z a) :
    OpenFor (headsRule I) (univ.filter fun j => ¬ P j) ∧
      (∀ n, 0 < W.lam n → ∃ t, PathFrom W z n t ∧ ∀ j ∈ univ.filter (fun j => ¬ P j), PathGains W (capTot W.P) z a j n t) ∧
      KeepsItself W (capTot W.P) z a := by
  classical
  obtain ⟨h1, h2⟩ := by_claims T hr h
  refine ⟨(clause_open (w := fun _ => 1) (fun _ => rfl) ?_ le_rfl).1, fun n hn => ?_, h2⟩
  · show 1 / 2 * ∑ _j : I, (1 : ℝ) < ∑ _j ∈ univ.filter fun j => ¬ P j, (1 : ℝ)
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, card_univ]
    have : (Fintype.card I : ℝ) < 2 * ((univ.filter fun j => ¬ P j).card : ℝ) := by exact_mod_cast hm
    linarith
  have hm2 : ∀ m, z m 2 ∈ Set.Icc W.tlo W.thi := fun m => by
    have := h.split_mem m; rwa [VInf.Plain.lo, VInf.Plain.hi] at this
  refine ⟨fun m => if Below (itree S) n m then W.thi else z m 2, fun m => ⟨?_, fun hb => ite_eq_right hb⟩, fun j hj => ?_⟩
  · rw [VInf.Plain.lo, VInf.Plain.hi]
    beta_reduce
    split_ifs
    · exact ⟨T.base.tlo_le, le_rfl⟩
    · exact hm2 m
  · refine worker_gains T h (mem_filter.1 hj).2 hn (fun m => ?_) ?_
    · split_ifs
      · exact (hm2 m).2
      · exact le_rfl
    · rw [ite_eq_left Below.refl, h1 n hn]; exact hlt

/-- **Witness (PROVED, non-vacuity).** The yearly town of `first_charter_witness`: one owner and two workers. Run by claims it has an outcome, the levy is on work, and at every
node both workers gain from the other path. -/
theorem heads_clause_witness : ∃ q b : ℝ, 0 < q ∧ 0 < b ∧ b < 1 ∧
    (∃ z a, (charter (threeW ![true, false, false] 1 (1 / 2) q b) majorityRule).VoteEq q z a) ∧
    ∀ z a, (charter (threeW ![true, false, false] 1 (1 / 2) q b) majorityRule).VoteEq q z a →
      KeepsItself (charter (threeW ![true, false, false] 1 (1 / 2) q b) majorityRule) q z a ∧
      ∀ n, ∃ t, PathFrom (charter (threeW ![true, false, false] 1 (1 / 2) q b) majorityRule) z n t ∧
        PathGains (charter (threeW ![true, false, false] 1 (1 / 2) q b) majorityRule) q z a 1 n t ∧
        PathGains (charter (threeW ![true, false, false] 1 (1 / 2) q b) majorityRule) q z a 2 n t := by
  obtain ⟨q, b, Kb, hq, hb, hb1, T⟩ := three_town (o := ![true, false, false]) (m := 1) (l := 1 / 2) one_pos (by norm_num)
    (by simp only [Fin.sum_univ_three]; norm_num) (by norm_num [Fin.sum_univ_three])
  have hcq : capTot (charter (threeW ![true, false, false] 1 (1 / 2) q b) majorityRule).P = q := by show ∑ _j : Fin 1, q = q; simp
  have T1 := T.under (r := majorityRule) le_rfl fun j => continuous_apply j
  have o1 := T1.outcome
  have p1 := fun z a h => heads_clause_opens (z := z) (a := a) T1 rfl (by decide) (show (0 : ℝ) < 1 from one_pos) h
  rw [hcq] at o1 p1
  refine ⟨q, b, hq, hb, hb1, o1, fun z a h => ⟨(p1 z a h).2.2, fun n => ?_⟩⟩
  obtain ⟨t, h1, h2⟩ := (p1 z a h).2.1 n (three_lam _ _ _ _ _ n)
  exact ⟨t, h1, h2 1 (by simp), h2 2 (by simp)⟩

end Town

end CoreOpenClause

#print axioms CoreOpenClause.clause_open
#print axioms CoreOpenClause.claims_clause_closes
#print axioms CoreOpenClause.no_neutral_clause_NEGATIVE
#print axioms CoreOpenClause.clause_stays
#print axioms CoreOpenClause.worker_gains
#print axioms CoreOpenClause.heads_clause_opens
#print axioms CoreOpenClause.heads_clause_witness
