/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeCut
import CompleteLoopVoteNode
import CompleteLoopRepairSurge
import CompleteLoopAmend

/-!
# The complete loop with no last date, for any levy rule

Work in progress.
-/

namespace CompleteLoopVoteTreeJoin

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange
open CompleteLoopTreeRangeInfinite (ich ipar_ich)

universe u

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The voting economy on the infinite tree of shocks under a levy rule `f`**:
the levy is the rule's levy in units of `u` of output, financing is open where
the institution is viable, and the chance of a history is its probability. -/
noncomputable def onTree (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St)
    (P : List St → St → ℝ) (D : VData I κ J) (u : ℝ) : VInf St I κ J :=
  { D with
    lam := fun n => levyAt e x0 f (ihl n) * u
    kap := fun n => switchAt e x0 f (ihl n)
    pr := fun n => histProb P (ihl n) }

variable {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St}
  {P : List St → St → ℝ} {D : VData I κ J} {u lbar : ℝ} {k : ℕ}

theorem onTree_full (c : ℝ) :
    (onTree e x0 f P D u).full c = voteOn (itree St) ihl e x0 f P D u (fun _ => c) := rfl

/-- **The rule's economy meets the conditions on the tree (PROVED).** -/
theorem onTree_ok [Fintype St] (hu : 0 ≤ u) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    InfOK (onTree e x0 f P D u) lbar k where
  lam_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) hu
  lam_le := hlev
  open_or := fun n => by
    show switchAt e x0 f _ = 0 ∨ switchAt e x0 f _ = 1
    unfold switchAt; split_ifs <;> simp
  rows := hrow
  pr_pos := fun n => (histProb_pos_iff (fun h s => (hP h s).le) _).2 (reach_all hP _)
  pr_root := fun h => by simp [onTree, ihl, histProb]
  pr_sum := fun n => by
    show ∑ s, histProb P (ihl (ich n s)) = histProb P (ihl n)
    simp only [ihl_ich]; exact histProb_sum hP1 _

/-- **Everything the loop says, with no last date.** The vote equilibrium, the
chain at every node (with the goods balance and every use of output named), and
the settlement between each node and the next, whichever shock comes. -/
structure Complete [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St)
    (P : List St → St → ℝ) (D : VData I κ J) (u c : ℝ) (z : Plan (IHist St))
    (a : I → IHist St → ℝ) : Prop where
  votes : (onTree e x0 f P D u).VoteEq c z a
  chain : ∀ n, NodeChain (itree St) ihl e x0 f P (voteOn (itree St) ihl e x0 f P D u fun _ => c) z a n
  split : ∀ m n, ipar n = some m →
    VoteSplit ihl e x0 f u (voteOn (itree St) ihl e x0 f P D u fun _ => c) z a m n

/-- **The complete loop with no last date, for any levy rule (PROVED).** Take a
levy rule whose levies cost at most `lbar` of output and whose closures come at
most `k` in a row, chances that are positive at every history and add up, and
households that each have some labour. Then there is a vote equilibrium with no
last date in which the chain holds at every node, output is used up by named
uses at every node, and the settlement holds between each node and the next.
Capital stays in `[m0, M]` and capacity in `[cT, ch]`. -/
theorem complete_no_last_date [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hℓ : ∀ j, 0 < D.ℓ j) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      Complete e x0 f P D u cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hv, hband, hcap, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := onTree e x0 f P D u) b (onTree_ok hu hP hP1 hlev hrow) hℓ
  set V := voteOn (itree St) ihl e x0 f P D u fun _ => cT
  have hK : ∀ n, 0 < kN V plain z n := fun n => by
    show 0 < kN ((onTree e x0 f P D u).full cT) plain z n
    unfold kN
    rcases ((onTree e x0 f P D u).full cT).tr.par n with _ | p
    · exact b.reg.K0_pos
    · exact h1.trans_le (hband p).1
  have hC : ∀ n, 0 < cap V z n := fun n => by
    show 0 < cap ((onTree e x0 f P D u).full cT) z n
    unfold cap
    rcases ((onTree e x0 f P D u).full cT).tr.par n with _ | p
    · exact CompleteLoopRationed.capTot_pos b.reg
    · exact h2.trans_le (hcap p).1
  have hf : ∀ n, Inner V n → baseN V z n ≤ topN V plain z n := fun n hi => by
    have := base_le_top hfull hzB n
    have e := topN_plain (V := (onTree e x0 f P D u).full cT) (ψ := fun _ => m0) (M := M)
      (fun n _ => hband n) hi
    rw [e] at this
    exact this
  have hkept : Kept V z a := ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem, hv.share_mem⟩
  obtain ⟨hch, hsp⟩ := node_chain (infinite_follows hP) hx0 hkept
    (node_links b (fun n => mul_nonneg (Nat.cast_nonneg _) hu) hlev hkept hK hC hf)
  exact ⟨m0, M, cT, ch, z, a, h1, h2, ⟨hv, hch, hsp⟩, hband, hcap⟩

/-! ## Chosen hours -/

/-- **With chosen hours, the labour market clears at every node (PROVED).** -/
theorem complete_hours [Fintype St] [Nonempty I] [DecidableEq J] {G : CompleteLoopHours.HEcon I κ J}
    {x : I → ℝ} {dc bc tlo thi : ℝ} {r : VotingRulesOnMenu.VotingRule I}
    (h : CompleteLoopVoteTreeHours.HoursBase G x dc bc tlo thi r lbar) {c : ℝ}
    {z : Plan (IHist St)} {a : I → IHist St → ℝ}
    (hc : Complete e x0 f P (CompleteLoopVoteTreeHours.hoursD G x dc bc tlo thi r) u c z a)
    (n : IHist St) :
    CompleteLoopVoteTreeHours.HoursAt G
      (voteOn (itree St) ihl e x0 f P (CompleteLoopVoteTreeHours.hoursD G x dc bc tlo thi r) u
        fun _ => c) z a n :=
  CompleteLoopVoteTreeHours.hours_node h.hreg rfl (hc.chain n).1.owned.1 (hc.chain n).1.room

/-! ## Rules with closures that do not come in a row -/

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- A raise rule closes at most once in a row on the tree with no last date. -/
theorem raise_row_inf (hP : ∀ h s, 0 < P h s) (hx0 : InstitutionalViability x0) {lo hi : ℕ}
    (hcost : ∀ h s, Reach P (s :: h) → ¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) h) →
      repairCost (stateAt e x0 (raiseRule lo hi) h) (e s) ≤ hi) (n : IHist St) :
    row (itree St) (fun n => switchAt e x0 (raiseRule lo hi) (ihl n)) n ≤ 1 := by
  classical
  rw [row_eq]
  split_ifs with hn
  · exact Nat.zero_le _
  · unfold rowBefore
    rcases hp : (itree St).par n with _ | i
    · exact le_rfl
    · have hi1 : switchAt e x0 (raiseRule lo hi) (ihl i) = 1 := by
        by_contra hi0
        refine hn ?_
        have ho : ¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) (ihl i)) := fun h =>
          hi0 (ite_eq_left h)
        exact ite_eq_left (raise_reopens_on (infinite_follows hP) hx0 hcost hp ho)
      show row _ _ i + 1 ≤ 1
      rw [row_eq, ite_eq_left hi1]

/-- **The tight rule (PROVED)**: one administration while financing is open and
two after a failure. The complete loop holds with no last date, and the
institution's stock is one administration while open and zero after a failure. -/
theorem tight_no_last_date [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hℓ : ∀ j, 0 < D.ℓ j) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hb : x0.budget ≤ adminCost x0) (hs : ∀ s, e s ≠ Disturbance.costSurge)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) (hlev : 2 * adminCost x0 * u ≤ lbar) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      Complete e x0 (tightRule x0) P D u cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ∀ h, (FinancingOpen (stateAt e x0 (tightRule x0) h) →
          (stateAt e x0 (tightRule x0) h).budget = adminCost x0) ∧
        (¬ FinancingOpen (stateAt e x0 (tightRule x0) h) →
          (stateAt e x0 (tightRule x0) h).budget = 0) := by
  have hl : ∀ n : IHist St, (levyAt e x0 (tightRule x0) (ihl n) : ℝ) * u ≤ lbar := fun n => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hlev
    have : levyAt e x0 (tightRule x0) (ihl n) ≤ 2 * adminCost x0 := by
      unfold levyAt tightRule raiseRule
      split_ifs <;> omega
    exact_mod_cast this
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hc, h3, h4⟩ := complete_no_last_date (k := 1) b hℓ hu hx0 hP
    hP1 hl (raise_row_inf hP hx0 fun h s _ hc => ((tight_stock hx0 hb hs h).2.2.2 s).2 hc)
  exact ⟨m0, M, cT, ch, z, a, h1, h2, hc, h3, h4, fun h =>
    ⟨(tight_stock hx0 hb hs h).2.1, (tight_stock hx0 hb hs h).2.2.1⟩⟩

/-- **The rule that refills to a ceiling, with surges that pass (PROVED).** When
at most `N` surges in costs come along any history, the complete loop holds with
no last date. -/
theorem refill_no_last_date [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hℓ : ∀ j, 0 < D.ℓ j) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    {R N : ℕ} (hb : x0.budget ≤ adminCost x0 + R) (hN : ∀ n : IHist St, CompleteLoopRepairSurge.surgesIn e (ihl n) ≤ N)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ((2 ^ (N + 1) * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      Complete e x0 (CompleteLoopRepairSurge.refill R) P D u cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) := by
  refine complete_no_last_date (k := N + 1) b hℓ hu hx0 hP hP1 (fun n => ?_) fun n =>
    (CompleteLoopRepairSurge.refill_row (infinite_follows hP) hx0 hb n).trans (by
      have := hN n; omega)
  have h1 := CompleteLoopRepairSurge.refill_le (e := e) (x0 := x0) (R := R) (hN n)
  have h2 : (levyAt e x0 (CompleteLoopRepairSurge.refill R) (ihl n) : ℝ)
      ≤ ((2 ^ (N + 1) * adminCost x0 + R : ℕ) : ℝ) := by exact_mod_cast h1
  exact le_trans (mul_le_mul_of_nonneg_right h2 hu) hlev

/-! ## Rules people amend -/

section Amend

open CompleteLoopAmend

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- **An amended rule that keeps the two limits closes at most once in a row,
with no last date (PROVED).** The argument of `CompleteLoopAmend.amended_row`
on the tree of all histories. -/
theorem amended_row_inf (hP : ∀ h s, 0 < P h s) (hx0 : InstitutionalViability x0)
    {A : Procedure St} {f0 : LevyRule St} {hi : ℕ}
    (hs : ∀ h s, Reach P (s :: h) → e s ≠ Disturbance.costSurge)
    (h0 : f0 ∈ Keeps (adminCost x0) hi)
    (hA : ∀ h x, ∀ g ∈ Keeps (adminCost x0) hi, A h x g ∈ Keeps (adminCost x0) hi) (n : IHist St) :
    row (itree St) (fun n => switchAt e x0 (amended e x0 A f0) (ihl n)) n ≤ 1 := by
  classical
  set f := amended e x0 A f0 with hf
  have hfo := infinite_follows hP
  have key : ∀ i n : IHist St, (itree St).par n = some i →
      ¬ FinancingOpen (stateAt e x0 f (ihl i)) → FinancingOpen (stateAt e x0 f (ihl n)) :=
    fun i n hp hc => by
      obtain ⟨s, hs'⟩ := hfo.step n i hp
      have hr := hfo.reach n
      rw [hs'] at hr ⊢
      refine (viable_cons_iff hx0 _ s).2.2 ((repair_le hs f hr).trans ?_)
      have h1 := (law_mem (e := e) (x0 := x0) h0 hA (ihl i) (ihl i) (stateAt e x0 f (ihl i))).2
        ((short_iff hx0 _).2 hc)
      exact h1.trans (amended_levy e x0 A f0 _).ge
  rw [row_eq]
  split_ifs with hn
  · exact Nat.zero_le _
  · have hn' : ¬ FinancingOpen (stateAt e x0 f (ihl n)) := fun ho => hn (ite_eq_left ho)
    unfold rowBefore
    rcases hp : (itree St).par n with _ | i
    · exact le_rfl
    · have hi1 : FinancingOpen (stateAt e x0 f (ihl i)) := by
        by_contra hc; exact hn' (key i n hp hc)
      show row _ _ i + 1 ≤ 1
      rw [row_eq, ite_eq_left (show switchAt e x0 f (ihl i) = 1 from ite_eq_left hi1)]

/-- **Any procedure of amendment that keeps the two limits (PROVED).** When every
rule the procedure can produce levies at most `hi` and raises at least two
administrations when the stock runs short, and no surge in costs comes, the
complete loop holds with no last date under the amended rule. -/
theorem amended_no_last_date [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hℓ : ∀ j, 0 < D.ℓ j) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    {A : Procedure St} {f0 : LevyRule St} {hi : ℕ}
    (hs : ∀ s, e s ≠ Disturbance.costSurge) (h0 : f0 ∈ Keeps (adminCost x0) hi)
    (hA : ∀ h x, ∀ g ∈ Keeps (adminCost x0) hi, A h x g ∈ Keeps (adminCost x0) hi)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) (hlev : (hi : ℝ) * u ≤ lbar) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      Complete e x0 (amended e x0 A f0) P D u cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) := by
  refine complete_no_last_date (k := 1) b hℓ hu hx0 hP hP1 (fun n => ?_)
    (amended_row_inf hP hx0 (fun h s _ => hs s) h0 hA)
  have h1 : levyAt e x0 (amended e x0 A f0) (ihl n) ≤ hi := by
    rw [amended_levy]
    exact (law_mem h0 hA (ihl n) (ihl n) _).1
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hu) hlev

end Amend

end CompleteLoopVoteTreeJoin
