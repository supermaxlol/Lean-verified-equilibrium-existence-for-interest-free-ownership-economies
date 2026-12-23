/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeCut
import CompleteLoopVoteNode
import CompleteLoopRepairSurge
import CompleteLoopAmend
import CompleteLoopRepairReserve
import CompleteLoopTreeRangeWitness

/-!
# The complete loop with no last date, for any levy rule

The vote equilibrium with no last date of `CompleteLoopVoteTreeCut`, joined to
the institution and the accounts of `CompleteLoopVoteNode`. No new economics:
the voting economy under a levy rule `f` on the tree of all shock histories is
`onTree`, and its whole tree is `voteOn (itree St) ihl` (`onTree_full`, by
`rfl`).

## Results

- PROVED `complete_no_last_date`: for **any** levy rule whose levies cost at
  most `lbar` of output and whose closures come at most `k` in a row, with
  chances positive at every history that add up, there is a vote equilibrium
  with no last date (`VInf.VoteEq`) in which the chain holds at every node
  (with the goods balance and every use of output named, `NodeChain`) and the
  settlement holds between each node and the next (`VoteSplit`). Capital stays
  in `[m0, M]` and capacity carried out in `[cT, ch]`.
- PROVED `complete_hours`: with chosen hours the labour market clears at every
  node and each household's hours are its best choice.
- Instances, each a few lines:
  - `tight_no_last_date`: the tight rule (closures at most once in a row,
    `raise_row_inf`), with the institution's stock one administration while
    open and zero after a failure;
  - `refill_no_last_date`: the rule that refills to a ceiling, with surges
    in costs that last, at most `N` along any history;
  - `reserve_no_last_date`: surges that pass, as extra bills of up to `R`
    with no bound on their number, paid from a reserve of `R`; at most one
    closure in a row, and the bill is a use of output of its own. Witness
    `reserve_no_last_date_witness` at yearly numbers;
  - `amended_no_last_date`: any procedure of amendment whose rules keep the
    two limits (`Keeps`), closures at most once in a row (`amended_row_inf`).
- PROVED `risk_witness`: the yearly economy with chosen hours, votes by
  claims, the tight rule and a cut with chance `1/4` after every history; the
  history that starts with a cut is a closed node.
- NEGATIVE `no_means_inf_NEGATIVE`: a household with neither labour nor claims
  leaves no vote equilibrium with no last date.

## Limits

- Every household has some labour (`hℓ`). Owners who never work are covered
  for finite lengths only; `no_means_inf_NEGATIVE` refutes only the case with
  no means at all.
- Surges that last need a bound on their number along every history. Surges
  that pass need none.
- A shock nobody forecast and plans made anew are not joined here.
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

/-- **The rule that refills to a ceiling, with surges that last (PROVED).** Each
lasting surge doubles administration. When at most `N` such surges come along any
history, the complete loop holds with no last date; the levy bound carries
`2^(N+1)` administrations. -/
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

/-! ## Surges that pass: a reserve, with no last date -/

section Reserve

open CompleteLoopRepairReserve CompleteLoopVoteTreeWitness CompleteLoopRepairSurge

variable {g : St → ℕ} {R : ℕ}

open Classical in
/-- **The voting economy with extra bills and a reserve, on the infinite tree.**
The levy refills the stock to one administration and `R`, and a failed repair
closes financing. -/
noncomputable def onBill (e : St → Disturbance) (g : St → ℕ) (x0 : InstitutionalState) (R : ℕ)
    (P : List St → St → ℝ) (D : VData I κ J) (u : ℝ) : VInf St I κ J :=
  { D with
    lam := fun n => billLevy e g x0 (refill R) (ihl n) * u
    kap := fun n => if FinancingOpen (billAt e g x0 (refill R) (ihl n)) then 1 else 0
    pr := fun n => histProb P (ihl n) }

theorem onBill_full (c : ℝ) : (onBill e g x0 R P D u).full c
    = billOn (itree St) ihl e g x0 (refill R) P D u (fun _ => c) := rfl

/-- With a reserve, financing closes at most once in a row on the tree with no
last date. -/
theorem reserve_row_inf (hP : ∀ h s, 0 < P h s) (hx0 : InstitutionalViability x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hS : Passing e g R) (n : IHist St) :
    row (itree St) (onBill e g x0 R P D u).kap n ≤ 1 := by
  classical
  rw [row_eq]
  split_ifs with hn
  · exact Nat.zero_le _
  · unfold rowBefore
    rcases hp : (itree St).par n with _ | i
    · exact le_rfl
    · have hi1 : (onBill e g x0 R P D u).kap i = 1 := by
        by_contra hi0
        refine hn ?_
        have ho : ¬ FinancingOpen (billAt e g x0 (refill R) (ihl i)) := fun h =>
          hi0 (ite_eq_left h)
        obtain ⟨s, hs⟩ := (infinite_follows hP).step n i hp
        obtain ⟨-, g2, -, -⟩ := reserve_covers (g := g) hx0 hb hS.no_lasting hS.small hS.cut
          (ihl i) s
        exact ite_eq_left (by rw [hs]; exact g2 ho)
      show row _ _ i + 1 ≤ 1
      rw [row_eq, ite_eq_left hi1]

/-- **Surges that pass, with no last date (PROVED).** Shocks may cut the budget
and may bring extra bills of up to `R` units, with no bound on how many come
along a history; none comes on the date of a cut. The levy refills the stock to
one administration and `R`, and two administrations and `R` cost at most `lbar`
of output. Then there is a vote equilibrium with no last date in which, at every
node, the economy's links, the event and the institution's links hold, the stock
has its ceiling, only a cut closes financing and never twice in a row, and output
is used up by named uses whichever shock comes next, the extra bill as a use of
its own. -/
theorem reserve_no_last_date [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hℓ : ∀ j, 0 < D.ℓ j) (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hS : Passing e g R) (hP : ∀ h s, 0 < P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) (hl : ((2 * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      (onBill e g x0 R P D u).VoteEq cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (∀ n, NodeLinks (billOn (itree St) ihl e g x0 (refill R) P D u fun _ => cT) z a n ∧
        BillEvent (itree St) ihl e g x0 (refill R) P n ∧
        BillInst ihl e g x0 (refill R) (billOn (itree St) ihl e g x0 (refill R) P D u fun _ => cT)
          z a n) ∧
      (∀ h, (billAt e g x0 (refill R) h).budget ≤ adminCost x0 + R) ∧
      (∀ h s, ¬ FinancingOpen (billAt e g x0 (refill R) (s :: h)) →
        e s = Disturbance.budgetCut ∧ FinancingOpen (billAt e g x0 (refill R) h)) ∧
      ∀ n s, BillSplit ihl e g x0 (refill R) u
        (billOn (itree St) ihl e g x0 (refill R) P D u fun _ => cT) z a n (ich n s) := by
  have hlev : ∀ n : IHist St, (billLevy e g x0 (refill R) (ihl n) : ℝ) * u ≤ lbar := fun n => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hl
    exact_mod_cast (reserve_ceiling hx0 hb hS.no_lasting (ihl n)).2.1
  have hok : InfOK (onBill e g x0 R P D u) lbar 1 :=
    { lam_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) hu
      lam_le := hlev
      open_or := fun n => by
        classical
        show (if FinancingOpen (billAt e g x0 (refill R) (ihl n)) then (1 : ℝ) else 0) = 0 ∨
          (if FinancingOpen (billAt e g x0 (refill R) (ihl n)) then (1 : ℝ) else 0) = 1
        split_ifs <;> simp
      rows := reserve_row_inf hP hx0 hb hS
      pr_pos := fun n => (histProb_pos_iff (fun h s => (hP h s).le) _).2 (reach_all hP _)
      pr_root := fun h => by simp [onBill, ihl, histProb]
      pr_sum := fun n => by
        show ∑ s, histProb P (ihl (ich n s)) = histProb P (ihl n)
        simp only [ihl_ich]; exact histProb_sum hP1 _ }
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hv, hband, hcap, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := onBill e g x0 R P D u) b hok hℓ
  set V := billOn (itree St) ihl e g x0 (refill R) P D u fun _ => cT
  have hK : ∀ n, 0 < kN V plain z n := fun n => by
    show 0 < kN ((onBill e g x0 R P D u).full cT) plain z n
    unfold kN
    rcases ((onBill e g x0 R P D u).full cT).tr.par n with _ | p
    · exact b.reg.K0_pos
    · exact h1.trans_le (hband p).1
  have hC : ∀ n, 0 < cap V z n := fun n => by
    show 0 < cap ((onBill e g x0 R P D u).full cT) z n
    unfold cap
    rcases ((onBill e g x0 R P D u).full cT).tr.par n with _ | p
    · exact CompleteLoopRationed.capTot_pos b.reg
    · exact h2.trans_le (hcap p).1
  have hf : ∀ n, baseN V z n ≤ topN V plain z n := fun n => by
    have := base_le_top hfull hzB n
    have e := topN_plain (V := (onBill e g x0 R P D u).full cT) (ψ := fun _ => m0) (M := M)
      (fun n _ => hband n) (inner_full n)
    rw [e] at this
    exact this
  have hkept : Kept V z a := ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem, hv.share_mem⟩
  exact ⟨m0, M, cT, ch, z, a, h1, h2, hv, hband, hcap,
    infinite_reserve b hu hx0 hb hS hP hl hkept hK hC hf⟩

/-- **Witness (PROVED).** Yearly numbers, votes by claims, a cut with chance
`1/8` and a surge that passes with chance `1/8` after every history, and a
reserve of one administration. The surge leaves financing open; a cut after a
quiet date closes it. -/
theorem reserve_no_last_date_witness :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist (Fin 3))) (a : Fin 2 → IHist (Fin 3) → ℝ),
      0 < m0 ∧ 0 < cT ∧
      (onBill eP gP canonicalInstitutionalState 100 pP yearD (1 / 15000)).VoteEq cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      FinancingOpen (billAt eP gP canonicalInstitutionalState (refill 100) [2, 0]) ∧
      ¬ FinancingOpen (billAt eP gP canonicalInstitutionalState (refill 100) [1, 0]) := by
  have hv := canonical_institutional_viability
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, -⟩ := reserve_no_last_date (St := Fin 3)
    (e := eP) (g := gP) (x0 := canonicalInstitutionalState) (R := 100) (P := pP)
    (u := 1 / 15000) yearD_base (fun j => by fin_cases j <;> norm_num [yearD]) (by norm_num) hv
    (canonical_tight.1.trans (Nat.le_add_right _ _)) eP_passing pP_law.1 pP_law.2
    (by rw [canonical_tight.2]; norm_num)
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, reserve_choice.1, ?_⟩
  rw [(bill_open_iff hv _).2]
  decide

end Reserve

/-! ## Witness with real risk -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopRepairInfinite CompleteLoopVoteTreeHours

/-- With the tight rule on the tree of all histories, the first cut closes
financing. -/
theorem first_cut_inf : ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
    (tightRule canonicalInstitutionalState) [true]) := by
  have hv := canonical_institutional_viability
  intro ho
  have h1 : repairCost (stateAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) []) (shock true)
        ≤ tightRule canonicalInstitutionalState [] _ := (viable_cons_iff hv [] true).2.1 ho
  have h2 : tightRule canonicalInstitutionalState []
      (stateAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) [])
        = 100 := (raise_levy (e := shock) hv _ _ []).1 (viable_open hv)
  rw [bool_cut, h2] at h1
  omega

/-- **The complete loop with no last date, with real risk (PROVED).** The yearly
economy with chosen hours (`yearG`), votes by claims, the tight rule, and a cut
with chance `1/4` after every history. There is a vote equilibrium with no last
date in which the chain and the settlement hold at every node and the labour
market clears at every node, and the history that starts with a cut is a
closed node. -/
theorem risk_witness : ∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    0 < m0 ∧ 0 < cT ∧
    Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000) cT z a ∧
    (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
    (∀ n, HoursAt yearG (voteOn (itree Bool) ihl shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000)
      fun _ => cT) z a n) ∧
    ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) [true]) := by
  have hb := hours_base yearG_base
  have hℓ : ∀ j, 0 < (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule).ℓ j :=
    fun j => div_pos (CompleteLoopHours.eff_pos yearG_base.hreg (by fin_cases j <;> norm_num [yearG]))
      (CompleteLoopHours.Th_pos yearG_base.hreg)
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hc, h3, h4, -⟩ := tight_no_last_date (St := Bool) (e := shock)
    (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000) hb hℓ (by norm_num)
    canonical_institutional_viability canonical_tight.1 (fun s => by cases s <;> decide)
    (fun _ s => by cases s <;> norm_num [cutP]) (fun _ => by norm_num [cutP])
    (by rw [canonical_tight.2]; norm_num)
  exact ⟨m0, M, cT, ch, z, a, h1, h2, hc, h3, h4, complete_hours yearG_base hc, first_cut_inf⟩

end Witness

/-! ## NEGATIVE -/

/-- **NEGATIVE: a household with neither labour nor claims (PROVED).** If some
household has no labour and starts with no claims, the voting economy with no
last date has no vote equilibrium, under any levies, closures, chances and
least capacity: at the first node it has nothing to consume. This refutes the
headline with the condition on means dropped altogether. It does not refute it
for owners who never work but hold claims; that case is open with no last date
and proved for finite lengths in `CompleteLoopVoteTreeOwners`. -/
theorem no_means_inf_NEGATIVE [Fintype St] {W : VInf St I κ J} {j : I} (hℓ : W.ℓ j = 0)
    (hx : W.x0 j = 0) : ¬ ∃ c z a, W.VoteEq c z a := by
  rintro ⟨c, z, a, hv⟩
  set r0 : IHist St := ⟨0, Fin.elim0⟩
  have h1 := hv.pos j r0
  have h2 := (hv.limits j r0).1
  have h3 : ain (W.house c) j (a j) r0 = 0 := by
    show W.x0 j * W.P.K0 = 0
    rw [hx, zero_mul]
  have h4 : W.y c z j r0 = 0 := by
    show W.ℓ j * wgN (W.full c) plain z r0 = 0
    rw [hℓ, zero_mul]
  unfold cN at h1
  rw [show ain (W.house c) j (a j) r0 = 0 from h3, h4] at h1
  linarith

end CompleteLoopVoteTreeJoin

#print axioms CompleteLoopVoteTreeJoin.onTree_full
#print axioms CompleteLoopVoteTreeJoin.onTree_ok
#print axioms CompleteLoopVoteTreeJoin.complete_no_last_date
#print axioms CompleteLoopVoteTreeJoin.complete_hours
#print axioms CompleteLoopVoteTreeJoin.raise_row_inf
#print axioms CompleteLoopVoteTreeJoin.tight_no_last_date
#print axioms CompleteLoopVoteTreeJoin.refill_no_last_date
#print axioms CompleteLoopVoteTreeJoin.amended_row_inf
#print axioms CompleteLoopVoteTreeJoin.amended_no_last_date
#print axioms CompleteLoopVoteTreeJoin.onBill_full
#print axioms CompleteLoopVoteTreeJoin.reserve_row_inf
#print axioms CompleteLoopVoteTreeJoin.reserve_no_last_date
#print axioms CompleteLoopVoteTreeJoin.reserve_no_last_date_witness
#print axioms CompleteLoopVoteTreeJoin.first_cut_inf
#print axioms CompleteLoopVoteTreeJoin.risk_witness
#print axioms CompleteLoopVoteTreeJoin.no_means_inf_NEGATIVE
