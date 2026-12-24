/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRepairReserveInfinite

/-!
# Cost jumps that last, with a reserve, and no last date

`CompleteLoopRepairReserve` has both kinds of jump on every finite tree.
`CompleteLoopRepairReserveInfinite` has no last date, but only jumps that pass.
Here both kinds come, and there is no last date.

## PROVED

- `lasting_no_last_date`: along every history costs jump for good at most `N` times,
  and each such jump doubles the cost of administration. Jumps that pass may come
  at every date, each at most the reserve `R`. The levy refills the stock to one
  administration at the cost in force and `R`. Then there is a vote equilibrium with
  no last date in which events, evidence, recognition, financing, governance and
  settlement hold at every node, and every use of output is named. Extra bills and
  administration are paid in full.
- `lasting_open_iff`: what the reserve buys against a jump that lasts. Financing
  stays open on that date exactly when `R` covers the extra bill and two
  administrations at the old cost.
- `both_row`: failures in a row are at most the lasting jumps so far and one more,
  however many jumps pass.
- `vote_links`: the vote equilibrium with its accounts at every node, for any economy
  on the infinite tree that meets the conditions.
- `lasting_witness`: yearly numbers. After every history a cut, a jump that passes and
  a jump that lasts have chance `1/8` each, and two jumps last. The levy is at most
  0.9% of output. Administration costs 100, then 200, then 400.
- `lasting_owner_witness`: the same with chosen hours and an owner who never works.

## NEGATIVE

- `fixed_jump_NEGATIVE`: on the tree where every state may follow every history, a state
  that always brings a lasting jump brings any number of them. So "at most `N`
  jumps" can hold with real jumps only when what a state brings depends on the
  history. That is why the shocks here are `E : List St → St → Disturbance`.
- `CompleteLoopRepairSurge.endless_surge_NEGATIVE` shows that the bound `N` itself cannot
  be dropped: with no bound the levy passes all of output.

## Limits

- The number of lasting jumps along a history is bounded, and each doubles the cost.
- No extra bill comes on the date of a cut.
- The levy's size is a rule, not a vote. Votes set who pays it and how much new
  compute is built.
- The highest levy, `(2 ^ (N + 1) * administration + R) * u`, has to fit under `lbar`.
- Uniqueness is not claimed.
-/

namespace CompleteLoopRepairLasting

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopRepairSurge
  CompleteLoopRepairReserve CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTreeCut
  CompleteLoopVoteTreeJoin CompleteLoopVoteNode
open CompleteLoopTreeRangeInfinite (ich ipar_ich)

/-! ## The refilling levy when jumps of both kinds come -/

section Rule

variable {St : Type*} {e : St → Disturbance} {g : St → ℕ} {x0 : InstitutionalState} {R : ℕ}

/-- Each lasting jump doubles the cost in force, with extra bills too. -/
theorem bill_surges (f : LevyRule St) (h : List St) :
    adminCost (billAt e g x0 f h) = 2 ^ surgesIn e h * adminCost x0 := by
  induction h with
  | nil => simp [billAt, surgesIn]
  | cons s h ih =>
    show adminCost (billStep _ _ _ _ _) = _
    rw [cost_bill, adminCost_disturbed, ih, surges_cons]
    split_ifs
    · rw [pow_succ]; ring
    · rw [add_zero]

/-- One date under the refilling levy, whatever comes. -/
theorem both_step (h : List St) (s : St) :
    billLevy e g x0 (refill R) h
        = 2 * adminCost (billAt e g x0 (refill R) h) + R - (billAt e g x0 (refill R) h).budget ∧
      adminCost (billAt e g x0 (refill R) (s :: h))
        = (if e s = Disturbance.costSurge then 2 * adminCost (billAt e g x0 (refill R) h)
            else adminCost (billAt e g x0 (refill R) h)) ∧
      (billAt e g x0 (refill R) (s :: h)).budget
        = (if e s = Disturbance.budgetCut then 0 else (billAt e g x0 (refill R) h).budget
            - (g s - billLevy e g x0 (refill R) h))
          + (billLevy e g x0 (refill R) h - g s)
          - adminCost (billAt e g x0 (refill R) (s :: h)) := by
  have h1 : adminCost (billAt e g x0 (refill R) (s :: h))
      = adminCost (disturbedState (billAt e g x0 (refill R) h) (e s)) := cost_bill _ _ _ _ _
  refine ⟨rfl, h1.trans (adminCost_disturbed _ _), ?_⟩
  rw [h1]
  exact budget_bill _ _ _ _ _

/-- **The stock under both kinds of jump (PROVED).** Extra bills are at most
the reserve and none comes on the date of a cut. Then after every history the
stock is at most one administration at the cost in force and the reserve, and
after a failure at most the reserve. Extra bills and administration are paid in
full, and after a failure financing opens at the next date unless costs jump
for good again. -/
theorem both_stock (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0 + R)
    (hg : ∀ s, g s ≤ R) (hc : ∀ s, e s = Disturbance.budgetCut → g s = 0) (h : List St) :
    (billAt e g x0 (refill R) h).budget ≤ adminCost (billAt e g x0 (refill R) h) + R ∧
    (¬ FinancingOpen (billAt e g x0 (refill R) h) → (billAt e g x0 (refill R) h).budget ≤ R) ∧
    ∀ s, paidBill (billAt e g x0 (refill R) h) (billLevy e g x0 (refill R) h) (g s) = g s ∧
      paidAdmin (afterBill (billAt e g x0 (refill R) h) (billLevy e g x0 (refill R) h) (g s))
          (billLevy e g x0 (refill R) h - g s) (e s)
        = adminCost (billAt e g x0 (refill R) (s :: h)) ∧
      (¬ FinancingOpen (billAt e g x0 (refill R) h) → e s ≠ Disturbance.costSurge →
        FinancingOpen (billAt e g x0 (refill R) (s :: h))) ∧
      (FinancingOpen (billAt e g x0 (refill R) h) → e s ≠ Disturbance.costSurge →
        e s ≠ Disturbance.budgetCut → FinancingOpen (billAt e g x0 (refill R) (s :: h))) := by
  have key : (billAt e g x0 (refill R) h).budget ≤ adminCost (billAt e g x0 (refill R) h) + R ∧
      (¬ FinancingOpen (billAt e g x0 (refill R) h) →
        (billAt e g x0 (refill R) h).budget ≤ R) := by
    induction h with
    | nil => exact ⟨hb, fun ho => absurd (viable_open hx0) ho⟩
    | cons s h ih =>
      obtain ⟨i1, i2⟩ := ih
      obtain ⟨h1, h2, h3⟩ := both_step (e := e) (g := g) (x0 := x0) (R := R) h s
      rw [(bill_open_iff hx0 _).2] at i2 ⊢
      have := hg s
      by_cases c1 : e s = Disturbance.costSurge
      · have c2 : e s ≠ Disturbance.budgetCut := by rw [c1]; decide
        rw [ite_eq_left c1] at h2; rw [ite_eq_right c2] at h3; omega
      · rw [ite_eq_right c1] at h2
        by_cases c2 : e s = Disturbance.budgetCut
        · have := hc s c2
          rw [ite_eq_left c2] at h3; omega
        · rw [ite_eq_right c2] at h3; omega
  refine ⟨key.1, key.2, fun s => ?_⟩
  obtain ⟨h1, h2, h3⟩ := both_step (e := e) (g := g) (x0 := x0) (R := R) h s
  have i1 := key.1
  have i2 := key.2
  have := hg s
  refine ⟨by unfold paidBill; omega, ?_, fun ho hs => ?_, fun ho hs hs' => ?_⟩
  · unfold paidAdmin
    rw [adminCost_disturbed, budget_disturbed]
    have e1 : adminCost (afterBill (billAt e g x0 (refill R) h) (billLevy e g x0 (refill R) h) (g s))
      = adminCost (billAt e g x0 (refill R) h) := rfl
    have e2 : (afterBill (billAt e g x0 (refill R) h) (billLevy e g x0 (refill R) h) (g s)).budget
      = (billAt e g x0 (refill R) h).budget - (g s - billLevy e g x0 (refill R) h) := rfl
    rw [e1, e2, ← h2]
    by_cases c1 : e s = Disturbance.costSurge
    · have c2 : e s ≠ Disturbance.budgetCut := by rw [c1]; decide
      rw [ite_eq_left c1] at h2; rw [ite_eq_right c2]; omega
    · rw [ite_eq_right c1] at h2
      by_cases c2 : e s = Disturbance.budgetCut
      · have := hc s c2
        rw [ite_eq_left c2]; omega
      · rw [ite_eq_right c2]; omega
  · have i3 := i2 ho
    rw [(bill_open_iff hx0 _).2]
    rw [ite_eq_right hs] at h2
    by_cases c2 : e s = Disturbance.budgetCut
    · have := hc s c2
      rw [ite_eq_left c2] at h3; omega
    · rw [ite_eq_right c2] at h3; omega
  · rw [(bill_open_iff hx0 _).2]
    rw [ite_eq_right hs] at h2; rw [ite_eq_right hs'] at h3; omega

/-- **What a reserve buys against a jump that lasts (PROVED).** It leaves
financing open exactly when the reserve covers its extra bill and two
administrations at the old cost: the new cost has to be paid at once, and held
once more for the next date. -/
theorem lasting_open_iff (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    (hb : x0.budget ≤ adminCost x0 + R)
    (hg : ∀ s, g s ≤ R) (hc : ∀ s, e s = Disturbance.budgetCut → g s = 0) (h : List St) {s : St}
    (hs : e s = Disturbance.costSurge) :
    FinancingOpen (billAt e g x0 (refill R) (s :: h)) ↔
      2 * adminCost (billAt e g x0 (refill R) h) + g s ≤ R := by
  obtain ⟨i1, -, -⟩ := both_stock (e := e) (g := g) hx0 hb hg hc h
  obtain ⟨h1, h2, h3⟩ := both_step (e := e) (g := g) (x0 := x0) (R := R) h s
  have c2 : e s ≠ Disturbance.budgetCut := by rw [hs]; decide
  have h4 := bill_surges (e := e) (g := g) (x0 := x0) (refill R) h
  have h5 : 0 < 2 ^ surgesIn e h * adminCost x0 := by positivity
  rw [(bill_open_iff hx0 _).2]
  rw [ite_eq_left hs] at h2; rw [ite_eq_right c2] at h3; omega

/-- The levy is at most two administrations at the highest cost and the reserve. -/
theorem both_le {n : ℕ} {h : List St} (hn : surgesIn e h ≤ n) :
    billLevy e g x0 (refill R) h ≤ 2 ^ (n + 1) * adminCost x0 + R := by
  have h1 := bill_surges (e := e) (g := g) (x0 := x0) (refill R) h
  have h2 := Nat.mul_le_mul_right (adminCost x0) (Nat.pow_le_pow_right two_pos hn)
  unfold billLevy
  show 2 * adminCost _ + R - _ ≤ _
  rw [h1, pow_succ, mul_right_comm]
  omega

open Classical in
/-- **Failures in a row are at most the lasting jumps and one more (PROVED)**, on
any tree of histories, however many jumps pass. -/
theorem both_row {Nd : Type*} {tr : CompleteLoopTree.Tree Nd} {hl : Nd → List St}
    {P : List St → St → ℝ} (hf : Follows tr hl P) (hx0 : InstitutionalViability x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hg : ∀ s, g s ≤ R)
    (hc : ∀ s, e s = Disturbance.budgetCut → g s = 0) (n : Nd) :
    row tr (fun n => if FinancingOpen (billAt e g x0 (refill R) (hl n)) then (1 : ℝ) else 0) n
      ≤ surgesIn e (hl n) + 1 := by
  refine Tree.induction tr (fun n => row tr (fun n =>
      if FinancingOpen (billAt e g x0 (refill R) (hl n)) then (1 : ℝ) else 0) n
      ≤ surgesIn e (hl n) + 1)
    (fun n hn => ?_) (fun n i hni ih => ?_) n
  · rw [row_eq]; unfold rowBefore; rw [hn]; simp only; split_ifs <;> omega
  · obtain ⟨s, hs⟩ := hf.step n i hni
    rw [row_eq]
    unfold rowBefore
    rw [hni]
    by_cases ho' : FinancingOpen (billAt e g x0 (refill R) (hl n))
    · rw [ite_eq_left (ite_eq_left ho')]; omega
    rw [ite_eq_right (by rw [ite_eq_right ho']; exact zero_ne_one)]
    by_cases ho : FinancingOpen (billAt e g x0 (refill R) (hl i))
    · have h2 : row tr (fun n =>
          if FinancingOpen (billAt e g x0 (refill R) (hl n)) then (1 : ℝ) else 0) i = 0 := by
        rw [row_eq]; exact ite_eq_left (ite_eq_left ho)
      simp only [h2]; omega
    · have h3 : e s = Disturbance.costSurge := by
        by_contra h3
        exact ho' (by rw [hs]; exact ((both_stock hx0 hb hg hc (hl i)).2.2 s).2.2.1 ho h3)
      rw [hs, surges_cons, ite_eq_left h3]
      simp only at ih ⊢
      omega

end Rule

/-! ## Shocks that depend on the history

On the tree with no last date every state may follow every history. A state
that always brings a lasting jump then brings any number of them
(`fixed_jump_NEGATIVE`). So the shock has to read the history. A node is
labelled with the states and with what each of them brought. -/

section Label

variable {St : Type*}

/-- The labels of a history: each state with the shock it brought there. -/
def lab (E : List St → St → Disturbance) : List St → List (St × Disturbance)
  | [] => []
  | s :: h => (s, E h s) :: lab E h

open Classical in
/-- The chances on labels. The state keeps its chance, and the shock it brings
is the one the history gives. -/
noncomputable def labP (E : List St → St → Disturbance) (P : List St → St → ℝ)
    (k : List (St × Disturbance)) (p : St × Disturbance) : ℝ :=
  if E (k.map Prod.fst) p.1 = p.2 then P (k.map Prod.fst) p.1 else 0

variable {E : List St → St → Disturbance} {P : List St → St → ℝ}

theorem lab_fst (h : List St) : (lab E h).map Prod.fst = h := by
  induction h with
  | nil => rfl
  | cons s h ih => simp [lab, ih]

theorem labP_eq (h : List St) (s : St) : labP E P (lab E h) (s, E h s) = P h s := by
  unfold labP; rw [lab_fst]; exact ite_eq_left rfl

theorem histProb_lab (h : List St) : histProb (labP E P) (lab E h) = histProb P h := by
  induction h with
  | nil => rfl
  | cons s h ih =>
    show labP E P (lab E h) (s, E h s) * histProb _ (lab E h) = _
    rw [labP_eq, ih]; rfl

theorem lab_reach (hP : ∀ h s, 0 < P h s) : ∀ h, Reach (labP E P) (lab E h)
  | [] => trivial
  | s :: h => ⟨by rw [labP_eq]; exact hP h s, lab_reach hP h⟩

/-- The infinite tree, labelled with the shocks, is a tree of histories. -/
theorem lab_follows (hP : ∀ h s, 0 < P h s) :
    Follows (itree St) (fun n => lab E (ihl n)) (labP E P) where
  root := fun n hn => by rw [(infinite_follows hP).root n hn]; rfl
  step := fun n m hm => by
    obtain ⟨s, hs⟩ := (infinite_follows hP).step n m hm
    exact ⟨(s, E (ihl m) s), by rw [hs]; rfl⟩
  reach := fun n => lab_reach hP _

/-- **NEGATIVE: a state that always brings a lasting jump has no bound on their
number.** When every state may follow every history, `N + 1` copies of it are a
history with `N + 1` jumps. So a bound over all nodes of the infinite tree can
hold only when no state brings such a jump. -/
theorem fixed_jump_NEGATIVE {e : St → Disturbance} {s : St} (hs : e s = Disturbance.costSurge)
    (N : ℕ) : ∃ n : IHist St, N < surgesIn e (ihl n) := by
  have h1 : ∀ k, ∃ n : IHist St, surgesIn e (ihl n) = k := fun k => by
    induction k with
    | zero => exact ⟨⟨0, Fin.elim0⟩, by simp [ihl, surgesIn]⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨ich n s, by rw [ihl_ich, surges_cons, hn, ite_eq_left hs]⟩
  obtain ⟨n, hn⟩ := h1 (N + 1)
  exact ⟨n, by omega⟩

/-- **At most `N` lasting jumps.** The first `N` states that bring one do so, and
later such states pass quietly. -/
def upTo (N : ℕ) (e : St → Disturbance) (h : List St) (s : St) : Disturbance :=
  if e s = Disturbance.costSurge ∧ N ≤ surgesIn e h then Disturbance.none else e s

theorem upTo_surges (N : ℕ) (e : St → Disturbance) (h : List St) :
    surgesIn Prod.snd (lab (upTo N e) h) = min N (surgesIn e h) := by
  induction h with
  | nil => simp [lab, surgesIn]
  | cons s h ih =>
    show surgesIn Prod.snd (lab (upTo N e) h) + _ = _
    rw [ih, surges_cons]
    show _ + (if upTo N e h s = _ then 1 else 0) = _
    unfold upTo
    by_cases h1 : e s = Disturbance.costSurge
    · by_cases h2 : N ≤ surgesIn e h
      · rw [ite_eq_left (show _ ∧ _ from ⟨h1, h2⟩), ite_eq_left h1,
          ite_eq_right (by decide)]
        omega
      · rw [ite_eq_right (show ¬ (_ ∧ _) from fun h => h2 h.2), ite_eq_left h1]; omega
    · rw [ite_eq_right (show ¬ (_ ∧ _) from fun h => h1 h.1), ite_eq_right h1]; omega

end Label

/-! ## The economy -/

section Main

universe w

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **A vote equilibrium with its accounts, from any economy on the infinite
tree that meets the conditions (PROVED).** This is
`vote_equilibrium_no_last_date` with the links that follow from it at every
node, in the form each institution uses. -/
theorem vote_links {St : Type w} [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    {W : VInf St I κ J} {lbar : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      W.VoteEq cT z a ∧ Kept (W.full cT) z a ∧ (∀ n, NodeLinks (W.full cT) z a n) ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hv, hband, hcap, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date b h hj
  have hK : ∀ n, 0 < kN (W.full cT) plain z n := fun n => by
    unfold kN
    rcases (W.full cT).tr.par n with _ | p
    · exact b.reg.K0_pos
    · exact h1.trans_le (hband p).1
  have hC : ∀ n, 0 < cap (W.full cT) z n := fun n => by
    unfold cap
    rcases (W.full cT).tr.par n with _ | p
    · exact CompleteLoopRationed.capTot_pos b.reg
    · exact h2.trans_le (hcap p).1
  have hf : ∀ n, CompleteLoopVoteTree.Inner (W.full cT) n →
      baseN (W.full cT) z n ≤ topN (W.full cT) plain z n := fun n hi => by
    have h3 := base_le_top hfull hzB n
    have h4 := topN_plain (V := W.full cT) (ψ := fun _ => m0) (M := M) (fun n _ => hband n) hi
    rw [h4] at h3
    exact h3
  have hkept : Kept (W.full cT) z a :=
    ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem, hv.share_mem⟩
  exact ⟨m0, M, cT, ch, z, a, h1, h2, hv, hkept,
    node_links (V := W.full cT) b h.lam_nonneg h.lam_le hkept hK hC hf, hband, hcap⟩

variable {St : Type w} {E : List St → St → Disturbance} {g : St × Disturbance → ℕ}
  {x0 : InstitutionalState} {P : List St → St → ℝ} {R N : ℕ} {D : VData I κ J} {u lbar : ℝ}

/-- What a node stands for: the states so far and what each brought. -/
abbrev lhl (E : List St → St → Disturbance) (n : IHist St) : List (St × Disturbance) :=
  lab E (ihl n)

/-- The institution's state at a node. -/
abbrev instL (E : List St → St → Disturbance) (g : St × Disturbance → ℕ) (x0 : InstitutionalState)
    (R : ℕ) (h : List St) : InstitutionalState :=
  billAt Prod.snd g x0 (refill R) (lab E h)

open Classical in
/-- **The voting economy with both kinds of jump and no last date.** -/
noncomputable def bothInf (E : List St → St → Disturbance) (g : St × Disturbance → ℕ)
    (x0 : InstitutionalState) (P : List St → St → ℝ) (R : ℕ) (D : VData I κ J) (u : ℝ) :
    VInf St I κ J :=
  { D with
    lam := fun n => billLevy Prod.snd g x0 (refill R) (lhl E n) * u
    kap := fun n => if FinancingOpen (instL E g x0 R (ihl n)) then 1 else 0
    pr := fun n => histProb (labP E P) (lhl E n) }

/-- The economy with bills on the labelled tree. -/
noncomputable abbrev bothOn (E : List St → St → Disturbance) (g : St × Disturbance → ℕ)
    (x0 : InstitutionalState) (P : List St → St → ℝ) (R : ℕ) (D : VData I κ J) (u c : ℝ) :
    VTree (IHist St) I κ J :=
  billOn (itree St) (lhl E) Prod.snd g x0 (refill R) (labP E P) D u fun _ => c

theorem bothInf_full [Fintype St] (c : ℝ) :
    (bothInf E g x0 P R D u).full c = bothOn E g x0 P R D u c := rfl

/-- **What is asked of the shocks**: extra bills of at most the reserve, none on
the date of a cut, and at most `N` lasting jumps along any history. What a state
brings may depend on the history, and so may its chance. -/
structure Lasting (E : List St → St → Disturbance) (g : St × Disturbance → ℕ) (R N : ℕ) :
    Prop where
  small : ∀ p, g p ≤ R
  cut : ∀ p : St × Disturbance, p.2 = Disturbance.budgetCut → g p = 0
  few : ∀ h, surgesIn Prod.snd (lab E h) ≤ N

/-- **The economy with both kinds of jump meets the conditions on the infinite
tree (PROVED)**, with at most `N + 1` closures in a row. -/
theorem bothInf_ok [Fintype St] (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hS : Lasting E g R N)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hl : ((2 ^ (N + 1) * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar) :
    InfOK (bothInf E g x0 P R D u) lbar (N + 1) where
  lam_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) hu
  lam_le := fun n => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hl
    exact_mod_cast both_le (hS.few (ihl n))
  open_or := fun n => by
    by_cases h5 : FinancingOpen (instL E g x0 R (ihl n))
    · exact .inr (ite_eq_left h5)
    · exact .inl (ite_eq_right h5)
  rows := fun n =>
    (both_row (lab_follows hP) hx0 hb hS.small hS.cut n).trans
      (Nat.succ_le_succ (hS.few (ihl n)))
  pr_pos := fun n => by
    show 0 < histProb (labP E P) (lab E (ihl n))
    rw [histProb_lab]
    exact (histProb_pos_iff (fun h s => (hP h s).le) _).2 (reach_all hP _)
  pr_root := fun h => by
    show histProb (labP E P) (lab E (ihl _)) = 1
    rw [histProb_lab]; simp [ihl, histProb]
  pr_sum := fun n => by
    show ∑ s, histProb (labP E P) (lab E (ihl (ich n s))) = histProb (labP E P) (lab E (ihl n))
    simp only [histProb_lab, ihl_ich]; exact histProb_sum hP1 _

/-- **Everything the loop says under both kinds of jump, with a reserve and no
last date.** -/
structure LastingComplete [Fintype St] (E : List St → St → Disturbance) (g : St × Disturbance → ℕ)
    (x0 : InstitutionalState) (P : List St → St → ℝ) (R : ℕ) (D : VData I κ J)
    (u c : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) : Prop where
  /-- Best plans against the risk, claims that add up, and no ballot beaten. -/
  votes : (bothInf E g x0 P R D u).VoteEq c z a
  /-- The economy's links, the event and the institution at every node. -/
  chain : ∀ n, NodeLinks (bothOn E g x0 P R D u c) z a n ∧
    BillEvent (itree St) (lhl E) Prod.snd g x0 (refill R) (labP E P) n ∧
    BillInst (lhl E) Prod.snd g x0 (refill R) (bothOn E g x0 P R D u c) z a n
  /-- Each lasting jump so far has doubled the cost in force. -/
  cost : ∀ h, adminCost (instL E g x0 R h)
    = 2 ^ surgesIn Prod.snd (lab E h) * adminCost x0
  /-- The stock is at most one administration at the cost in force and the reserve. -/
  stock : ∀ h, (instL E g x0 R h).budget ≤ adminCost (instL E g x0 R h) + R
  /-- Only a cut or a lasting jump closes financing, and after a failure only a
  lasting jump keeps it closed. -/
  closed : ∀ h s, ¬ FinancingOpen (instL E g x0 R (s :: h)) →
    E h s = Disturbance.costSurge ∨
      E h s = Disturbance.budgetCut ∧ FinancingOpen (instL E g x0 R h)
  /-- Settlement with every use named, whichever shock comes next. The extra bill
  and administration at the cost in force are paid in full. -/
  split : ∀ n s, BillSplit (lhl E) Prod.snd g x0 (refill R) u (bothOn E g x0 P R D u c) z a n
      (ich n s) ∧
    paidBill (instL E g x0 R (ihl n)) (billLevy Prod.snd g x0 (refill R) (lhl E n))
      (g (s, E (ihl n) s)) = g (s, E (ihl n) s) ∧
    paidAdmin (afterBill (instL E g x0 R (ihl n)) (billLevy Prod.snd g x0 (refill R) (lhl E n))
        (g (s, E (ihl n) s)))
      (billLevy Prod.snd g x0 (refill R) (lhl E n) - g (s, E (ihl n) s)) (E (ihl n) s)
      = adminCost (instL E g x0 R (s :: ihl n))

/-- **Cost jumps that last and cost jumps that pass, with a reserve and no last
date (PROVED).** Take the conditions of `VoteBase`, households that each have
some labour or are impatient enough (`hj`), and chances positive at every
history that add up. Along every history costs jump for good at most `N` times,
and each jump doubles them. Jumps that pass may come at every date, each at most
the reserve `R` and none on the date of a cut. The levy refills the stock to one
administration at the cost in force and `R`, and costs at most `lbar` of output
at the highest cost. Then there is a vote equilibrium with no last date in which
the chain holds at every node and output is used up by named uses. -/
theorem lasting_no_last_date [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0 + R)
    (hS : Lasting E g R N) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hl : ((2 ^ (N + 1) * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      LastingComplete E g x0 P R D u cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hv, hk, hn, hband, hcap⟩ :=
    vote_links (W := bothInf E g x0 P R D u) b (bothInf_ok hu hx0 hb hS hP hP1 hl) hj
  obtain ⟨e1, e2⟩ := bill_chain (lab_follows (E := E) hP) hx0 hk hn
  have hst := fun h => both_stock (e := Prod.snd) (g := g) hx0 hb hS.small hS.cut (lab E h)
  refine ⟨m0, M, cT, ch, z, a, h1, h2, ⟨hv, fun n => ⟨hn n, e1 n⟩, fun h => bill_surges _ _,
    fun h => (hst h).1, fun h s hc => ?_, fun n s => ⟨e2 n _ (ipar_ich n s), ?_, ?_⟩⟩, hband, hcap⟩
  · obtain ⟨-, -, g1, g2⟩ := (hst h).2.2 (s, E h s)
    by_contra hne
    push Not at hne
    by_cases ho : FinancingOpen (instL E g x0 R h)
    · exact hc (g2 ho hne.1 fun h5 => hne.2 h5 ho)
    · exact hc (g1 ho hne.1)
  · exact ((hst (ihl n)).2.2 (s, E (ihl n) s)).1
  · exact ((hst (ihl n)).2.2 (s, E (ihl n) s)).2.1

end Main

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopVoteTreeWitness

/-- A quiet date, a cut, a jump that passes, and a jump that lasts. -/
def four : Fin 4 → Disturbance := ![.none, .budgetCut, .none, .costSurge]

/-- The jump that passes doubles a date's first cost, which is 100 units. -/
def fourG (p : Fin 4 × Disturbance) : ℕ := if p = (2, Disturbance.none) then 100 else 0

/-- Chances `5/8`, `1/8`, `1/8` and `1/8` after every history. -/
noncomputable def fourP (_ : List (Fin 4)) : Fin 4 → ℝ := ![5 / 8, 1 / 8, 1 / 8, 1 / 8]

theorem fourP_law : (∀ h s, 0 < fourP h s) ∧ ∀ h, ∑ s, fourP h s = 1 :=
  ⟨fun _ s => by fin_cases s <;> norm_num [fourP], fun _ => by
    rw [Fin.sum_univ_four]; norm_num [fourP]⟩

theorem four_lasting (N : ℕ) : Lasting (upTo N four) fourG 100 N where
  small := fun p => by unfold fourG; split_ifs <;> omega
  cut := fun p hp => ite_eq_right (by rintro rfl; cases hp)
  few := fun h => by rw [upTo_surges]; exact min_le_left _ _

/-- **Witness (PROVED).** Yearly numbers, votes by claims, no last date. After
every history a cut, a jump that passes and a jump that lasts have chance `1/8`
each. The first two jumps that last do last. The levy is at most `9 / 1000` of
output. The lasting jumps do come: the cost of administration is 100 at the
start, 200 after the first and 400 after the second, and a third leaves it
there. A jump that passes leaves financing open, and a jump that lasts closes
it for that date. -/
theorem lasting_witness :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist (Fin 4))) (a : Fin 2 → IHist (Fin 4) → ℝ),
      0 < m0 ∧ 0 < cT ∧
      LastingComplete (upTo 2 four) fourG canonicalInstitutionalState fourP 100 yearD
        (1 / 100000) cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      adminCost (instL (upTo 2 four) fourG canonicalInstitutionalState 100 [3]) = 200 ∧
      adminCost (instL (upTo 2 four) fourG canonicalInstitutionalState 100 [3, 0, 3]) = 400 ∧
      adminCost (instL (upTo 2 four) fourG canonicalInstitutionalState 100 [3, 3, 0, 3]) = 400 ∧
      FinancingOpen (instL (upTo 2 four) fourG canonicalInstitutionalState 100 [2, 0]) ∧
      ¬ FinancingOpen (instL (upTo 2 four) fourG canonicalInstitutionalState 100 [3, 0]) ∧
      FinancingOpen (instL (upTo 2 four) fourG canonicalInstitutionalState 100 [0, 3, 0]) := by
  have hv := canonical_institutional_viability
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5⟩ := lasting_no_last_date (St := Fin 4)
    (E := upTo 2 four) (g := fourG) (x0 := canonicalInstitutionalState) (R := 100) (N := 2)
    (P := fourP) (u := 1 / 100000) yearD_base
    (fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv
    (canonical_tight.1.trans (Nat.le_add_right _ _)) (four_lasting 2) fourP_law.1 fourP_law.2
    (by rw [canonical_tight.2]; norm_num)
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, ?_⟩
  rw [(bill_open_iff hv _).2, (bill_open_iff hv _).2, (bill_open_iff hv _).2]
  decide

open CompleteLoopVoteTreeHours CompleteLoopVoteTreeOwners in
/-- **Witness with an owner who never works (PROVED).** The same shocks, chosen
hours, and a second household that owns all claims at the start and has no
labour. -/
theorem lasting_owner_witness :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist (Fin 4))) (a : Fin 2 → IHist (Fin 4) → ℝ),
      0 < m0 ∧ 0 < cT ∧
      LastingComplete (upTo 2 four) fourG canonicalInstitutionalState fourP 100
        (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 100000) cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule).ℓ 1 = 0 := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5⟩ := lasting_no_last_date (St := Fin 4)
    (E := upTo 2 four) (g := fourG) (x0 := canonicalInstitutionalState) (R := 100) (N := 2)
    (P := fourP) (u := 1 / 100000)
    (hours_base ownG_base) owner_or_worker (by norm_num) canonical_institutional_viability
    (canonical_tight.1.trans (Nat.le_add_right _ _)) (four_lasting 2) fourP_law.1 fourP_law.2
    (by rw [canonical_tight.2]; norm_num)
  exact ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, owner_idle⟩

end Witness

end CompleteLoopRepairLasting

#print axioms CompleteLoopRepairLasting.bill_surges
#print axioms CompleteLoopRepairLasting.both_step
#print axioms CompleteLoopRepairLasting.both_stock
#print axioms CompleteLoopRepairLasting.lasting_open_iff
#print axioms CompleteLoopRepairLasting.both_le
#print axioms CompleteLoopRepairLasting.both_row
#print axioms CompleteLoopRepairLasting.lab_fst
#print axioms CompleteLoopRepairLasting.labP_eq
#print axioms CompleteLoopRepairLasting.histProb_lab
#print axioms CompleteLoopRepairLasting.lab_reach
#print axioms CompleteLoopRepairLasting.lab_follows
#print axioms CompleteLoopRepairLasting.fixed_jump_NEGATIVE
#print axioms CompleteLoopRepairLasting.upTo_surges
#print axioms CompleteLoopRepairLasting.vote_links
#print axioms CompleteLoopRepairLasting.bothInf_full
#print axioms CompleteLoopRepairLasting.bothInf_ok
#print axioms CompleteLoopRepairLasting.lasting_no_last_date
#print axioms CompleteLoopRepairLasting.fourP_law
#print axioms CompleteLoopRepairLasting.four_lasting
#print axioms CompleteLoopRepairLasting.lasting_witness
#print axioms CompleteLoopRepairLasting.lasting_owner_witness
