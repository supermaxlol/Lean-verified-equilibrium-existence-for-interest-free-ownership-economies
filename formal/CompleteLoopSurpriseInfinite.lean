/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopReplan
import CompleteLoopVoteTreeJoin

/-!
# Planning again after a shock nobody forecast, with no last date

`CompleteLoopReplan` leaves people inside one band after any number of
unforecast bills that fit in the reserve, and gives them a vote equilibrium on
every finite tree from there. `CompleteLoopVoteTreeJoin` gives the complete
loop with no last date, but does not join the surprise. This file joins them.

The future economy is the bill economy of `CompleteLoopRepairReserve` on the
tree of all histories: planned extra bills are in `g`, the levy refills the
stock to one administration and the reserve `R`, and financing is open exactly
where the institution after those bills is viable. Under `Passing`, only a cut
closes financing and closures never come twice in a row. The infinite vote
equilibrium is then `CompleteLoopVoteTreeCut.vote_equilibrium_no_last_date`,
and its accounts are `CompleteLoopRepairReserve.infinite_reserve`.

## Results

- `billInf_ok` (**PROVED**): the bill economy meets the infinite-tree
  conditions, with at most one closure in a row.
- `heldInf_of_inBand` (**PROVED**): from a start in the band there is a vote
  equilibrium with no last date, the chain and settlement at every node, and
  capital and capacity in bands with positive floors.
- `replan_no_last_date` (**PARTIAL**): after any number of unforecast bills
  that fit in the reserve, people are in the same finite band as before and
  can plan again with no last date. It is partial for the named limits below.
- `replan_no_last_date_witness` (**PROVED**): yearly numbers, any number of
  surprises of 100 units, then the complete loop with no last date.
- `too_big_no_last_date_NEGATIVE`: dropping the size bound, a surprise of
  `R + 1` units leaves no start in the band.

## Remaining gaps

- Every household has some labour. Owners who never work are not covered with
  no last date here.
- Each unforecast bill, together with that date's planned bill, is at most the
  reserve and does not fall on the date of a cut. A larger bill closes
  financing; nothing here is safe against anything at all.
- Future planned bills satisfy `Passing`: no lasting cost surge, no bill above
  the reserve, and no bill on the date of a cut.
- A surprise is a bill. It does not destroy capital, claims or compute, and it
  does not change technology, patience or the reserve.
- Nobody is said to have done well against the surprise. The plans before it
  were best only for the shocks on the list.
-/

namespace CompleteLoopSurpriseInfinite

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairSurge CompleteLoopRepairReserve
  CompleteLoopRepairInfinite CompleteLoopSurprise CompleteLoopReplan
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteNode CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich)

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

open Classical in
/-- **The bill economy on the tree with no last date.** The levy is the
refilling levy on the path with planned bills, financing is open where the
institution is viable, and the chance of a history is its probability. -/
noncomputable def billInf {St : Type} (e : St → Disturbance) (g : St → ℕ)
    (x0 : InstitutionalState) (R : ℕ) (P : List St → St → ℝ) (D : VData I κ J)
    (u : ℝ) : VInf St I κ J :=
  { D with
    lam := fun n => billLevy e g x0 (refill R) (ihl n) * u
    kap := fun n => if FinancingOpen (billAt e g x0 (refill R) (ihl n)) then 1 else 0
    pr := fun n => histProb P (ihl n) }

/-- The full bill economy is the economy of `CompleteLoopRepairReserve`. -/
theorem billInf_full {St : Type} (e : St → Disturbance) (g : St → ℕ)
    (x0 : InstitutionalState) (R : ℕ) (P : List St → St → ℝ) (D : VData I κ J)
    (u c : ℝ) :
    (billInf e g x0 R P D u).full c
      = billOn (itree St) ihl e g x0 (refill R) P D u (fun _ => c) := rfl

/-- **The bill economy meets the conditions with no last date (PROVED).**
Levies are within `lbar`, financing is open or closed, and closures never
come twice in a row: if a node is closed, its parent was open, because a
closed parent is reopened by the refilling levy at the next date. -/
theorem billInf_ok {St : Type} [Fintype St] {e : St → Disturbance} {g : St → ℕ}
    {x0 : InstitutionalState} {R : ℕ} {P : List St → St → ℝ} {D : VData I κ J}
    {u lbar : ℝ} (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hS : Passing e g R)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hl : ((2 * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar) :
    InfOK (billInf e g x0 R P D u) lbar 1 where
  lam_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) hu
  lam_le := fun n => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hl
    exact_mod_cast (reserve_ceiling (g := g) hx0 hb hS.no_lasting (ihl n)).2.1
  open_or := fun n => by
    by_cases h : FinancingOpen (billAt e g x0 (refill R) (ihl n))
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  rows := fun n => by
    classical
    rw [CompleteLoopNodeRange.row_eq]
    split_ifs with hn
    · exact Nat.zero_le _
    · unfold CompleteLoopNodeRange.rowBefore
      rcases hp : (itree St).par n with _ | m
      · exact le_rfl
      · obtain ⟨s, hs⟩ := (infinite_follows hP).step n m hp
        have hc : ¬ FinancingOpen (billAt e g x0 (refill R) (ihl n)) := fun ho =>
          hn (ite_eq_left ho)
        have hparent : FinancingOpen (billAt e g x0 (refill R) (ihl m)) := by
          by_contra hpm
          exact hc (hs ▸ (reserve_covers (g := g) hx0 hb hS.no_lasting hS.small
            hS.cut (ihl m) s).2.1 hpm)
        show CompleteLoopNodeRange.row (itree St) _ m + 1 ≤ 1
        rw [CompleteLoopNodeRange.row_eq, ite_eq_left (show (billInf e g x0 R P D u).kap m = 1 from
          ite_eq_left hparent)]
  pr_pos := fun n => (histProb_pos_iff (fun h s => (hP h s).le) _).2 (reach_all hP _)
  pr_root := fun h => by simp [billInf, ihl, histProb]
  pr_sum := fun n => by
    show ∑ s, histProb P (ihl (ich n s)) = histProb P (ihl n)
    simp only [ihl_ich]
    exact histProb_sum hP1 _

/-- **What people hold with no last date from a start**: a vote equilibrium,
the chain and institution at every node, the stock ceiling, only cuts closing
financing and never twice in a row, settlement with every use named, and
capital and capacity in their bands. -/
structure HeldInf {St : Type} [Fintype St] (D : VData I κ J) (s1 : Start I)
    (e : St → Disturbance) (g : St → ℕ) (P : List St → St → ℝ) (R : ℕ) (u : ℝ)
    (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) : Prop where
  votes : (billInf e g s1.inst R P (dataAt D s1) u).VoteEq cT z a
  chain : ∀ n, NodeLinks (billOn (itree St) ihl e g s1.inst (refill R) P
        (dataAt D s1) u (fun _ => cT)) z a n ∧
      BillEvent (itree St) ihl e g s1.inst (refill R) P n ∧
      BillInst ihl e g s1.inst (refill R)
        (billOn (itree St) ihl e g s1.inst (refill R) P (dataAt D s1) u
          (fun _ => cT)) z a n
  stock : ∀ h, (billAt e g s1.inst (refill R) h).budget ≤ adminCost s1.inst + R
  closed : ∀ h s, ¬ FinancingOpen (billAt e g s1.inst (refill R) (s :: h)) →
      e s = Disturbance.budgetCut ∧
        FinancingOpen (billAt e g s1.inst (refill R) h)
  split : ∀ n s, BillSplit ihl e g s1.inst (refill R) u
      (billOn (itree St) ihl e g s1.inst (refill R) P (dataAt D s1) u
        (fun _ => cT)) z a n (ich n s)
  capital : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M
  capacity : ∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch

/-- **From a start in the band, people can plan with no last date (PROVED).**
The start may be where a surprise left them. Capital, capacity and claims are
the ones they bring, the institution is the one that is left, and the future
planned bills pass through the reserve. -/
theorem heldInf_of_inBand [Nonempty I] {St : Type} [Fintype St] [DecidableEq St]
    [Nonempty St] {D : VData I κ J} {lbar u : ℝ} {m0 M c ch : ℝ} {A R : ℕ}
    {s1 : Start I} {e : St → Disturbance} {g : St → ℕ} {P : List St → St → ℝ}
    (b : VoteBase D lbar) (hℓ : ∀ j, 0 < D.ℓ j) (hu : 0 ≤ u)
    (hm0 : 0 < m0) (hc : 0 < c) (hs : InBand D m0 M c ch A R s1)
    (hS : Passing e g R) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hl : ((2 * A + R : ℕ) : ℝ) * u ≤ lbar) :
    ∃ (m1 M1 cT ch1 : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ),
      0 < m1 ∧ 0 < cT ∧ HeldInf D s1 e g P R u m1 M1 cT ch1 z a := by
  have hb : s1.inst.budget ≤ adminCost s1.inst + R := by
    rw [hs.cost]; exact hs.stock
  have hl' : ((2 * adminCost s1.inst + R : ℕ) : ℝ) * u ≤ lbar := by
    rw [hs.cost]; exact hl
  have b' : VoteBase (dataAt D s1) lbar :=
    start_base b (hm0.trans_le hs.K_mem.1) (hc.trans_le hs.C_mem.1) hs.shares
  obtain ⟨m1, M1, cT, ch1, z, a, hm1, hcT, hv, hband, hcap, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date
      (W := billInf e g s1.inst R P (dataAt D s1) u) b'
      (billInf_ok hu hs.viable hb hS hP hP1 hl') (fun j => hℓ j)
  set V := billOn (itree St) ihl e g s1.inst (refill R) P (dataAt D s1) u
    (fun _ => cT) with hV
  have hkept : Kept V z a :=
    ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem, hv.share_mem⟩
  have hK : ∀ n, 0 < kN V plain z n := fun n => by
    unfold kN
    rcases V.tr.par n with _ | p
    · show 0 < (dataAt D s1).P.K0
      exact hm0.trans_le hs.K_mem.1
    · exact hm1.trans_le (hband p).1
  have hC : ∀ n, 0 < cap V z n := fun n => by
    unfold cap
    rcases V.tr.par n with _ | p
    · show 0 < CompleteLoopRationed.capTot (dataAt D s1).P
      rw [start_cap b.reg]
      exact hc.trans_le hs.C_mem.1
    · exact hcT.trans_le (hcap p).1
  have hf : ∀ n, baseN V z n ≤ topN V plain z n := fun n => by
    have h1 := base_le_top hfull hzB n
    have h2 := topN_plain (V := (billInf e g s1.inst R P (dataAt D s1) u).full cT)
      (ψ := fun _ => m1) (M := M1) (fun n _ => hband n) (inner_full n)
    rw [h2] at h1
    exact h1
  obtain ⟨hchain, hstock, hclosed, hsplit⟩ :=
    infinite_reserve b' hu hs.viable hb hS hP hl' hkept hK hC hf
  exact ⟨m1, M1, cT, ch1, z, a, hm1, hcT,
    ⟨hv, hchain, hstock, hclosed, hsplit, hband, hcap⟩⟩

/-- **Planning again after surprises, with no last date (PARTIAL).** One band
is chosen once. Start anywhere inside it. After any number of unforecast
bills that fit in the reserve, people are inside the same band, and from
there they hold a vote equilibrium with no last date on the future tree of
shocks, with every use of output named. The limits are those in the header:
every household has some labour, each surprise fits and is not on a cut date,
and future planned bills pass through the reserve. -/
theorem replan_no_last_date [Nonempty I] {D : VData I κ J} {lbar u : ℝ}
    (b : VoteBase D lbar) (hℓ : ∀ j, 0 < D.ℓ j) (hu : 0 ≤ u) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      c ≤ CompleteLoopRationed.capTot D.P ∧ CompleteLoopRationed.capTot D.P ≤ ch ∧
      ∀ (A R : ℕ), 0 < A → ((2 * A + R : ℕ) : ℝ) * u ≤ lbar →
      ∀ s0 : Start I, InBand D m0 M c ch A R s0 → ∀ (N : ℕ) (s1 : Start I),
      Reached.{0} D m0 M c ch u R s0 N s1 → InBand D m0 M c ch A R s1 ∧
        ∀ (St : Type) [Fintype St] [DecidableEq St] [Nonempty St]
          (e : St → Disturbance) (g : St → ℕ) (P : List St → St → ℝ),
          Passing e g R → (∀ h s, 0 < P h s) → (∀ h, ∑ s, P h s = 1) →
          ∃ (m1 M1 cT ch1 : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ),
            0 < m1 ∧ 0 < cT ∧ HeldInf D s1 e g P R u m1 M1 cT ch1 z a := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, h5, h6, h⟩ := replan.{0} b hu
  refine ⟨m0, M, c, ch, h1, h2, h3, h4, h5, h6,
    fun A R hA hl s0 hs0 N s1 hN => ?_⟩
  have key : InBand D m0 M c ch A R s1 := (h A R hA hl s0 hs0 N s1 hN).1
  exact ⟨key, fun St _ _ _ e g P hS hP hP1 =>
    heldInf_of_inBand b hℓ hu h1 h4 key hS hP hP1 hl⟩

/-- **NEGATIVE: a surprise that does not fit.** Drop the bound on its size. A
surprise of `R + 1` units on a date without a cut leaves no start in the band
to plan from, with or without a last date. -/
theorem too_big_no_last_date_NEGATIVE {D : VData I κ J} {m0 M c ch : ℝ}
    {A R : ℕ} {s0 : Start I} {St : Type*} {e : St → Disturbance} {g : St → ℕ}
    {P : List St → St → ℝ} {T : ℕ} (hA : 0 < A)
    (h0 : InBand D m0 M c ch A R s0) (hS : Passing e g R)
    (z : Plan (RHist P T)) (a : I → RHist P T → ℝ) (m : RHist P T)
    {s : St} (hs : e s ≠ Disturbance.budgetCut) :
    ¬ InBand D m0 M c ch A R (after e g R s0 z a m s (R + 1)) :=
  too_big_NEGATIVE hA h0 hS z a m hs

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopVoteTreeWitness

/-- **Witness (PROVED).** Yearly numbers, a reserve of one administration,
and a levy of at most 2% of output. For every `N` there is a place people
reach after `N` surprises, each of 100 units on a quiet date. From there
they hold a vote equilibrium with no last date, with cuts and passing surges
in the future tree, inside positive capital and capacity bands. -/
theorem replan_no_last_date_witness :
    ∃ m0 M c ch, 0 < m0 ∧ 0 < c ∧ ∀ N : ℕ, ∃ s1 : Start (Fin 2),
      Reached.{0} yearD m0 M c ch (1 / 15000) 100 yearStart N s1 ∧
      InBand yearD m0 M c ch 100 100 s1 ∧
      ∃ (m1 M1 cT ch1 : ℝ) (z : Plan (IHist (Fin 3)))
        (a : Fin 2 → IHist (Fin 3) → ℝ),
        0 < m1 ∧ 0 < cT ∧
        HeldInf yearD s1 eP gP pP 100 (1 / 15000) m1 M1 cT ch1 z a := by
  obtain ⟨m0, M, c, ch, hm0, hc, h⟩ := replan_witness
  refine ⟨m0, M, c, ch, hm0, hc, fun N => ?_⟩
  obtain ⟨s1, hN, hband, -⟩ := h N
  refine ⟨s1, hN, hband, ?_⟩
  exact heldInf_of_inBand yearD_base (fun j => by norm_num [yearD])
    (by norm_num) hm0 hc hband eP_passing pP_law.1 pP_law.2 (by norm_num)

end Witness

end CompleteLoopSurpriseInfinite

#print axioms CompleteLoopSurpriseInfinite.billInf_full
#print axioms CompleteLoopSurpriseInfinite.billInf_ok
#print axioms CompleteLoopSurpriseInfinite.heldInf_of_inBand
#print axioms CompleteLoopSurpriseInfinite.replan_no_last_date
#print axioms CompleteLoopSurpriseInfinite.too_big_no_last_date_NEGATIVE
#print axioms CompleteLoopSurpriseInfinite.replan_no_last_date_witness
