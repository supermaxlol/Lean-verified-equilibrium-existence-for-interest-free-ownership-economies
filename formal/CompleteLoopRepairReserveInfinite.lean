/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRepairReserve
import CompleteLoopVoteTreeJoin

/-!
# Cost jumps that pass, with a reserve, and no last date

`CompleteLoopRepairReserve` proves votes with a reserve on every finite tree
(`votes_reserve`) and the accounts with no last date for any plans that keep
them (`infinite_reserve`), and names the gap: there is no equilibrium with
no last date there. This file joins the two. The voting economy with extra
bills on the tree of all shock histories is `billInf`; it meets the
conditions of the infinite tree with at most one closure in a row
(`billInf_ok`), so `vote_equilibrium_no_last_date` gives the equilibrium and
`infinite_reserve` gives its accounts.

## Results

- `billInf_ok` (**PROVED**): when every extra bill is at most the reserve
  `R`, no bill comes on the date of a cut, and no surge lasts, the levy
  that refills to one administration and `R` costs at most `lbar` of output
  and financing never closes twice in a row, however often the jumps come.
  There is no bound on their number.
- `reserve_no_last_date` (**PROVED**): a vote equilibrium with no last date
  under cost jumps that pass and a reserve. Capital stays in `[m0, M]`,
  capacity carried out in `[cT, ch]`, the stock never exceeds one
  administration and `R`, only a cut closes financing and never twice in a
  row, and output is used up by named uses at every node, the extra bill
  and the reserve included, whichever shock comes next.
- `reserve_no_last_date_witness` (**PROVED**): yearly numbers. A cut and a
  surge that passes, each with chance `1 / 8` after every history, a reserve
  of one administration, votes by claims, no last date.
- `reserve_too_small_NEGATIVE` (**PROVED**): drop the bound on the bill. A
  bill above the reserve closes financing after every history, so the
  reserve covering the jump cannot be removed.

## Remaining gaps

- **Surges that last are not here.** A lasting surge doubles the cost for
  good. With at most `N` of them along each history they are in
  `CompleteLoopRepairLasting.lasting_no_last_date`, together with the reserve and
  with no last date. Without a bound on their number no levy rule
  keeps financing open
  (`CompleteLoopRepairSurge.endless_surge_NEGATIVE`).
- **The reserve and the levy are rules, not votes.** The theorems hold for
  each `R`, so a vote on it can be added.
- Each household has some labour or is impatient enough next to the
  worst return (`hj`), as in the join; `reserve_owner_witness` has an owner who
  never works.
- A cut destroys the reserve itself, so no reserve saves financing from a
  cut; it only keeps the closure to one date.
- The sizes of the extra bills are known and bounded by `R`. A bill nobody
  expected is a separate piece.

Status: **PARTIAL** as a whole, for the gaps above. The headline
`reserve_no_last_date` is proved as stated.
-/

namespace CompleteLoopRepairReserveInfinite

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopRepairSurge
  CompleteLoopRepairReserve CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTreeCut
  CompleteLoopVoteTreeJoin CompleteLoopVoteNode
open CompleteLoopTreeRangeInfinite (ich ipar_ich)

variable {St : Type*} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {e : St → Disturbance} {g : St → ℕ} {x0 : InstitutionalState}
  {P : List St → St → ℝ} {R : ℕ} {D : VData I κ J} {u lbar : ℝ}

open Classical in
/-- **The voting economy with extra bills and a reserve, with no last date.**
The levy is what the refilling rule sets on the path with bills, financing is
open where the institution is viable, and the chance of a history is its
probability. -/
noncomputable def billInf (e : St → Disturbance) (g : St → ℕ) (x0 : InstitutionalState)
    (P : List St → St → ℝ) (R : ℕ) (D : VData I κ J) (u : ℝ) : VInf St I κ J :=
  { D with
    lam := fun n => billLevy e g x0 (refill R) (ihl n) * u
    kap := fun n => if FinancingOpen (billAt e g x0 (refill R) (ihl n)) then 1 else 0
    pr := fun n => histProb P (ihl n) }

/-- The whole tree of `billInf` is the economy with bills of
`CompleteLoopRepairReserve`, at the same least capacity. -/
theorem billInf_full (c : ℝ) :
    (billInf e g x0 P R D u).full c
      = billOn (itree St) ihl e g x0 (refill R) P D u (fun _ => c) := rfl

/-- **The economy with bills meets the conditions on the infinite tree
(PROVED)**, with at most one closure in a row. The jumps may come at every
date; only their size is bounded, by the reserve. -/
theorem billInf_ok [Fintype St] (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hS : Passing e g R)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hl : ((2 * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar) :
    InfOK (billInf e g x0 P R D u) lbar 1 where
  lam_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) hu
  lam_le := fun n => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hl
    exact_mod_cast (reserve_ceiling hx0 hb hS.no_lasting (ihl n)).2.1
  open_or := fun n => by
    by_cases h5 : FinancingOpen (billAt e g x0 (refill R) (ihl n))
    · exact .inr (ite_eq_left h5)
    · exact .inl (ite_eq_right h5)
  rows := fun n => by
    classical
    rw [row_eq]
    split_ifs with h5
    · exact Nat.zero_le _
    unfold rowBefore
    rcases hp : (itree St).par n with _ | m
    · exact le_rfl
    obtain ⟨s, hs⟩ := (infinite_follows hP).step n m hp
    have hc : ¬ FinancingOpen (billAt e g x0 (refill R) (ihl n)) :=
      fun ho => h5 (ite_eq_left ho)
    have h6 : FinancingOpen (billAt e g x0 (refill R) (ihl m)) := by
      by_contra hm
      obtain ⟨-, h7, -, -⟩ := reserve_covers (g := g) hx0 hb hS.no_lasting hS.small
        hS.cut (ihl m) s
      exact hc (by rw [hs]; exact h7 hm)
    show row _ _ m + 1 ≤ 1
    rw [row_eq, ite_eq_left (show (billInf e g x0 P R D u).kap m = 1 from ite_eq_left h6)]
  pr_pos := fun n => (histProb_pos_iff (fun h s => (hP h s).le) _).2 (reach_all hP _)
  pr_root := fun h => by simp [billInf, ihl, histProb]
  pr_sum := fun n => by
    show ∑ s, histProb P (ihl (ich n s)) = histProb P (ihl n)
    simp only [ihl_ich]; exact histProb_sum hP1 _

/-- **Everything the loop says under cost jumps that pass, with a reserve
and no last date.** The vote equilibrium, the economy's links, the event and
the institution at every node, the stock's ceiling, only a cut closing
financing and never twice in a row, and the settlement with every use of
output named, the extra bill and the reserve included. -/
structure ReserveComplete [Fintype St] (e : St → Disturbance) (g : St → ℕ)
    (x0 : InstitutionalState) (P : List St → St → ℝ) (R : ℕ) (D : VData I κ J)
    (u c : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) : Prop where
  votes : (billInf e g x0 P R D u).VoteEq c z a
  chain : ∀ n, NodeLinks (billOn (itree St) ihl e g x0 (refill R) P D u (fun _ => c)) z a n ∧
    BillEvent (itree St) ihl e g x0 (refill R) P n ∧
    BillInst ihl e g x0 (refill R) (billOn (itree St) ihl e g x0 (refill R) P D u (fun _ => c))
      z a n
  stock : ∀ h, (billAt e g x0 (refill R) h).budget ≤ adminCost x0 + R
  closed : ∀ h s, ¬ FinancingOpen (billAt e g x0 (refill R) (s :: h)) →
    e s = Disturbance.budgetCut ∧ FinancingOpen (billAt e g x0 (refill R) h)
  split : ∀ n s, BillSplit ihl e g x0 (refill R) u
    (billOn (itree St) ihl e g x0 (refill R) P D u (fun _ => c)) z a n (ich n s)

/-- **Cost jumps that pass, with a reserve, and no last date (PROVED).**
Take the conditions of `VoteBase`, households that each have some labour,
chances positive at every history that add up, shocks that never surge for
good and never bring an extra bill above the reserve `R` or on the date of a
cut, and two administrations and `R` costing at most `lbar` of output. Then
there is a vote equilibrium with no last date in which the chain holds at
every node and output is used up by named uses, the extra bill and the
reserve included. Capital stays in `[m0, M]` and capacity carried out in
`[cT, ch]`. The jumps may come at every date; their number has no bound. -/
theorem reserve_no_last_date [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0 + R)
    (hS : Passing e g R) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hl : ((2 * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      ReserveComplete e g x0 P R D u cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hv, hband, hcap, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := billInf e g x0 P R D u) b
      (billInf_ok hu hx0 hb hS hP hP1 hl) hj
  set V := billOn (itree St) ihl e g x0 (refill R) P D u (fun _ => cT) with hV
  have hK : ∀ n, 0 < kN V plain z n := fun n => by
    show 0 < kN ((billInf e g x0 P R D u).full cT) plain z n
    unfold kN
    rcases ((billInf e g x0 P R D u).full cT).tr.par n with _ | p
    · exact b.reg.K0_pos
    · exact h1.trans_le (hband p).1
  have hC : ∀ n, 0 < cap V z n := fun n => by
    show 0 < cap ((billInf e g x0 P R D u).full cT) z n
    unfold cap
    rcases ((billInf e g x0 P R D u).full cT).tr.par n with _ | p
    · exact CompleteLoopRationed.capTot_pos b.reg
    · exact h2.trans_le (hcap p).1
  obtain ⟨s0⟩ := ‹Nonempty St›
  have hf : ∀ n, baseN V z n ≤ topN V plain z n := fun n => by
    have h3 := base_le_top hfull hzB n
    have h4 := topN_plain (V := (billInf e g x0 P R D u).full cT) (ψ := fun _ => m0)
      (M := M) (fun n _ => hband n) (show CompleteLoopVoteTree.Inner
        ((billInf e g x0 P R D u).full cT) n from ⟨ich n s0, ipar_ich n s0⟩)
    rw [h4] at h3
    exact h3
  have hkept : Kept V z a := ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem,
    hv.share_mem⟩
  obtain ⟨hch, hstock, hclosed, hsplit⟩ :=
    infinite_reserve b hu hx0 hb hS hP hl hkept hK hC hf
  exact ⟨m0, M, cT, ch, z, a, h1, h2, ⟨hv, hch, hstock, hclosed, hsplit⟩, hband, hcap⟩

/-- **NEGATIVE: the reserve must cover the jump.** Drop the bound on the
extra bill. A bill above the reserve closes financing after every history,
so `Passing.small` cannot be removed. -/
theorem reserve_too_small_NEGATIVE (hx0 : InstitutionalViability x0)
    (ha : 0 < adminCost x0) (hb : x0.budget ≤ adminCost x0 + R)
    (hs : ∀ s, e s ≠ Disturbance.costSurge) {s : St}
    (hc : e s ≠ Disturbance.budgetCut) (hg : R < g s) (h : List St) :
    ¬ FinancingOpen (billAt e g x0 (refill R) (s :: h)) :=
  small_reserve_NEGATIVE hx0 ha hb hs hc hg h

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopVoteTreeWitness

/-- **Witness with no last date (PROVED).** Yearly numbers, votes by claims,
a cut and a surge that passes each with chance `1 / 8` after every history,
and a reserve of one administration. There is a vote equilibrium with no
last date, the stock never above two administrations, only a cut closing
financing and never twice in a row, and every use of output named. The surge
leaves financing open, and a cut after a quiet date closes it. -/
theorem reserve_no_last_date_witness :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist (Fin 3))) (a : Fin 2 → IHist (Fin 3) → ℝ),
      0 < m0 ∧ 0 < cT ∧
      ReserveComplete eP gP canonicalInstitutionalState pP 100 yearD (1 / 15000) cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      FinancingOpen (billAt eP gP canonicalInstitutionalState (refill 100) [2, 0]) ∧
      ¬ FinancingOpen (billAt eP gP canonicalInstitutionalState (refill 100) [1, 0]) := by
  have hv := canonical_institutional_viability
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5⟩ := reserve_no_last_date (St := Fin 3) (e := eP)
    (g := gP) (x0 := canonicalInstitutionalState) (R := 100) (P := pP) (u := 1 / 15000) yearD_base
    (fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv
    (canonical_tight.1.trans (Nat.le_add_right _ _)) eP_passing pP_law.1 pP_law.2
    (by rw [canonical_tight.2]; norm_num)
  refine ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, reserve_choice.1, ?_⟩
  rw [(bill_open_iff hv _).2]
  decide

open CompleteLoopVoteTreeHours CompleteLoopVoteTreeOwners in
/-- **Witness with an owner who never works (PROVED).** The yearly economy
with chosen hours in which the second household owns all claims at the start
and has no labour, cuts and surges that pass each with chance `1 / 8`, and a
reserve of one administration. There is a vote equilibrium with no last date
with every use of output named. -/
theorem reserve_owner_witness :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist (Fin 3))) (a : Fin 2 → IHist (Fin 3) → ℝ),
      0 < m0 ∧ 0 < cT ∧
      ReserveComplete eP gP canonicalInstitutionalState pP 100
        (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 15000) cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (hoursD ownG ![0, 1] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule).ℓ 1 = 0 := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5⟩ := reserve_no_last_date (St := Fin 3) (e := eP)
    (g := gP) (x0 := canonicalInstitutionalState) (R := 100) (P := pP) (u := 1 / 15000)
    (hours_base ownG_base) owner_or_worker (by norm_num) canonical_institutional_viability
    (canonical_tight.1.trans (Nat.le_add_right _ _)) eP_passing pP_law.1 pP_law.2
    (by rw [canonical_tight.2]; norm_num)
  exact ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, owner_idle⟩

end Witness

end CompleteLoopRepairReserveInfinite

#print axioms CompleteLoopRepairReserveInfinite.billInf_full
#print axioms CompleteLoopRepairReserveInfinite.billInf_ok
#print axioms CompleteLoopRepairReserveInfinite.reserve_no_last_date
#print axioms CompleteLoopRepairReserveInfinite.reserve_too_small_NEGATIVE
#print axioms CompleteLoopRepairReserveInfinite.reserve_no_last_date_witness
#print axioms CompleteLoopRepairReserveInfinite.reserve_owner_witness
