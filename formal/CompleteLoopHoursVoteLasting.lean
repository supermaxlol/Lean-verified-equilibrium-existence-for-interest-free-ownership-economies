/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursVoteJoin
import CompleteLoopRepairLasting

/-!
# Cost jumps that last, in the loop where the vote on the levy moves hours

**Status: PROVED.**

`CompleteLoopHoursVoteJoin.hours_loop` has a vote on the split of the levy that moves
hours, with no last date. It leaves out jumps in the cost of administration that
last. `CompleteLoopRepairLasting.lasting_no_last_date` has those jumps, and there the
vote leaves hours alone. This file has both.

## PROVED

- `bill_hours_loop`: the general form. Take any levy rule, any extra bills and any
  shocks along the histories for which levies cost at most `lbar` of output and
  closures come at most `k` in a row (`InfOK`). Then there is the loop of
  `hours_loop` with the extra bills in it (`BillLoop`): best plans of consumption,
  hours and claims, votes that no decisive coalition can beat, the accounts of every
  node, event and institution at every node, and settlement with every use of output
  named. One band for capital and one for compute serve all of them.
- `lasting_hours_loop`: along every history costs jump for good at most `N` times, and
  each such jump doubles the cost of administration. Jumps that pass may come at
  every date, each at most the reserve `R`. The levy refills the stock to one
  administration at the cost in force and `R`. Then the loop holds. The cost in
  force, the stock and the dates of closure are stated, and extra bills and
  administration are paid in full.
- `lasting_hours_witness`: yearly numbers. After every history a cut, a jump that passes
  and a jump that lasts have chance `1/8` each, and two jumps last. At every node
  the levy is positive, both households work, and moving the levy off wages would
  raise the hours of both.
- `lasting_hours_owner_witness`: the same with an owner who never works.

## NEGATIVE

- `endless_jumps_NEGATIVE`: drop the bound on the number of lasting jumps. When one
  state always brings a jump that lasts, then under every levy rule with a largest
  levy, and in every loop, capital falls below any floor along the history that
  repeats that state. So no band for capital is left.

## Limits

- The number of lasting jumps along a history is at most `N`, and each doubles the cost.
- No extra bill comes on the date of a cut.
- The highest levy, `(2 ^ (N + 1) * administration + R) * u`, has to fit under `lbar`.
- The levy's size and the reserve are rules here, not votes.
- The other limits are those of `hours_loop`: firms use at most the compute they
  would want under the heaviest levy on wages, a household that never works starts
  with claims and has `β (1 - δ) ^ (1 - σ) < 1`, the voting quota is at least one half,
  and uniqueness is not claimed.

## Label

**PROVED**, with these limits.
-/

namespace CompleteLoopHoursVoteLasting

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopRepairSurge
  CompleteLoopRepairReserve CompleteLoopRepairLasting CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut
  CompleteLoopVoteTreeJoin CrraGeneralSigma
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopHoursTree CompleteLoopHoursVoteTree
  CompleteLoopHoursVoteTight CompleteLoopHoursVoteCut CompleteLoopHoursVoteJoin
open CompleteLoopTreeRangeInfinite (ich ipar_ich)
open CompleteLoopHoursScarce (demS demS_mono)

universe w

/-! ## The loop with extra bills, for any rule and any shocks -/

section General

variable {St : Type w} [Fintype St] {L I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J]

open Classical in
/-- **The voting economy with extra bills on the tree of all histories.** Each node
has the label `hl n`: what happened up to it. -/
noncomputable def billInf (hl : IHist St → List L) (e : L → Disturbance) (g : L → ℕ)
    (x0 : InstitutionalState) (f : LevyRule L) (P : List L → L → ℝ) (D : VData I κ J) (u : ℝ) :
    VInf St I κ J :=
  { D with
    lam := fun n => billLevy e g x0 f (hl n) * u
    kap := fun n => if FinancingOpen (billAt e g x0 f (hl n)) then 1 else 0
    pr := fun n => histProb P (hl n) }

omit [Fintype St] [DecidableEq J] in
theorem billInf_full (hl : IHist St → List L) (e : L → Disturbance) (g : L → ℕ)
    (x0 : InstitutionalState) (f : LevyRule L) (P : List L → L → ℝ) (D : VData I κ J) (u c : ℝ) :
    (billInf hl e g x0 f P D u).full c = billOn (itree St) hl e g x0 f P D u fun _ => c := rfl

/-- **Settlement at `m` with every use of output named, the extra bill too**, when `n`
comes next: what households use with the cost of their work, capital carried
out, the voted investment, running the compute in use, the extra bill,
administration, the stock carried on, and what a cut destroys. -/
def BillSettle (F : Tech) (E : HEcon I κ J) (C : IHist St → ℝ) (hl : IHist St → List L)
    (e : L → Disturbance) (g : L → ℕ) (x0 : InstitutionalState) (f : LevyRule L) (u : ℝ)
    (V : VTree (IHist St) I κ J) (z : Plan (IHist St)) (a : I → IHist St → ℝ) (m n : IHist St) :
    Prop :=
  ∃ s, hl n = s :: hl m ∧
    ∑ j, eatsF F E (C m) V z a j m + z m 0 + iT F V plain z m + uc E.P * C m
        + paidBill (billAt e g x0 f (hl m)) (billLevy e g x0 f (hl m)) (g s)
            * (u * yT F V plain z m)
        + paidAdmin (afterBill (billAt e g x0 f (hl m)) (billLevy e g x0 f (hl m)) (g s))
            (billLevy e g x0 f (hl m) - g s) (e s) * (u * yT F V plain z m)
        + (billAt e g x0 f (hl n)).budget * (u * yT F V plain z m)
        + cutLoss (afterBill (billAt e g x0 f (hl m)) (billLevy e g x0 f (hl m)) (g s)) (e s)
            * (u * yT F V plain z m)
      = yT F V plain z m + (1 - E.P.δ) * kN V plain z m
        + (billAt e g x0 f (hl m)).budget * (u * yT F V plain z m)

/-- **The loop in which the vote on the levy moves hours, with extra bills and no last
date**, at the technology `F`, with compute `C n` in use at the node `n`. -/
structure BillLoop (F : Tech) (E : HEcon I κ J) (C : IHist St → ℝ) (hl : IHist St → List L)
    (e : L → Disturbance) (g : L → ℕ) (x0 : InstitutionalState) (f : LevyRule L)
    (P : List L → L → ℝ) (D : VData I κ J) (u c : ℝ) (z : Plan (IHist St))
    (a : I → IHist St → ℝ) : Prop where
  /-- plans that catch up with every rival, claims that add up, and no ballot
  beaten, with hours, output and rent read at each split a voter compares -/
  votes : VoteEqI F (omE E) (billInf hl e g x0 f P D u) c z a
  /-- no other plan of consumption, hours and claims does better -/
  best : BestI F E (billInf hl e g x0 f P D u) c C z a
  /-- the accounts of every node -/
  node : ∀ n, NodeAt F E (C n) ((billInf hl e g x0 f P D u).full c) z a n
  /-- the event at every node, with the extra bill -/
  event : ∀ n, BillEvent (itree St) hl e g x0 f P n
  /-- the institution at every node. Where it fails, new claims stop and capital
  wears out -/
  inst : ∀ n, BillInst hl e g x0 f ((billInf hl e g x0 f P D u).full c) z a n
  /-- settlement with every use named, whichever shock comes next -/
  settle : ∀ m n, ipar n = some m →
    BillSettle F E C hl e g x0 f u ((billInf hl e g x0 f P D u).full c) z a m n

variable {E : HEcon I κ J} {x : I → ℝ} {dc bc tlo thi lbar u c : ℝ}
  {r : VotingRulesOnMenu.VotingRule I} {hl : IHist St → List L} {e : L → Disturbance} {g : L → ℕ}
  {x0 : InstitutionalState} {f : LevyRule L} {P : List L → L → ℝ} {z : Plan (IHist St)}
  {a : I → IHist St → ℝ}

/-- **A vote equilibrium with the accounts of its nodes is the loop with bills (PROVED).** -/
theorem bill_loop_of {F : Tech} {C : IHist St → ℝ} {k : ℕ}
    (b : SplitCore E x dc bc tlo thi r lbar) (hf : Follows (itree St) hl P)
    (hx0 : InstitutionalViability x0)
    (hok : InfOK (billInf hl e g x0 f P (splitD E x dc bc tlo thi r lbar) u) lbar k)
    (hv : VoteEqI F (omE E) (billInf hl e g x0 f P (splitD E x dc bc tlo thi r lbar) u) c z a)
    (hS : ∀ n, NodeAt F E (C n)
      ((billInf hl e g x0 f P (splitD E x dc bc tlo thi r lbar) u).full c) z a n) :
    BillLoop F E C hl e g x0 f P (splitD E x dc bc tlo thi r lbar) u c z a := by
  set D := splitD E x dc bc tlo thi r lbar with hD
  set W := billInf hl e g x0 f P D u with hW
  refine ⟨hv, best_inf b.σ_gt_one (fun j n => mul_pos (pow_pos (b.hreg.reg.β_pos j) _)
    (hok.pr_pos n)) hv.toAllocI hS, hS, fun n => ⟨fun h0 => by rw [hf.root n h0]; rfl, fun m hm => ?_⟩,
    fun n => ⟨⟨fun ho => ?_, fun hi => hi.2.2.1⟩, fun hc => ?_⟩, fun m n hp => ?_⟩
  · obtain ⟨s, hs⟩ := hf.step n m hm
    have hr := hf.reach n
    rw [hs] at hr
    exact ⟨s, hs, hr.1, by rw [hs]; rfl, by rw [hs]; rfl⟩
  · have hv := (bill_open_iff (e := e) (g := g) (f := f) hx0 (hl n)).1.2 ho
    refine ⟨hv.1, ⟨?_, hv.2.1.2.2.2.2.1⟩, ho, hv, viable_subset_kernel hv⟩
    obtain ⟨t', gv, i, v, o, sa, st, F, b, cv, ca, cp, cm, hx⟩ :=
      billAt_charter (e := e) (g := g) (x0 := x0) (f := f) (hl n)
    rw [hx]
  · have h0 : (W.house c).κ n = 0 := ite_eq_right hc
    have h1 : ∀ j, a j n ≤ (1 - E.P.δ)
        * ain (frame (W.full c) fun j => crraUtility ((W.full c).σ j)) j (a j) n :=
      fun j => (hv.limits j n).2 h0
    refine ⟨fun hi => hc ((bill_open_iff hx0 _).1.1 hi), h1, ?_⟩
    rw [hv.clear n, ← (hS n).owned, mul_sum]
    exact sum_le_sum fun j _ => h1 j
  · obtain ⟨s, hs⟩ := hf.step n m hp
    refine ⟨s, hs, ?_⟩
    have h1 : ((billAt e g x0 f (hl m)).budget : ℝ) + billLevy e g x0 f (hl m)
        = paidBill (billAt e g x0 f (hl m)) (billLevy e g x0 f (hl m)) (g s)
          + paidAdmin (afterBill (billAt e g x0 f (hl m)) (billLevy e g x0 f (hl m)) (g s))
            (billLevy e g x0 f (hl m) - g s) (e s)
          + (billAt e g x0 f (hl n)).budget
          + cutLoss (afterBill (billAt e g x0 f (hl m)) (billLevy e g x0 f (hl m)) (g s)) (e s) := by
      rw [hs]
      exact_mod_cast bill_ledger x0 (billAt e g x0 f (hl m)) (billLevy e g x0 f (hl m)) (g s) (e s)
    have h2 := (hS m).goods
    have h3 : (W.full c).lam m = billLevy e g x0 f (hl m) * u := rfl
    rw [h3, mul_assoc] at h2
    linear_combination h2 - (u * yT F (W.full c) plain z m) * h1

omit [Fintype St] in
/-- **The loop with extra bills, for any levy rule and any shocks that keep the limits
(PROVED).** One band for capital and one for compute serve every set of shocks,
every labelling of the histories, every levy rule and every bill for which
levies cost at most `lbar` of output and closures come at most `k` in a row. -/
theorem bill_hours_loop [Nonempty I] (b : SplitCore E x dc bc tlo thi r lbar)
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) (k : ℕ) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St L : Type w) [Fintype St] [DecidableEq St] [Nonempty St]
        (hl : IHist St → List L) (e : L → Disturbance) (g : L → ℕ) (x0 : InstitutionalState) (f : LevyRule L)
        (P : List L → L → ℝ) (u : ℝ), InstitutionalViability x0 → Follows (itree St) hl P →
        InfOK (billInf hl e g x0 f P (splitD E x dc bc tlo thi r lbar) u) lbar k →
        ∃ z a, BillLoop (idleMarket E ((1 - tlo) * lbar)) E
            (usedN E ((1 - tlo) * lbar)
              ((billInf hl e g x0 f P (splitD E x dc bc tlo thi r lbar) u).full c) z)
            hl e g x0 f P (splitD E x dc bc tlo thi r lbar) u c z a ∧
          (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch) ∧
          ((∃ t g0, SplitBase E x dc bc tlo thi r lbar t g0) →
            BillLoop (market E) E
              (cap ((billInf hl e g x0 f P (splitD E x dc bc tlo thi r lbar) u).full c) z)
              hl e g x0 f P (splitD E x dc bc tlo thi r lbar) u c z a) := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, hall⟩ := idle_votes.{w} b hj k
  refine ⟨m0, M, c, ch, h1, h2, h3, h4, fun St L _ _ _ hl e g x0 f P u hx0 hf hok => ?_⟩
  obtain ⟨z, a, hv, hB, hsc⟩ := hall St _ rfl hok
  have hD0 : ∀ n, 0 < demS E
      (kN ((billInf hl e g x0 f P (splitD E x dc bc tlo thi r lbar) u).full c) plain z n)
      ((1 - tlo) * lbar) := fun n => by
    rw [← CompleteLoopHoursLasts.low_D b.hreg b.tau0 b.wage_ok (hB.K_pos n)]
    exact (CompleteLoopHoursLasts.low_reg b.hreg b.wage_ok).D_pos (hB.K_pos n)
  refine ⟨z, a, bill_loop_of b hf hx0 hok hv fun n => ?_, hB.capital, hB.compute, fun h => ?_⟩
  · exact node_at b rfl rfl hv.toAllocI (hok.lam_nonneg n) (hok.lam_le n) (hB.K_pos n)
      (lt_min (hB.C_pos n) (hD0 n)) (min_le_left _ _) (fun τ _ _ => ⟨rfl, rfl⟩) (min_le_right _ _)
  · obtain ⟨hv', hs⟩ := hsc h rfl
    exact bill_loop_of b hf hx0 hok hv' fun n =>
      node_at b rfl rfl hv'.toAllocI (hok.lam_nonneg n) (hok.lam_le n) (hB.K_pos n) (hB.C_pos n) le_rfl
        (fun τ _ _ => ⟨rfl, rfl⟩) (hs n)

end General

/-! ## Jumps that last -/

section Lasts

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
  {E : HEcon I κ J} {x : I → ℝ} {dc bc tlo thi lbar u c : ℝ} {r : VotingRulesOnMenu.VotingRule I}

/-- **What the institution does under both kinds of jump.** Each lasting jump so far
has doubled the cost in force. The stock is at most one administration at that
cost and the reserve. Only a cut or a lasting jump closes financing, and after
a failure only a lasting jump keeps it closed. Extra bills and administration
are paid in full, whichever shock comes. -/
structure JumpBook {St : Type w} (H : List St → St → Disturbance) (g : St × Disturbance → ℕ)
    (x0 : InstitutionalState) (R : ℕ) : Prop where
  cost : ∀ h, adminCost (instL H g x0 R h) = 2 ^ surgesIn Prod.snd (lab H h) * adminCost x0
  stock : ∀ h, (instL H g x0 R h).budget ≤ adminCost (instL H g x0 R h) + R
  closed : ∀ h s, ¬ FinancingOpen (instL H g x0 R (s :: h)) → H h s = Disturbance.costSurge ∨
    H h s = Disturbance.budgetCut ∧ FinancingOpen (instL H g x0 R h)
  paid : ∀ h s, paidBill (instL H g x0 R h) (billLevy Prod.snd g x0 (refill R) (lab H h))
      (g (s, H h s)) = g (s, H h s) ∧
    paidAdmin (afterBill (instL H g x0 R h) (billLevy Prod.snd g x0 (refill R) (lab H h))
        (g (s, H h s)))
      (billLevy Prod.snd g x0 (refill R) (lab H h) - g (s, H h s)) (H h s)
      = adminCost (instL H g x0 R (s :: h))

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- The refilling levy keeps this book (PROVED). -/
theorem jump_book {St : Type w} {H : List St → St → Disturbance} {g : St × Disturbance → ℕ}
    {x0 : InstitutionalState} {R N : ℕ} (hx0 : InstitutionalViability x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hS : Lasting H g R N) : JumpBook H g x0 R := by
  have hst := fun h => both_stock (e := Prod.snd) (g := g) hx0 hb hS.small hS.cut (lab H h)
  refine ⟨fun h => bill_surges _ _, fun h => (hst h).1, fun h s hc => ?_, fun h s =>
    ⟨((hst h).2.2 (s, H h s)).1, ((hst h).2.2 (s, H h s)).2.1⟩⟩
  obtain ⟨-, -, g1, g2⟩ := (hst h).2.2 (s, H h s)
  by_contra hne
  push Not at hne
  by_cases ho : FinancingOpen (instL H g x0 R h)
  · exact hc (g2 ho hne.1 fun h5 => hne.2 h5 ho)
  · exact hc (g1 ho hne.1)

/-- **Lasting cost jumps in the loop where the vote moves hours, with no last date
(PROVED).** From `SplitCore`, all on primitives. Along every history costs jump
for good at most `N` times, and each jump doubles them. Jumps that pass may come
at every date, each at most the reserve `R` and none on the date of a cut. The
levy refills the stock to one administration at the cost in force and `R`, and
costs at most `lbar` of output at the highest cost. Then there is the loop of
`hours_loop` with the bills in it. One band for capital and one for compute
serve every set of shocks with the same `N`. When compute is scarce at the start
and wears out fast enough (`SplitBase`), all of it is in use at every node. -/
theorem lasting_hours_loop [Nonempty I] (b : SplitCore E x dc bc tlo thi r lbar)
    (hj : ∀ j, 0 < E.e j ∨ E.P.β j * (1 - E.P.δ) ^ (1 - E.σ j) < 1) (hu : 0 ≤ u) (N : ℕ) :
    ∃ m0 M c ch, 0 < m0 ∧ m0 ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w) [Fintype St] [DecidableEq St] [Nonempty St]
        (H : List St → St → Disturbance) (g : St × Disturbance → ℕ) (x0 : InstitutionalState)
        (P : List St → St → ℝ) (R : ℕ), InstitutionalViability x0 →
        x0.budget ≤ adminCost x0 + R → Lasting H g R N → (∀ h s, 0 < P h s) →
        (∀ h, ∑ s, P h s = 1) → ((2 ^ (N + 1) * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar →
        ∃ z a, BillLoop (idleMarket E ((1 - tlo) * lbar)) E
            (usedN E ((1 - tlo) * lbar)
              ((bothInf H g x0 P R (splitD E x dc bc tlo thi r lbar) u).full c) z)
            (lhl H) Prod.snd g x0 (refill R) (labP H P) (splitD E x dc bc tlo thi r lbar) u c z a ∧
          JumpBook H g x0 R ∧
          (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch) ∧
          ((∃ t g0, SplitBase E x dc bc tlo thi r lbar t g0) →
            BillLoop (market E) E
              (cap ((bothInf H g x0 P R (splitD E x dc bc tlo thi r lbar) u).full c) z)
              (lhl H) Prod.snd g x0 (refill R) (labP H P) (splitD E x dc bc tlo thi r lbar)
              u c z a) := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, hall⟩ := bill_hours_loop.{w} b hj (N + 1)
  refine ⟨m0, M, c, ch, h1, h2, h3, h4, fun St _ _ _ H g x0 P R hx0 hb hS hP hP1 hl => ?_⟩
  obtain ⟨z, a, hL, hK, hC, hm⟩ := hall St (St × Disturbance) (lhl H) Prod.snd g x0 (refill R)
    (labP H P) u hx0 (lab_follows hP) (bothInf_ok hu hx0 hb hS hP hP1 hl)
  exact ⟨z, a, hL, jump_book hx0 hb hS, hK, hC, hm⟩

/-! ## NEGATIVE: jumps with no bound on their number -/

/-- The node at which the same state has come `k` times. -/
def again {St : Type w} (s : St) (k : ℕ) : IHist St := ⟨k, fun _ => s⟩

theorem again_succ {St : Type w} (s : St) (k : ℕ) : again s (k + 1) = ich (again s k) s := by
  unfold again ich
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem again_ihl {St : Type w} (s : St) (k : ℕ) : ihl (again s k) = List.replicate k s := by
  induction k with
  | zero => simp [again, ihl]
  | succ k ih => rw [again_succ, ihl_ich, ih, List.replicate_succ]

/-- **NEGATIVE: the bound on the number of lasting jumps can't be dropped.** Let one
state always bring a jump that lasts, let administration cost something, and
take any levy rule with a largest levy. In every loop, at any technology, wear
and least compute, capital falls below any floor along the history that repeats
that state. Closures there go on for ever, and no saver can add claims. -/
theorem endless_jumps_NEGATIVE {St : Type w} [Fintype St] {e : St → Disturbance}
    {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ} {F : Tech}
    {C : IHist St → ℝ} {z : Plan (IHist St)} {a : I → IHist St → ℝ} {D : VData I κ J} {L : ℕ}
    (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0) (hL : ∀ h, levyAt e x0 f h ≤ L)
    {s : St} (hs : e s = Disturbance.costSurge) (hδ0 : 0 < E.P.δ) (hδ : E.P.δ ≤ 1)
    (hD : D.P.δ = E.P.δ) (h : LoopI F E C e x0 f P D u c z a) {m : ℝ} (hm : 0 < m) :
    ∃ n, z n 0 < m := by
  obtain ⟨k0, hk⟩ := endless_surge_NEGATIVE hx0 ha hL hs
  have h1 : ∀ k, k0 ≤ k → z (again s k) 0
      ≤ (1 - E.P.δ) * kN ((onTree e x0 f P D u).full c) plain z (again s k) := fun k hk' => by
    have := (h.closed (again s k) (by rw [again_ihl]; exact hk k hk')).2.2
    rwa [show ((onTree e x0 f P D u).full c).P.δ = E.P.δ from hD] at this
  have h2 : ∀ k, kN ((onTree e x0 f P D u).full c) plain z (again s (k + 1)) = z (again s k) 0 :=
    fun k => by
      unfold kN
      rw [show ((onTree e x0 f P D u).full c).tr.par (again s (k + 1)) = some (again s k) from by
        rw [again_succ]; exact ipar_ich _ _]
      rfl
  have hq0 : 0 ≤ 1 - E.P.δ := by linarith
  have h3 : ∀ d, z (again s (k0 + d)) 0 ≤ (1 - E.P.δ) ^ d * z (again s k0) 0 := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      have h4 := h1 (k0 + (d + 1)) (by omega)
      rw [show k0 + (d + 1) = k0 + d + 1 from rfl, h2] at h4
      calc _ ≤ _ := h4
        _ ≤ (1 - E.P.δ) * ((1 - E.P.δ) ^ d * z (again s k0) 0) := mul_le_mul_of_nonneg_left ih hq0
        _ = _ := by ring
  have h5 : Tendsto (fun d : ℕ => (1 - E.P.δ) ^ d * z (again s k0) 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 (by linarith)).mul_const
      (z (again s k0) 0)
  obtain ⟨d, hd⟩ := (h5.eventually (gt_mem_nhds hm)).exists
  exact ⟨_, (h3 d).trans_lt hd⟩

end Lasts

/-! ## Witnesses at yearly numbers -/

section Witness

/-- The yearly economy with chosen hours and both kinds of jump: 100 units of
administration at the start, a reserve of 100, and a unit costs `1/100000` of
output. -/
noncomputable abbrev jumpY (G : HEcon (Fin 2) (Fin 1) (Fin 1)) (y : Fin 2 → ℝ) (dc : ℝ) :
    VInf (Fin 4) (Fin 2) (Fin 1) (Fin 1) :=
  bothInf (upTo 2 four) fourG canonicalInstitutionalState fourP 100
    (splitD G y dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50)) (1 / 100000)

theorem jumpY_levy {G : HEcon (Fin 2) (Fin 1) (Fin 1)} {y : Fin 2 → ℝ} {dc : ℝ}
    (n : IHist (Fin 4)) : 0 < (jumpY G y dc).lam n := by
  have hb := jump_book canonical_institutional_viability
    (canonical_tight.1.trans (Nat.le_add_right _ 100)) (four_lasting 2)
  have h1 := hb.stock (ihl n)
  have h2 := hb.cost (ihl n)
  rw [canonical_tight.2] at h2
  have h3 : 0 < 2 ^ surgesIn Prod.snd (lab (upTo 2 four) (ihl n)) * 100 := by positivity
  have h4 : 0 < billLevy Prod.snd fourG canonicalInstitutionalState (refill 100)
      (lhl (upTo 2 four) n) := by
    rw [(both_step (e := Prod.snd) (g := fourG) (x0 := canonicalInstitutionalState) (R := 100)
      (lab (upTo 2 four) (ihl n)) (0, Disturbance.none)).1]
    change 0 < 2 * adminCost (instL (upTo 2 four) fourG canonicalInstitutionalState 100 (ihl n)) + 100
      - (instL (upTo 2 four) fourG canonicalInstitutionalState 100 (ihl n)).budget
    omega
  exact mul_pos (by exact_mod_cast h4) (by norm_num)

/-- **Witness (PROVED).** Yearly numbers, votes by claims, no last date. Capital's share
is a third, capital loses 8% a year, and compute may lose any part. After every
history a cut, a jump that passes and a jump that lasts have chance `1/8` each,
and the first two jumps that last do last. The levy is at most `9 / 1000` of
output. At every node it is positive, and moving it off wages would raise the
hours of both households. The cost of administration is 100 at the start, 200
after the first jump that lasts and 400 after the second. A jump that lasts
closes financing for that date, and one that passes does not. -/
theorem lasting_hours_witness {dc : ℝ} (h0 : 0 ≤ dc) (h1 : dc < 1) :
    ∃ (m0 M c ch : ℝ) (z : Plan (IHist (Fin 4))) (a : Fin 2 → IHist (Fin 4) → ℝ)
      (C : IHist (Fin 4) → ℝ), 0 < m0 ∧ 0 < c ∧
      BillLoop (idleMarket yearH ((1 - 0) * (1 / 50))) yearH C (lhl (upTo 2 four)) Prod.snd fourG
        canonicalInstitutionalState (refill 100) (labP (upTo 2 four) fourP)
        (splitD yearH ![3 / 4, 1 / 4] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50))
        (1 / 100000) c z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (∀ n, 0 < (jumpY yearH ![3 / 4, 1 / 4] dc).lam n ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, s < s' → ∀ j,
          hM yearH (kN ((jumpY yearH ![3 / 4, 1 / 4] dc).full c) plain z n) (C n)
              ((1 - s) * (jumpY yearH ![3 / 4, 1 / 4] dc).lam n) j
            < hM yearH (kN ((jumpY yearH ![3 / 4, 1 / 4] dc).full c) plain z n) (C n)
              ((1 - s') * (jumpY yearH ![3 / 4, 1 / 4] dc).lam n) j) ∧
      adminCost (instL (upTo 2 four) fourG canonicalInstitutionalState 100 [3]) = 200 ∧
      adminCost (instL (upTo 2 four) fourG canonicalInstitutionalState 100 [3, 0, 3]) = 400 ∧
      adminCost (instL (upTo 2 four) fourG canonicalInstitutionalState 100 [3, 3, 0, 3]) = 400 ∧
      FinancingOpen (instL (upTo 2 four) fourG canonicalInstitutionalState 100 [2, 0]) ∧
      ¬ FinancingOpen (instL (upTo 2 four) fourG canonicalInstitutionalState 100 [3, 0]) := by
  have hv := canonical_institutional_viability
  obtain ⟨m0, M, c, ch, h2, -, -, h5, hall⟩ := lasting_hours_loop.{0} (yearS_core h0 h1)
    (fun j => Or.inl (by fin_cases j <;> norm_num [yearH])) (u := 1 / 100000) (by norm_num) 2
  obtain ⟨z, a, hL, -, hB, hC, -⟩ := hall (Fin 4) (upTo 2 four) fourG canonicalInstitutionalState
    fourP 100 hv (canonical_tight.1.trans (Nat.le_add_right _ _)) (four_lasting 2) fourP_law.1
    fourP_law.2 (by rw [canonical_tight.2]; norm_num)
  refine ⟨m0, M, c, ch, z, a, _, h2, h5, hL, hB, hC, fun n => ⟨jumpY_levy n,
    fun s hs s' hs' hss j => ((hL.node n).moves (jumpY_levy (G := yearH) (y := ![3 / 4, 1 / 4]) (dc := dc) n) s hs s' hs' hss).2 j
      (by fin_cases j <;> norm_num [yearH])⟩, ?_⟩
  rw [(bill_open_iff hv _).2, (bill_open_iff hv _).2]
  decide

/-- **Witness with an owner who never works (PROVED).** The same shocks. The second
household owns all claims at the start and can't work. It consumes at every node. -/
theorem lasting_hours_owner_witness {dc : ℝ} (h0 : 0 ≤ dc) (h1 : dc < 1) :
    ∃ (m0 M c ch : ℝ) (z : Plan (IHist (Fin 4))) (a : Fin 2 → IHist (Fin 4) → ℝ)
      (C : IHist (Fin 4) → ℝ), 0 < m0 ∧ 0 < c ∧ ownS.e 1 = 0 ∧
      BillLoop (idleMarket ownS ((1 - 0) * (1 / 50))) ownS C (lhl (upTo 2 four)) Prod.snd fourG
        canonicalInstitutionalState (refill 100) (labP (upTo 2 four) fourP)
        (splitD ownS ![0, 1] dc 100 0 1 VotingRulesOnMenu.majorityRule (1 / 50))
        (1 / 100000) c z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ∀ n, 0 < (jumpY ownS ![0, 1] dc).lam n ∧
        ∀ j, 0 < consF (idleMarket ownS ((1 - 0) * (1 / 50))) ownS
          ((jumpY ownS ![0, 1] dc).full c) z a j n := by
  obtain ⟨m0, M, c, ch, h2, -, -, h5, hall⟩ := lasting_hours_loop.{0} (ownS_core h0 h1)
    ownS_means (u := 1 / 100000) (by norm_num) 2
  obtain ⟨z, a, hL, -, hB, hC, -⟩ := hall (Fin 4) (upTo 2 four) fourG canonicalInstitutionalState
    fourP 100 canonical_institutional_viability (canonical_tight.1.trans (Nat.le_add_right _ _))
    (four_lasting 2) fourP_law.1 fourP_law.2 (by rw [canonical_tight.2]; norm_num)
  exact ⟨m0, M, c, ch, z, a, _, h2, h5, by norm_num [ownS], hL, hB, hC, fun n =>
    ⟨jumpY_levy n, fun j => ((hL.node n).saves j).2⟩⟩

end Witness

end CompleteLoopHoursVoteLasting

#print axioms CompleteLoopHoursVoteLasting.billInf_full
#print axioms CompleteLoopHoursVoteLasting.bill_loop_of
#print axioms CompleteLoopHoursVoteLasting.bill_hours_loop
#print axioms CompleteLoopHoursVoteLasting.jump_book
#print axioms CompleteLoopHoursVoteLasting.lasting_hours_loop
#print axioms CompleteLoopHoursVoteLasting.again_succ
#print axioms CompleteLoopHoursVoteLasting.again_ihl
#print axioms CompleteLoopHoursVoteLasting.endless_jumps_NEGATIVE
#print axioms CompleteLoopHoursVoteLasting.jumpY_levy
#print axioms CompleteLoopHoursVoteLasting.lasting_hours_witness
#print axioms CompleteLoopHoursVoteLasting.lasting_hours_owner_witness
