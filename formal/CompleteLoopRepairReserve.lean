/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRepairSurge

/-!
# Surges that pass, and what a reserve buys

**Status: PROVED.**

`CompleteLoopRepairSurge` covers surges in costs that last. Their number has to
be bounded, so they have no place on a tree with no last date. Here a surge
raises the cost of one date only. It is an extra bill on that date, and the
charter's cost is back at the next (`billStep`). The step is the old one after
the bill is paid. Stage 1862 is not changed, and with no bills it is the old path
(`billAt_zero`).

## The choice, and its price

The levy `refill R` brings the stock back to one administration and a reserve of
`R`. The reserve is a named use with a fixed ceiling. It does not pile up.

- `reserve_ceiling` (**PROVED**): the stock is never above one administration and
  `R`, and the levy never above two and `R`.
- `reserve_buys` (**PROVED**): a surge of `g` units leaves financing open exactly
  when `g ≤ R`, whatever came before. The next levy is one administration and `g`.
- `reserve_costs` (**PROVED**): a cut after a quiet date destroys one
  administration and `R`, closes financing, and the next levy is two
  administrations and `R`. So a unit more of reserve covers surges of a unit
  more, and costs a unit more at a cut, twice: once lost, once raised again.
- `reserve_covers` (**PROVED**): when `R` covers every extra bill, only a cut closes
  financing, and never twice in a row.

## The economy

- `bill_ledger`, `bill_chain` (**PROVED**): every unit of the levy is accounted for,
  the extra bill too, and goods balance with each use named.
- `votes_reserve` (**PROVED**): existence with votes on every finite tree of shocks.
- `infinite_reserve` (**PROVED**): the accounts with no last date, for any plans that
  keep them. The number of surges has no bound there.

## Witness and NEGATIVE

- `reserve_choice`, `reserve_witness`, `infinite_reserve_witness`: yearly numbers,
  where a surge doubles a date's cost.
- `small_reserve_NEGATIVE`: an extra bill above the reserve closes financing after
  every history. With no reserve one unit does it.

## Remaining gaps

- **No reserve saves financing from a cut**, since a cut destroys the reserve
  itself. That is the old model's cut, which takes the whole stock.
- **The sizes of the extra bills are known and bounded by `R`.** A bill that
  nobody expected is in `CompleteLoopSurprise` and `CompleteLoopReplan`.
- **Surges that last and a reserve together** are only covered by the rule in
  `CompleteLoopRepairSurge`, without extra bills.
- **There is no equilibrium with no last date here.** `infinite_reserve` asks for
  plans that keep the accounts, not for best ones.
- **The reserve is a rule, not a vote.** The theorems hold for each `R`, so a vote
  on it can be added.
- A cut and an extra bill do not come on the same date.
- The other limits are those of `CompleteLoopVoteTight`.
-/

namespace CompleteLoopRepairReserve

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopRepairSurge
  CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode
  CrraGeneralSigma

universe w'

/-! ## One date with an extra bill -/

/-- What the extra bill of `g` leaves of the stock, when the levy of `f` is used
for it first. -/
def afterBill (x : InstitutionalState) (f g : ℕ) : InstitutionalState :=
  { x with budget := x.budget - (g - f) }

/-- **One date with an extra bill.** The bill `g` is for this date only. It is
paid from the levy, and from the stock if the levy is less. What is left goes
through the old step. The charter's costs do not change. -/
def billStep (x0 x : InstitutionalState) (f g : ℕ) (d : Disturbance) : InstitutionalState :=
  riskStep x0 (afterBill x f g) (f - g) d

/-- **The extra bill paid**: all of it, or all there is if that is less. -/
def paidBill (x : InstitutionalState) (f g : ℕ) : ℕ := min g (x.budget + f)

/-- With no extra bill it is the old step. -/
theorem billStep_zero (x0 x : InstitutionalState) (f : ℕ) (d : Disturbance) :
    billStep x0 x f 0 d = riskStep x0 x f d := by
  unfold billStep afterBill
  rw [Nat.zero_sub, Nat.sub_zero, Nat.sub_zero]

theorem sameCharter_bill {x0 x : InstitutionalState} (h : SameCharter x0 x) (f g : ℕ) :
    SameCharter x0 (afterBill x f g) := by
  obtain ⟨t, gv, i, v, o, sa, st, F, b, cv, ca, cp, cm, rfl⟩ := h
  exact ⟨t, gv, i, v, o, sa, st, F, _, cv, ca, cp, cm, rfl⟩

/-- **Every unit is accounted for, the extra bill too (PROVED).** -/
theorem bill_ledger (x0 x : InstitutionalState) (f g : ℕ) (d : Disturbance) :
    x.budget + f = paidBill x f g + paidAdmin (afterBill x f g) (f - g) d
      + (billStep x0 x f g d).budget + cutLoss (afterBill x f g) d := by
  have h := step_ledger x0 (afterBill x f g) (f - g) d
  have h1 : (afterBill x f g).budget = x.budget - (g - f) := rfl
  unfold billStep paidBill
  rw [h1] at h
  omega

theorem cost_bill (x0 x : InstitutionalState) (f g : ℕ) (d : Disturbance) :
    adminCost (billStep x0 x f g d) = adminCost (disturbedState x d) := by
  unfold billStep
  rw [adminCost_riskStep, adminCost_disturbed, adminCost_disturbed]
  rfl

theorem budget_bill (x0 x : InstitutionalState) (f g : ℕ) (d : Disturbance) :
    (billStep x0 x f g d).budget
      = (if d = Disturbance.budgetCut then 0 else x.budget - (g - f)) + (f - g)
        - adminCost (disturbedState x d) := by
  unfold billStep
  rw [budget_riskStep, budget_disturbed, adminCost_disturbed, adminCost_disturbed]
  rfl

/-! ## The state on histories -/

section Histories

variable {St : Type*} (e : St → Disturbance) (g : St → ℕ) (x0 : InstitutionalState)
  (f : LevyRule St)

/-- **The institution on the tree of histories, when shock `s` also brings an
extra bill of `g s`.** -/
def billAt : List St → InstitutionalState
  | [] => x0
  | s :: h => billStep x0 (billAt h) (f h (billAt h)) (g s) (e s)

/-- The levy set at a history. -/
def billLevy (h : List St) : ℕ := f h (billAt e g x0 f h)

variable {e g x0 f}

/-- With no extra bills it is the old path. -/
theorem billAt_zero (h : List St) : billAt e (fun _ => 0) x0 f h = stateAt e x0 f h := by
  induction h with
  | nil => rfl
  | cons s h ih => simp only [billAt, stateAt]; rw [ih, billStep_zero]

theorem billAt_charter (h : List St) : SameCharter x0 (billAt e g x0 f h) := by
  induction h with
  | nil => exact sameCharter_refl x0
  | cons s h ih => exact sameCharter_step (sameCharter_bill ih _ _) _ _

/-- The institution is viable, and financing is open, exactly when the stock
holds the next date's administration. -/
theorem bill_open_iff (hx0 : InstitutionalViability x0) (h : List St) :
    (InstitutionalViability (billAt e g x0 f h) ↔ FinancingOpen (billAt e g x0 f h)) ∧
    (FinancingOpen (billAt e g x0 f h) ↔
      adminCost (billAt e g x0 f h) ≤ (billAt e g x0 f h).budget) := by
  cases h with
  | nil => exact ⟨iff_of_true hx0 (viable_open hx0),
      iff_of_true (viable_open hx0) hx0.2.1.2.2.2.2.2.2⟩
  | cons s h =>
    obtain ⟨h1, h2⟩ := repair_iff hx0 (sameCharter_bill (billAt_charter (e := e) (g := g) (f := f) h)
      (f h (billAt e g x0 f h)) (g s)) (f h (billAt e g x0 f h) - g s) (e s)
    refine ⟨h1.trans h2.symm, h2.trans ?_⟩
    show _ ↔ adminCost (riskStep _ _ _ _) ≤ (riskStep _ _ _ _).budget
    rw [adminCost_riskStep, budget_riskStep]
    unfold repairCost
    omega

end Histories

/-! ## The reserve -/

section Reserve

variable {St : Type*} {e : St → Disturbance} {g : St → ℕ} {x0 : InstitutionalState} {R : ℕ}

theorem bill_cost (hs : ∀ s, e s ≠ Disturbance.costSurge) (f : LevyRule St) (h : List St) :
    adminCost (billAt e g x0 f h) = adminCost x0 := by
  induction h with
  | nil => rfl
  | cons s h ih =>
    show adminCost (billStep _ _ _ _ _) = _
    rw [cost_bill, adminCost_disturbed, ite_eq_right (hs s), ih]

/-- What the refilling levy sets and leaves, whatever comes next. -/
theorem reserve_step (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St) (s : St) :
    billLevy e g x0 (refill R) h
        = 2 * adminCost x0 + R - (billAt e g x0 (refill R) h).budget ∧
      (billAt e g x0 (refill R) (s :: h)).budget
        = (if e s = Disturbance.budgetCut then 0 else (billAt e g x0 (refill R) h).budget
            - (g s - billLevy e g x0 (refill R) h))
          + (billLevy e g x0 (refill R) h - g s) - adminCost x0 := by
  have h1 := bill_cost (g := g) (x0 := x0) hs (refill R) h
  refine ⟨by unfold billLevy; show 2 * adminCost _ + R - _ = _; rw [h1], ?_⟩
  show (billStep _ _ _ _ _).budget = _
  rw [budget_bill, adminCost_disturbed, ite_eq_right (hs s), h1]
  rfl

/-- **The stock has a ceiling (PROVED).** After every history it is at most one
administration and the reserve `R`. So it does not pile up, whatever the shocks
and the extra bills. -/
theorem reserve_ceiling (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0 + R)
    (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St) :
    (billAt e g x0 (refill R) h).budget ≤ adminCost x0 + R ∧
      billLevy e g x0 (refill R) h ≤ 2 * adminCost x0 + R ∧
      (FinancingOpen (billAt e g x0 (refill R) h) →
        adminCost x0 ≤ (billAt e g x0 (refill R) h).budget ∧
          billLevy e g x0 (refill R) h ≤ adminCost x0 + R) := by
  have key : (billAt e g x0 (refill R) h).budget ≤ adminCost x0 + R := by
    induction h with
    | nil => exact hb
    | cons s h ih =>
      obtain ⟨h1, h2⟩ := reserve_step (g := g) (x0 := x0) (R := R) hs h s
      rw [h2]; split_ifs <;> omega
  have h1 : billLevy e g x0 (refill R) h
      = 2 * adminCost x0 + R - (billAt e g x0 (refill R) h).budget := by
    unfold billLevy; show 2 * adminCost _ + R - _ = _; rw [bill_cost hs]
  refine ⟨key, by omega, fun ho => ?_⟩
  have h2 := (bill_open_iff hx0 h).2.1 ho
  rw [bill_cost hs] at h2
  exact ⟨h2, by omega⟩

/-- **What a reserve buys (PROVED).** Take any shock that is not a cut. It
leaves financing open exactly when its extra bill is at most the reserve. This
does not depend on what came before. The next levy pays the bill back: it is one
administration and the bill. -/
theorem reserve_buys (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St)
    {s : St} (hc : e s ≠ Disturbance.budgetCut) :
    (FinancingOpen (billAt e g x0 (refill R) (s :: h)) ↔ g s ≤ R) ∧
      (g s ≤ R → (billAt e g x0 (refill R) (s :: h)).budget = adminCost x0 + R - g s ∧
        billLevy e g x0 (refill R) (s :: h) = adminCost x0 + g s) := by
  have h0 := (reserve_ceiling (g := g) hx0 hb hs h).1
  obtain ⟨h1, h2⟩ := reserve_step (g := g) (x0 := x0) (R := R) hs h s
  rw [ite_eq_right hc] at h2
  refine ⟨?_, fun hg => ?_⟩
  · rw [(bill_open_iff hx0 _).2, bill_cost hs, h2]; omega
  · have h3 : (billAt e g x0 (refill R) (s :: h)).budget = adminCost x0 + R - g s := by
      rw [h2]; omega
    refine ⟨h3, ?_⟩
    have h4 : billLevy e g x0 (refill R) (s :: h)
        = 2 * adminCost x0 + R - (billAt e g x0 (refill R) (s :: h)).budget := by
      unfold billLevy; show 2 * adminCost _ + R - _ = _; rw [bill_cost hs]
    rw [h4, h3]; omega

/-- **What a reserve costs (PROVED).** A cut destroys all of the stock. When the
last date was quiet that is one administration and the reserve. Financing
closes, and the next levy has to raise two administrations and the reserve. Each
unit of reserve adds one unit to the loss and one to that levy. -/
theorem reserve_costs (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St)
    {q c : St} (hq : e q = Disturbance.none) (hq0 : g q = 0) (hc : e c = Disturbance.budgetCut)
    (hc0 : g c = 0) :
    cutLoss (billAt e g x0 (refill R) (q :: h)) (e c) = adminCost x0 + R ∧
      ¬ FinancingOpen (billAt e g x0 (refill R) (c :: q :: h)) ∧
      billLevy e g x0 (refill R) (c :: q :: h) = 2 * adminCost x0 + R := by
  obtain ⟨-, h1⟩ := reserve_buys (g := g) hx0 ha hb hs h (s := q) (by rw [hq]; decide)
  obtain ⟨h2, h3⟩ := h1 (by rw [hq0]; exact Nat.zero_le _)
  rw [hq0] at h2 h3
  obtain ⟨-, h4⟩ := reserve_step (g := g) (x0 := x0) (R := R) hs (q :: h) c
  rw [ite_eq_left hc, h3, hc0] at h4
  have h5 : (billAt e g x0 (refill R) (c :: q :: h)).budget = 0 := by rw [h4]; omega
  refine ⟨by rw [cutLoss_eq, ite_eq_left hc, h2]; omega, ?_, ?_⟩
  · rw [(bill_open_iff hx0 _).2, bill_cost hs, h5]; omega
  · unfold billLevy; show 2 * adminCost _ + R - _ = _; rw [bill_cost hs, h5, Nat.sub_zero]

/-- **With a reserve for every bill, only a cut closes financing, and never
twice in a row (PROVED).** Administration and the extra bills are always paid
in full. -/
theorem reserve_covers (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0 + R)
    (hs : ∀ s, e s ≠ Disturbance.costSurge) (hg : ∀ s, g s ≤ R)
    (hc : ∀ s, e s = Disturbance.budgetCut → g s = 0) (h : List St) (s : St) :
    (e s ≠ Disturbance.budgetCut → FinancingOpen (billAt e g x0 (refill R) (s :: h))) ∧
    (¬ FinancingOpen (billAt e g x0 (refill R) h) →
      FinancingOpen (billAt e g x0 (refill R) (s :: h))) ∧
    paidBill (billAt e g x0 (refill R) h) (billLevy e g x0 (refill R) h) (g s) = g s ∧
    paidAdmin (afterBill (billAt e g x0 (refill R) h) (billLevy e g x0 (refill R) h) (g s))
      (billLevy e g x0 (refill R) h - g s) (e s) = adminCost x0 := by
  -- after a failure the stock is at most the reserve
  have hlow : ∀ h, ¬ FinancingOpen (billAt e g x0 (refill R) h) →
      (billAt e g x0 (refill R) h).budget ≤ R := fun h => by
    induction h with
    | nil => exact fun ho => absurd (viable_open hx0) ho
    | cons s h ih =>
      intro ho
      have h0 := (reserve_ceiling (g := g) hx0 hb hs h).1
      obtain ⟨h1, h2⟩ := reserve_step (g := g) (x0 := x0) (R := R) hs h s
      rw [(bill_open_iff hx0 _).2, bill_cost hs] at ho
      have := hg s
      by_cases h3 : e s = Disturbance.budgetCut
      · have := hc s h3
        rw [ite_eq_left h3] at h2
        by_cases hh : FinancingOpen (billAt e g x0 (refill R) h)
        · have := ((reserve_ceiling (g := g) hx0 hb hs h).2.2 hh).1
          omega
        · have := ih hh
          omega
      · rw [ite_eq_right h3] at h2; omega
  have h0 := (reserve_ceiling (g := g) hx0 hb hs h).1
  obtain ⟨h1, h2⟩ := reserve_step (g := g) (x0 := x0) (R := R) hs h s
  have h3 := hg s
  refine ⟨fun h4 => ?_, fun h4 => ?_, ?_, ?_⟩
  · rw [ite_eq_right h4] at h2
    rw [(bill_open_iff hx0 _).2, bill_cost hs, h2]; omega
  · have h5 := hlow h h4
    rw [(bill_open_iff hx0 _).2, bill_cost hs, h2]
    split_ifs with h6
    · have := hc s h6; omega
    · omega
  · unfold paidBill; omega
  · unfold paidAdmin
    rw [adminCost_disturbed, ite_eq_right (hs s), budget_disturbed]
    show min (adminCost (billAt e g x0 (refill R) h))
      ((if e s = Disturbance.budgetCut then 0 else
        (billAt e g x0 (refill R) h).budget - (g s - _)) + _) = _
    rw [bill_cost hs]
    split_ifs with h6
    · have := hc s h6; omega
    · omega

/-- **NEGATIVE: too small a reserve.** If some extra bill is above the reserve,
that shock closes financing after every history. With no reserve a bill of one
unit does it. -/
theorem small_reserve_NEGATIVE (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hs : ∀ s, e s ≠ Disturbance.costSurge) {s : St}
    (hc : e s ≠ Disturbance.budgetCut) (hg : R < g s) (h : List St) :
    ¬ FinancingOpen (billAt e g x0 (refill R) (s :: h)) := fun ho =>
  absurd ((reserve_buys (g := g) hx0 ha hb hs h hc).1.1 ho) (not_le.2 hg)

end Reserve

/-! ## The voting economy with extra bills -/

section Economy

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {St : Type*}

open Classical in
/-- **The voting economy when shocks bring extra bills.** The levy is what the
rule sets on the path with bills, and a failed repair closes financing. -/
noncomputable def billOn (tr : CompleteLoopTree.Tree Nd) (hl : Nd → List St)
    (e : St → Disturbance) (g : St → ℕ) (x0 : InstitutionalState) (f : LevyRule St)
    (P : List St → St → ℝ) (D : VData I κ J) (u : ℝ) (cl : Nd → ℝ) : VTree Nd I κ J where
  toVData := D
  tr := tr
  lam := fun n => billLevy e g x0 f (hl n) * u
  kap := fun n => if FinancingOpen (billAt e g x0 f (hl n)) then 1 else 0
  pr := fun n => histProb P (hl n)
  cl := cl

/-- **The event at a node, with the extra bill.** -/
def BillEvent (tr : CompleteLoopTree.Tree Nd) (hl : Nd → List St) (e : St → Disturbance)
    (g : St → ℕ) (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ) (n : Nd) :
    Prop :=
  (tr.par n = none → billAt e g x0 f (hl n) = x0) ∧
  ∀ m, tr.par n = some m → ∃ s, hl n = s :: hl m ∧
    0 < P (hl m) s ∧ histProb P (hl n) = P (hl m) s * histProb P (hl m) ∧
    billAt e g x0 f (hl n)
      = billStep x0 (billAt e g x0 f (hl m)) (billLevy e g x0 f (hl m)) (g s) (e s)

/-- **The institution at a node.** Its links hold exactly where financing is
open. Where it is closed the institution is not viable, claims are only what
does not wear out, and so is capital. -/
def BillInst (hl : Nd → List St) (e : St → Disturbance) (g : St → ℕ) (x0 : InstitutionalState)
    (f : LevyRule St) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) : Prop :=
  (FinancingOpen (billAt e g x0 f (hl n)) ↔ InstAt x0 (billAt e g x0 f (hl n))) ∧
  (¬ FinancingOpen (billAt e g x0 f (hl n)) →
    ¬ InstitutionalViability (billAt e g x0 f (hl n)) ∧
    (∀ j, a j n ≤ (1 - V.P.δ) * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n) ∧
    z n 0 ≤ (1 - V.P.δ) * kN V plain z n)

/-- **Settlement at `m` with every use of output named, the extra bill too**,
when `n` comes next. The uses are what households use, capital carried out,
investment in capacity, compute's running cost, the extra bill, administration,
the stock carried on with its reserve, and what a cut destroys. -/
def BillSplit (hl : Nd → List St) (e : St → Disturbance) (g : St → ℕ) (x0 : InstitutionalState)
    (f : LevyRule St) (u : ℝ) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (m n : Nd) :
    Prop :=
  ∃ s, hl n = s :: hl m ∧
    ∑ j, eats V z a j m + z m 0 + iN V plain z m
        + V.prod.uc * min (V.prod.D (kN V plain z m)) (cap V z m)
        + paidBill (billAt e g x0 f (hl m)) (billLevy e g x0 f (hl m)) (g s) * (u * yN V plain z m)
        + paidAdmin (afterBill (billAt e g x0 f (hl m)) (billLevy e g x0 f (hl m)) (g s))
            (billLevy e g x0 f (hl m) - g s) (e s) * (u * yN V plain z m)
        + (billAt e g x0 f (hl n)).budget * (u * yN V plain z m)
        + cutLoss (afterBill (billAt e g x0 f (hl m)) (billLevy e g x0 f (hl m)) (g s)) (e s)
            * (u * yN V plain z m)
      = yN V plain z m + (1 - V.P.δ) * kN V plain z m
        + (billAt e g x0 f (hl m)).budget * (u * yN V plain z m)

variable {tr : CompleteLoopTree.Tree Nd} {hl : Nd → List St} {e : St → Disturbance} {g : St → ℕ}
  {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ} {D : VData I κ J} {u : ℝ}
  {cl : Nd → ℝ} {z : Plan Nd} {a : I → Nd → ℝ}

/-- **The institution and the settlement at every node (PROVED)**, on any tree
of histories, for any levy rule and any extra bills. -/
theorem bill_chain (hf : Follows tr hl P) (hx0 : InstitutionalViability x0)
    (h : Kept (billOn tr hl e g x0 f P D u cl) z a)
    (hn : ∀ n, NodeLinks (billOn tr hl e g x0 f P D u cl) z a n) :
    (∀ n, BillEvent tr hl e g x0 f P n ∧
      BillInst hl e g x0 f (billOn tr hl e g x0 f P D u cl) z a n) ∧
    ∀ m n, tr.par n = some m → BillSplit hl e g x0 f u (billOn tr hl e g x0 f P D u cl) z a m n := by
  refine ⟨fun n => ⟨⟨fun h0 => by rw [hf.root n h0]; rfl, fun m hm => ?_⟩, ?_, fun hc => ?_⟩,
    fun m n hp => ?_⟩
  · obtain ⟨s, hs⟩ := hf.step n m hm
    have hr := hf.reach n
    rw [hs] at hr
    exact ⟨s, hs, hr.1, by rw [hs]; rfl, by rw [hs]; rfl⟩
  · refine ⟨fun ho => ?_, fun hi => hi.2.2.1⟩
    have hv := (bill_open_iff (e := e) (g := g) (f := f) hx0 (hl n)).1.2 ho
    refine ⟨hv.1, ⟨?_, hv.2.1.2.2.2.2.1⟩, ho, hv, viable_subset_kernel hv⟩
    obtain ⟨t', gv, i, v, o, sa, st, F, b, cv, ca, cp, cm, hx⟩ :=
      billAt_charter (e := e) (g := g) (x0 := x0) (f := f) (hl n)
    rw [hx]
  · have h0 : (billOn tr hl e g x0 f P D u cl).kap n = 0 := ite_eq_right hc
    have h1 := fun j => (h.limits j n).2 h0
    refine ⟨fun hv => hc ((bill_open_iff hx0 _).1.1 hv), h1, ?_⟩
    rw [h.clear n, ← (hn n).owned.2, mul_sum]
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
    have h2 := (hn m).goods
    have h3 : (billOn tr hl e g x0 f P D u cl).lam m = billLevy e g x0 f (hl m) * u := rfl
    rw [h3, mul_assoc] at h2
    linear_combination h2 - (u * yN (billOn tr hl e g x0 f P D u cl) plain z m) * h1

end Economy

/-! ## Votes with a reserve -/

section Votes

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **What is asked of the shocks**: no surge that lasts, no extra bill above the
reserve `R`, and none on the date of a cut. A surge that passes is an extra bill
of one administration. -/
structure Passing {St : Type*} (e : St → Disturbance) (g : St → ℕ) (R : ℕ) : Prop where
  no_lasting : ∀ s, e s ≠ Disturbance.costSurge
  small : ∀ s, g s ≤ R
  cut : ∀ s, e s = Disturbance.budgetCut → g s = 0

section Last

variable {St : Type*} {e : St → Disturbance} {g : St → ℕ} {x0 : InstitutionalState}
  {f : LevyRule St} {T : ℕ}

theorem bill_lastFree : ∀ h : List St, h.length ≤ T →
    billAt e g x0 (lastFree T f) h = billAt e g x0 f h
  | [], _ => rfl
  | s :: h, hl => by
      have hl' : h.length < T := hl
      have e1 : ∀ x, lastFree T f h x = f h x := fun x => ite_eq_left hl'
      simp only [billAt]
      rw [e1, bill_lastFree h hl'.le]

theorem billLevy_lastFree {h : List St} (hl : h.length < T) :
    billLevy e g x0 (lastFree T f) h = billLevy e g x0 f h := by
  unfold billLevy
  rw [bill_lastFree h hl.le]
  exact ite_eq_left hl

theorem billLevy_last {h : List St} (hl : h.length = T) :
    billLevy e g x0 (lastFree T f) h = 0 := ite_eq_right (by omega)

end Last

/-- The voting economy with extra bills and a reserve, and no levy at the last
date. -/
noncomputable abbrev reserveV {St : Type*} (e : St → Disturbance) (g : St → ℕ)
    (x0 : InstitutionalState) (P : List St → St → ℝ) (T R : ℕ) (D : VData I κ J) (u c : ℝ) :
    VTree (RHist P T) I κ J :=
  billOn (reachTree P T) (fun n => nodeList n.1) e g x0 (lastFree T (refill R)) P D u fun _ => c

/-- **The chain with votes, extra bills and a reserve.** -/
structure ReserveVotes {St : Type*} (e : St → Disturbance) (g : St → ℕ) (x0 : InstitutionalState)
    (P : List St → St → ℝ) (T R : ℕ) [Fintype (RHist P T)] (D : VData I κ J) (u c : ℝ)
    (z : Plan (RHist P T)) (a : I → RHist P T → ℝ) : Prop where
  /-- Best plans against the risk, claims that add up, and no ballot beaten. -/
  eq : VoteEq (reserveV e g x0 P T R D u c) plain z a
  /-- The economy's links, the event and the institution at every node. -/
  chain : ∀ n, VoteAt (reserveV e g x0 P T R D u c) z a n ∧
    BillEvent (reachTree P T) (fun n => nodeList n.1) e g x0 (lastFree T (refill R)) P n ∧
    BillInst (fun n : RHist P T => nodeList n.1) e g x0 (lastFree T (refill R))
      (reserveV e g x0 P T R D u c) z a n
  /-- The stock is at most one administration and the reserve. -/
  stock : ∀ n : RHist P T,
    (billAt e g x0 (lastFree T (refill R)) (nodeList n.1)).budget ≤ adminCost x0 + R
  /-- Only a cut closes financing, and never twice in a row. -/
  closed : ∀ m n s, (reachTree P T).par n = some m → nodeList n.1 = s :: nodeList m.1 →
    ¬ FinancingOpen (billAt e g x0 (lastFree T (refill R)) (nodeList n.1)) →
      e s = Disturbance.budgetCut ∧
        FinancingOpen (billAt e g x0 (lastFree T (refill R)) (nodeList m.1))
  /-- Settlement with every use named, whichever comes next. -/
  split : ∀ m n, (reachTree P T).par n = some m →
    BillSplit (fun n : RHist P T => nodeList n.1) e g x0 (lastFree T (refill R)) u
      (reserveV e g x0 P T R D u c) z a m n
  /-- Every node has a next one or settles as a last date. -/
  last : ∀ m, (∃ n, (reachTree P T).par n = some m) ∨ LastAt (reserveV e g x0 P T R D u c) z a m

section Tree

variable {St : Type*} [Fintype St] {e : St → Disturbance} {g : St → ℕ} {x0 : InstitutionalState}
  {P : List St → St → ℝ} {T R : ℕ} [Fintype (RHist P T)] {D : VData I κ J} {u lbar c : ℝ}

omit [Fintype St] [Fintype (RHist P T)] in
/-- **Two nodes in a row are never both closed (PROVED)**, and only a cut closes
one. -/
theorem reserve_run (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0 + R)
    (hS : Passing e g R) {m n : RHist P T} {s : St} (hs : nodeList n.1 = s :: nodeList m.1)
    (hc : ¬ FinancingOpen (billAt e g x0 (lastFree T (refill R)) (nodeList n.1))) :
    e s = Disturbance.budgetCut ∧
      FinancingOpen (billAt e g x0 (lastFree T (refill R)) (nodeList m.1)) := by
  rw [bill_lastFree _ (len_le n), hs] at hc
  rw [bill_lastFree _ (len_le m)]
  obtain ⟨g1, g2, -, -⟩ := reserve_covers (g := g) hx0 hb hS.no_lasting hS.small hS.cut
    (nodeList m.1) s
  exact ⟨by_contra fun h5 => hc (g1 h5), by_contra fun h5 => hc (g2 h5)⟩

/-- **The tree with a reserve meets the conditions on a tree (PROVED)**, with at
most one closure in a row. -/
theorem reserve_tree [DecidableEq (RHist P T)] (b : VoteBase D lbar) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0 + R) (hS : Passing e g R)
    (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hl : ((2 * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar) :
    TreeOK (reserveV e g x0 P T R D u c).tr (reserveV e g x0 P T R D u c).lam
      (reserveV e g x0 P T R D u c).kap (reserveV e g x0 P T R D u c).pr lbar 1 := by
  have hw := reach_weights (T := T) hP0 hP1 (E := houses (full D) D.x0 (reachTree P T)
    (fun _ => 1) fun n => nodeProb P n.1) rfl b.reg.β_pos fun j n => rfl
  exact
    { lam_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) hu
      lam_le := fun n => by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hl
        have h5 : billLevy e g x0 (lastFree T (refill R)) (nodeList n.1)
            ≤ 2 * adminCost x0 + R := by
          rcases (len_le n).lt_or_eq with hlt | heq
          · rw [billLevy_lastFree hlt]
            exact (reserve_ceiling hx0 hb hS.no_lasting _).2.1
          · rw [billLevy_last heq]; exact Nat.zero_le _
        exact_mod_cast h5
      open_or := fun n => by
        by_cases h5 : FinancingOpen (billAt e g x0 (lastFree T (refill R)) (nodeList n.1))
        · exact .inr (ite_eq_left h5)
        · exact .inl (ite_eq_right h5)
      rows := fun n => by
        rw [row_eq]
        split_ifs with h5
        · exact Nat.zero_le _
        unfold rowBefore
        rcases hp : (reserveV e g x0 P T R D u c).tr.par n with _ | m
        · exact le_rfl
        obtain ⟨s, hs⟩ := reach_follows.step n m hp
        have hc : ¬ FinancingOpen (billAt e g x0 (lastFree T (refill R)) (nodeList n.1)) :=
          fun ho => h5 (ite_eq_left ho)
        have h6 := (reserve_run hx0 hb hS hs hc).2
        show row _ _ m + 1 ≤ 1
        rw [row_eq, ite_eq_left (show (reserveV e g x0 P T R D u c).kap m = 1 from ite_eq_left h6)]
      pr_pos := hw.p_pos
      pr_sum := hw.p_children }

/-- **From an equilibrium in the band to all its accounts (PROVED).** -/
theorem reserve_of_eq {M ch : ℝ} {ψ : RHist P T → ℝ} (hσ : ∀ j, 1 < D.σ j) (hβ : ∀ j, 0 < D.P.β j)
    (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0 + R) (hS : Passing e g R)
    (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hV : VHypT (reserveV e g x0 P T R D u c) lbar M ch ψ) {z : Plan (RHist P T)}
    {a : I → RHist P T → ℝ} (hv : VoteEq (reserveV e g x0 P T R D u c) plain z a)
    (hr : ∀ n, CompleteLoopVoteTree.Inner (reserveV e g x0 P T R D u c) n →
      ψ n ≤ z n 0 ∧ z n 0 ≤ M) : ReserveVotes e g x0 P T R D u c z a := by
  have hat := fun n => vote_at hV hv hr n
  obtain ⟨e1, e2⟩ := bill_chain reach_follows hx0 (kept_of_vote hv) fun n => (voteAt_iff.1 (hat n)).1
  refine ⟨hv, fun n => ⟨hat n, e1 n⟩, fun n => ?_, fun m n s _ hs hc => reserve_run hx0 hb hS hs hc,
    e2, fun m => ?_⟩
  · rw [bill_lastFree _ (len_le n)]
    exact (reserve_ceiling hx0 hb hS.no_lasting _).1
  · by_cases hm : ∃ n, (reachTree P T).par n = some m
    · exact .inl hm
    · refine .inr (vote_last hσ (fun j n => mul_pos (pow_pos (hβ j) _)
        ((histProb_pos_iff hP0 _).2 n.2)) hv (hat m) (fun n hn => hm ⟨n, hn⟩) ?_)
      have hT : (nodeList m.1).length = T := by
        refine le_antisymm (len_le m) (not_lt.1 fun hlt => hm ?_)
        obtain ⟨s, -, h5⟩ : ∃ s ∈ univ, 0 < P (nodeList m.1) s :=
          exists_lt_of_sum_lt (by rw [sum_const_zero, hP1]; exact one_pos)
        obtain ⟨n, hn⟩ := node_exists (P := P) (T := T) (s :: nodeList m.1) ⟨h5, m.2⟩ hlt
        exact ⟨n, par_of_cons hn⟩
      show (billLevy e g x0 (lastFree T (refill R)) (nodeList m.1) : ℝ) * u = 0
      rw [billLevy_last hT, Nat.cast_zero, zero_mul]

end Tree

/-- **Votes with a reserve on every finite tree of shocks (PROVED).** Take the
conditions of `VoteBase`. Shocks may cut the budget and may bring extra bills of
up to `R` units, surges that pass included. The levy refills the stock to one
administration and `R`. Two administrations and `R` cost at most `lbar` of
output. Then one floor and one top for capital and one floor for capacity serve
every law, every such `R` and every length. On each tree there is an equilibrium
with votes, only cuts close financing, never twice in a row, and goods balance
with every use named. -/
theorem votes_reserve [Nonempty I] {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar)
    (hu : 0 ≤ u) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (g : St → ℕ) (x0 : InstitutionalState)
        (P : List St → St → ℝ) (T R : ℕ) [Fintype (RHist P T)] [DecidableEq (RHist P T)],
        InstitutionalViability x0 → x0.budget ≤ adminCost x0 + R → Passing e g R →
        (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) →
        ((2 * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar →
        ∃ z a, ReserveVotes e g x0 P T R D u c z a ∧
          ∀ n, (∃ k, (reachTree P T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M := by
  obtain ⟨m0, M, c, ch, h1, h2, h3, h4, h⟩ := votes_on_every_tree.{w'} b 1
  refine ⟨m0, M, c, h1, h2, h3, h4, fun St _ e g x0 P T R _ _ hx0 hb hS hP0 hP1 hl => ?_⟩
  obtain ⟨hV, z, a, hv, -, hr⟩ := h _ (reserveV e g x0 P T R D u c) rfl rfl
    (reserve_tree b hu hx0 hb hS hP0 hP1 hl)
  exact ⟨z, a, reserve_of_eq b.σ_gt_one b.reg.β_pos hx0 hb hS hP0 hP1 hV hv hr, hr⟩

/-! ## No last date -/

/-- **The accounts with a reserve and no last date (PROVED).** Every shock may
follow every history. Take any plans that keep the accounts, with capital and
capacity above zero and a floor of capacity that the rent can keep. Then at
every node the economy's links, the event and the institution's links hold, the
stock has its ceiling, only a cut closes financing and never twice in a row, and
output is used up by named uses whichever shock comes next. -/
theorem infinite_reserve {St : Type*} {e : St → Disturbance} {g : St → ℕ}
    {x0 : InstitutionalState} {P : List St → St → ℝ} {R : ℕ} {D : VData I κ J} {u lbar : ℝ}
    {cl : IHist St → ℝ} {z : Plan (IHist St)} {a : I → IHist St → ℝ} (b : VoteBase D lbar)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0 + R)
    (hS : Passing e g R) (hP : ∀ h s, 0 < P h s)
    (hl : ((2 * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar)
    (h : Kept (billOn (itree St) ihl e g x0 (refill R) P D u cl) z a)
    (hK : ∀ n, 0 < kN (billOn (itree St) ihl e g x0 (refill R) P D u cl) plain z n)
    (hC : ∀ n, 0 < cap (billOn (itree St) ihl e g x0 (refill R) P D u cl) z n)
    (hf : ∀ n, baseN (billOn (itree St) ihl e g x0 (refill R) P D u cl) z n
      ≤ topN (billOn (itree St) ihl e g x0 (refill R) P D u cl) plain z n) :
    (∀ n, NodeLinks (billOn (itree St) ihl e g x0 (refill R) P D u cl) z a n ∧
      BillEvent (itree St) ihl e g x0 (refill R) P n ∧
      BillInst ihl e g x0 (refill R) (billOn (itree St) ihl e g x0 (refill R) P D u cl) z a n) ∧
    (∀ h, (billAt e g x0 (refill R) h).budget ≤ adminCost x0 + R) ∧
    (∀ h s, ¬ FinancingOpen (billAt e g x0 (refill R) (s :: h)) →
      e s = Disturbance.budgetCut ∧ FinancingOpen (billAt e g x0 (refill R) h)) ∧
    ∀ n s, BillSplit ihl e g x0 (refill R) u (billOn (itree St) ihl e g x0 (refill R) P D u cl)
      z a n (CompleteLoopTreeRangeInfinite.ich n s) := by
  have hlam : ∀ n : IHist St, (billLevy e g x0 (refill R) (ihl n) : ℝ) * u ≤ lbar := fun n => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hl
    exact_mod_cast (reserve_ceiling hx0 hb hS.no_lasting (ihl n)).2.1
  have hn := node_links b (fun n => mul_nonneg (Nat.cast_nonneg _) hu) hlam h hK hC fun n _ => hf n
  obtain ⟨h1, h2⟩ := bill_chain (infinite_follows hP) hx0 h hn
  refine ⟨fun n => ⟨hn n, h1 n⟩, fun h => (reserve_ceiling hx0 hb hS.no_lasting h).1,
    fun h s hc => ?_, fun n s => h2 n _ (CompleteLoopTreeRangeInfinite.ipar_ich n s)⟩
  obtain ⟨g1, g2, -, -⟩ := reserve_covers (g := g) hx0 hb hS.no_lasting hS.small hS.cut h s
  exact ⟨by_contra fun h5 => hc (g1 h5), by_contra fun h5 => hc (g2 h5)⟩

end Votes

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopVoteTreeWitness

/-- A quiet date, a budget cut, and a surge that passes. -/
def eP : Fin 3 → Disturbance := ![.none, .budgetCut, .none]

/-- The surge that passes doubles that date's cost, which is 100 units. -/
def gP : Fin 3 → ℕ := ![0, 0, 100]

/-- The three have chances `3/4`, `1/8` and `1/8` after every history. -/
noncomputable def pP (_ : List (Fin 3)) : Fin 3 → ℝ := ![3 / 4, 1 / 8, 1 / 8]

theorem pP_law : (∀ h s, 0 < pP h s) ∧ ∀ h, ∑ s, pP h s = 1 :=
  ⟨fun _ s => by fin_cases s <;> norm_num [pP], fun _ => by
    rw [Fin.sum_univ_three]; norm_num [pP]⟩

theorem eP_passing : Passing eP gP 100 :=
  ⟨by decide, by decide, by decide⟩

/-- **The choice, in numbers.** With a reserve of 100 the surge leaves financing
open, and without one it closes it. After a quiet date a cut destroys 200 with
the reserve and 100 without. The levy that follows is 300 with it and 200
without. -/
theorem reserve_choice :
    FinancingOpen (billAt eP gP canonicalInstitutionalState (refill 100) [2, 0]) ∧
    ¬ FinancingOpen (billAt eP gP canonicalInstitutionalState (refill 0) [2, 0]) ∧
    cutLoss (billAt eP gP canonicalInstitutionalState (refill 100) [0]) (eP 1) = 200 ∧
    cutLoss (billAt eP gP canonicalInstitutionalState (refill 0) [0]) (eP 1) = 100 ∧
    billLevy eP gP canonicalInstitutionalState (refill 100) [1, 0] = 300 ∧
    billLevy eP gP canonicalInstitutionalState (refill 0) [1, 0] = 200 := by
  have hv := canonical_institutional_viability
  rw [(bill_open_iff hv _).2, (bill_open_iff hv _).2]
  decide

/-- **Witness (PROVED).** Yearly numbers, votes by claims, cuts, surges that
pass, and a reserve of one administration. The levy is between two thirds of a
percent and 2% of output. On trees of every length there is an equilibrium with
every use of output named. -/
theorem reserve_witness :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ yearD.P.K0 ∧ yearD.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (T : ℕ) [Fintype (RHist pP T)] [DecidableEq (RHist pP T)], ∃ z a,
        ReserveVotes eP gP canonicalInstitutionalState pP T 100 yearD (1 / 15000) c z a ∧
        ∀ n, (∃ k, (reachTree pP T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M := by
  obtain ⟨m0, M, c, h1, h2, h3, h4, h⟩ := votes_reserve yearD_base (u := 1 / 15000) (by norm_num)
  exact ⟨m0, M, c, h1, h2, h3, h4, fun T _ _ => h (Fin 3) eP gP canonicalInstitutionalState pP T 100
    canonical_institutional_viability (canonical_tight.1.trans (Nat.le_add_right _ _)) eP_passing
    (fun h s => (pP_law.1 h s).le) pP_law.2 (by rw [canonical_tight.2]; norm_num)⟩

/-- **Witness with no last date (PROVED).** The conditions of `infinite_reserve`
can be met, with the plans of `CompleteLoopVoteNode.wear_kept`. These are not an
equilibrium. -/
theorem infinite_reserve_witness :
    ∀ n, NodeLinks (billOn (itree (Fin 3)) ihl eP gP canonicalInstitutionalState (refill 100) pP
        yearD (1 / 15000) wearC) wearZ wearA n ∧
      BillEvent (itree (Fin 3)) ihl eP gP canonicalInstitutionalState (refill 100) pP n ∧
      BillInst ihl eP gP canonicalInstitutionalState (refill 100)
        (billOn (itree (Fin 3)) ihl eP gP canonicalInstitutionalState (refill 100) pP
          yearD (1 / 15000) wearC) wearZ wearA n := by
  have hv := canonical_institutional_viability
  have hb : canonicalInstitutionalState.budget ≤ adminCost canonicalInstitutionalState + 100 :=
    canonical_tight.1.trans (Nat.le_add_right _ _)
  classical
  obtain ⟨h1, h2, h3, h4⟩ := wear_kept (St := Fin 3)
    (lam := fun n => billLevy eP gP canonicalInstitutionalState (refill 100) (ihl n) * (1 / 15000))
    (kap := (billOn (itree (Fin 3)) ihl eP gP canonicalInstitutionalState (refill 100) pP
          yearD (1 / 15000) wearC).kap)
    (pr := fun n => histProb pP (ihl n)) fun n => by
      have h1 := (reserve_ceiling (g := gP) hv hb eP_passing.no_lasting (ihl n)).2.1
      rw [canonical_tight.2] at h1
      have h2 : (billLevy eP gP canonicalInstitutionalState (refill 100) (ihl n) : ℝ) ≤ 300 := by
        exact_mod_cast h1
      linarith
  exact (infinite_reserve yearD_base (by norm_num) hv hb eP_passing pP_law.1
    (by rw [canonical_tight.2]; norm_num) h1 h2 h3 h4).1

end Witness

end CompleteLoopRepairReserve

#print axioms CompleteLoopRepairReserve.billStep_zero
#print axioms CompleteLoopRepairReserve.sameCharter_bill
#print axioms CompleteLoopRepairReserve.bill_ledger
#print axioms CompleteLoopRepairReserve.cost_bill
#print axioms CompleteLoopRepairReserve.budget_bill
#print axioms CompleteLoopRepairReserve.billAt_zero
#print axioms CompleteLoopRepairReserve.billAt_charter
#print axioms CompleteLoopRepairReserve.bill_open_iff
#print axioms CompleteLoopRepairReserve.bill_cost
#print axioms CompleteLoopRepairReserve.reserve_step
#print axioms CompleteLoopRepairReserve.reserve_ceiling
#print axioms CompleteLoopRepairReserve.reserve_buys
#print axioms CompleteLoopRepairReserve.reserve_costs
#print axioms CompleteLoopRepairReserve.reserve_covers
#print axioms CompleteLoopRepairReserve.small_reserve_NEGATIVE
#print axioms CompleteLoopRepairReserve.bill_chain
#print axioms CompleteLoopRepairReserve.bill_lastFree
#print axioms CompleteLoopRepairReserve.billLevy_lastFree
#print axioms CompleteLoopRepairReserve.billLevy_last
#print axioms CompleteLoopRepairReserve.reserve_run
#print axioms CompleteLoopRepairReserve.reserve_tree
#print axioms CompleteLoopRepairReserve.reserve_of_eq
#print axioms CompleteLoopRepairReserve.votes_reserve
#print axioms CompleteLoopRepairReserve.infinite_reserve
#print axioms CompleteLoopRepairReserve.pP_law
#print axioms CompleteLoopRepairReserve.eP_passing
#print axioms CompleteLoopRepairReserve.reserve_choice
#print axioms CompleteLoopRepairReserve.reserve_witness
#print axioms CompleteLoopRepairReserve.infinite_reserve_witness
