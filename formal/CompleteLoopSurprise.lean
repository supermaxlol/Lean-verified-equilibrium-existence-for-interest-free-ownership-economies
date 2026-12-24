/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRepairReserve

/-!
# A shock nobody forecast

**Status: PROVED.**

Households plan on a list of shocks and their chances. So far every theorem
followed histories on that list. Here a bill comes that is on no list. Nobody
gave it a chance. This file gives the institution's side: how big a reserve
survives it, what it costs, and what no reserve can do.

**What is assumed.** Nobody can prove safety against anything at all, and this
file does not. Somebody has to choose a largest size of a surprise to be ready
for, which is the reserve `R`, and how much of output a levy may take. A
surprise above the reserve closes financing.

## Results

- `surprise_survived` (**PROVED**): a surprise of `v` units on a date with a planned
  bill `g` and no cut leaves financing open exactly when `g + v ≤ R`, whatever
  came before. The levy that pays it back is one administration and `g + v`.
- `surprise_affordable` (**PROVED**): that levy is within the bound on output that the
  reserve needs anyway.
- `many_survived` (**PROVED**): with a levy in between, any number of surprises is
  survived.
- `no_response` (**PROVED**): while the levy cannot respond, their sum counts. `N`
  surprises of up to `d` units need a reserve of `N d`.
- `surprise_reopens` (**PROVED**): a surprise of any size closes financing for one
  date at most, when the next date has no cut and its bill is within the reserve.
- `surprise_ledger` (**PROVED**): the surprise is its own term in the account of the
  levy.
- `surprise_restart` (**PROVED**): the state after a survived surprise is a start for
  all of `CompleteLoopRepairReserve`.

## Witness and NEGATIVE

- `surprise_witness`: the canonical institution in numbers.
- `every_rule_NEGATIVE`: every levy rule at all has, after every history, a surprise
  that closes financing.
- `beyond_reserve_NEGATIVE`: `R + 1` units do it. Under the tight levy, with no
  reserve, one unit does.

## Remaining gaps

- **What cannot be paid is not followed.** When a surprise is above the stock and
  the levy together, the rest stays unpaid here, and nobody bears it.
- **A surprise is a bill.** It does not destroy capital, claims or compute, and it
  does not change technology or patience.
- A surprise on the date of a cut does not save or lose anything more: the cut
  closes financing by itself.
- Households plan again after a surprise. That is in `CompleteLoopReplan`.
-/

namespace CompleteLoopSurprise

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairSurge CompleteLoopRepairReserve
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTight CompleteLoopVoteNode
  CrraGeneralSigma

/-! ## One date with a surprise -/

section OneDate

variable {St : Type*} {e : St → Disturbance} {g : St → ℕ} {x0 : InstitutionalState} {R : ℕ}

/-- **The institution after a surprise.** The planned shock `s` comes after the
history `h`. On the same date there is a bill of `v` units that is on nobody's
list. The levy was set before either was known. -/
def surprised (e : St → Disturbance) (g : St → ℕ) (x0 : InstitutionalState) (f : LevyRule St)
    (h : List St) (s : St) (v : ℕ) : InstitutionalState :=
  billStep x0 (billAt e g x0 f h) (billLevy e g x0 f h) (g s + v) (e s)

/-- With no surprise it is the planned state. -/
theorem surprised_zero (f : LevyRule St) (h : List St) (s : St) :
    surprised e g x0 f h s 0 = billAt e g x0 f (s :: h) := rfl

/-- After a surprise the institution is viable, and financing is open, exactly
when the stock holds the next date's administration. -/
theorem surprised_open_iff (hx0 : InstitutionalViability x0) (f : LevyRule St) (h : List St)
    (s : St) (v : ℕ) :
    (InstitutionalViability (surprised e g x0 f h s v) ↔
      FinancingOpen (surprised e g x0 f h s v)) ∧
    (FinancingOpen (surprised e g x0 f h s v) ↔
      adminCost (surprised e g x0 f h s v) ≤ (surprised e g x0 f h s v).budget) := by
  obtain ⟨h1, h2⟩ := repair_iff hx0 (sameCharter_bill (billAt_charter (e := e) (g := g) (f := f) h)
    (billLevy e g x0 f h) (g s + v)) (billLevy e g x0 f h - (g s + v)) (e s)
  refine ⟨h1.trans h2.symm, h2.trans ?_⟩
  show _ ↔ adminCost (riskStep _ _ _ _) ≤ (riskStep _ _ _ _).budget
  rw [adminCost_riskStep, budget_riskStep]
  unfold repairCost
  omega

theorem surprised_cost (hs : ∀ s, e s ≠ Disturbance.costSurge) (f : LevyRule St) (h : List St)
    (s : St) (v : ℕ) : adminCost (surprised e g x0 f h s v) = adminCost x0 := by
  unfold surprised
  rw [cost_bill, adminCost_disturbed, ite_eq_right (hs s), bill_cost hs]

/-- The stock after a surprise, under the levy that refills. -/
theorem surprised_stock (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0 + R)
    (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St) {s : St}
    (hc : e s ≠ Disturbance.budgetCut) (v : ℕ) :
    (surprised e g x0 (refill R) h s v).budget = adminCost x0 + R - (g s + v) := by
  have h0 := (reserve_ceiling (g := g) hx0 hb hs h).1
  have h1 : billLevy e g x0 (refill R) h
      = 2 * adminCost x0 + R - (billAt e g x0 (refill R) h).budget := by
    unfold billLevy; show 2 * adminCost _ + R - _ = _; rw [bill_cost hs]
  unfold surprised
  rw [budget_bill, ite_eq_right hc, adminCost_disturbed, ite_eq_right (hs s), bill_cost hs, h1]
  omega

/-- **How big a reserve survives a surprise (PROVED).** Take any history and any
planned shock that is not a cut. A surprise of `v` units leaves financing open
exactly when the planned bill and `v` are together at most the reserve. What came
before does not matter. The levy that pays it back is one administration and
both bills. -/
theorem surprise_survived (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St)
    {s : St} (hc : e s ≠ Disturbance.budgetCut) (v : ℕ) :
    (FinancingOpen (surprised e g x0 (refill R) h s v) ↔ g s + v ≤ R) ∧
    (g s + v ≤ R →
      refill R (s :: h) (surprised e g x0 (refill R) h s v) = adminCost x0 + (g s + v)) := by
  have h1 := surprised_stock (g := g) hx0 hb hs h hc v
  have h2 := surprised_cost (g := g) (x0 := x0) hs (refill R) h s v
  refine ⟨?_, fun hv => ?_⟩
  · rw [(surprised_open_iff hx0 _ _ _ _).2, h1, h2]; omega
  · show 2 * adminCost _ + R - _ = _
    rw [h1, h2]; omega

/-- **The levy that pays a surprise back can be afforded (PROVED).** The bound on
output that the reserve needs anyway, two administrations and `R` within `lbar`,
covers it. -/
theorem surprise_affordable (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St)
    {s : St} (hc : e s ≠ Disturbance.budgetCut) {v : ℕ} (hv : g s + v ≤ R) {u lbar : ℝ}
    (hu : 0 ≤ u) (hl : ((2 * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar) :
    (refill R (s :: h) (surprised e g x0 (refill R) h s v) : ℝ) * u ≤ lbar := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hl
  rw [(surprise_survived (g := g) hx0 ha hb hs h hc v).2 hv]
  exact_mod_cast (by omega : adminCost x0 + (g s + v) ≤ 2 * adminCost x0 + R)

/-- **The state after a surprise is a start (PROVED).** When the surprise is
survived, the institution is viable, keeps the charter, has the same cost, and
its stock is within the ceiling. So all of `CompleteLoopRepairReserve` can begin
again from it. -/
theorem surprise_restart (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St)
    {s : St} (hc : e s ≠ Disturbance.budgetCut) {v : ℕ} (hv : g s + v ≤ R) :
    InstitutionalViability (surprised e g x0 (refill R) h s v) ∧
      adminCost (surprised e g x0 (refill R) h s v) = adminCost x0 ∧
      (surprised e g x0 (refill R) h s v).budget
        ≤ adminCost (surprised e g x0 (refill R) h s v) + R := by
  have h1 := surprised_cost (g := g) (x0 := x0) hs (refill R) h s v
  refine ⟨(surprised_open_iff hx0 _ _ _ _).1.2
    ((surprise_survived (g := g) hx0 ha hb hs h hc v).1.2 hv), h1, ?_⟩
  rw [h1, surprised_stock (g := g) hx0 hb hs h hc v]; omega

/-- **The surprise is its own term in the ledger (PROVED).** The stock and the
levy are the planned bill, the surprise, administration, the stock after and what
a cut destroyed. The surprise is paid after the planned bill, in full when the
stock and the levy hold both. -/
theorem surprise_ledger (f : LevyRule St) (h : List St) (s : St) {v : ℕ}
    (hv : g s + v ≤ (billAt e g x0 f h).budget + billLevy e g x0 f h) :
    (billAt e g x0 f h).budget + billLevy e g x0 f h
      = g s + v + paidAdmin (afterBill (billAt e g x0 f h) (billLevy e g x0 f h) (g s + v))
          (billLevy e g x0 f h - (g s + v)) (e s)
        + (surprised e g x0 f h s v).budget
        + cutLoss (afterBill (billAt e g x0 f h) (billLevy e g x0 f h) (g s + v)) (e s) := by
  have h1 := bill_ledger x0 (billAt e g x0 f h) (billLevy e g x0 f h) (g s + v) (e s)
  have h2 : paidBill (billAt e g x0 f h) (billLevy e g x0 f h) (g s + v) = g s + v :=
    Nat.min_eq_left hv
  rw [h2] at h1
  exact h1

/-- **A surprise of any size closes financing for one date at most (PROVED)**, when
the next date has no cut and its bill is within the reserve. This holds for a
surprise far above the reserve too, and for one that falls on the date of a cut.
The next levy is at most two administrations and `R`. What the stock and the
levy could not pay of the surprise stays unpaid. -/
theorem surprise_reopens (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St)
    (s : St) (v : ℕ) {s' : St} (hc : e s' ≠ Disturbance.budgetCut) :
    refill R (s :: h) (surprised e g x0 (refill R) h s v) ≤ 2 * adminCost x0 + R ∧
    (FinancingOpen (billStep x0 (surprised e g x0 (refill R) h s v)
        (refill R (s :: h) (surprised e g x0 (refill R) h s v)) (g s') (e s')) ↔ g s' ≤ R) := by
  set y := surprised e g x0 (refill R) h s v with hy
  have h1 : adminCost y = adminCost x0 := surprised_cost hs (refill R) h s v
  have h2 : y.budget ≤ adminCost x0 + R := by
    have h0 := (reserve_ceiling (g := g) hx0 hb hs h).1
    have h3 : billLevy e g x0 (refill R) h
        = 2 * adminCost x0 + R - (billAt e g x0 (refill R) h).budget := by
      unfold billLevy; show 2 * adminCost _ + R - _ = _; rw [bill_cost hs]
    rw [hy]
    unfold surprised
    rw [budget_bill, adminCost_disturbed, ite_eq_right (hs s), bill_cost hs, h3]
    split_ifs <;> omega
  have h4 : refill R (s :: h) y = 2 * adminCost x0 + R - y.budget := by
    show 2 * adminCost y + R - _ = _; rw [h1]
  have h5 : SameCharter x0 y := sameCharter_step (sameCharter_bill (billAt_charter h) _ _) _ _
  refine ⟨by omega, ?_⟩
  unfold billStep
  rw [(repair_iff hx0 (sameCharter_bill h5 _ _) _ _).2]
  unfold repairCost
  rw [adminCost_disturbed, budget_disturbed, ite_eq_right (hs s'), ite_eq_right hc, h4]
  show 2 * adminCost y - (y.budget - _) ≤ _ ↔ _
  rw [h1]
  omega

/-- **NEGATIVE: every levy rule has a surprise that closes financing.** After any
history, whatever the rule sets and whatever is planned, a surprise of one unit
more than the stock and the levy does it. No reserve is safe against anything at
all. -/
theorem every_rule_NEGATIVE (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    (f : LevyRule St) (h : List St) (s : St) :
    ¬ FinancingOpen (surprised e g x0 f h s
      ((billAt e g x0 f h).budget + billLevy e g x0 f h + 1)) := by
  have h1 := adminCost_disturbed (billAt e g x0 f h) (e s)
  have h2 : adminCost x0 ≤ adminCost (billAt e g x0 f h) := by
    induction h with
    | nil => exact le_rfl
    | cons t h ih =>
      refine (ih ?_).trans ?_
      · exact adminCost_disturbed _ _
      · show _ ≤ adminCost (billStep _ _ _ _ _)
        rw [cost_bill, adminCost_disturbed]; split_ifs <;> omega
  rw [(surprised_open_iff hx0 _ _ _ _).2]
  unfold surprised
  rw [budget_bill, cost_bill, h1]
  split_ifs <;> omega

/-- **NEGATIVE: the first surprise beyond the reserve.** For each `R`, `R + 1` units
close financing after every history. Under the tight levy, where `R` is zero, one
unit does it. -/
theorem beyond_reserve_NEGATIVE (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St)
    {s : St} (hc : e s ≠ Disturbance.budgetCut) :
    ¬ FinancingOpen (surprised e g x0 (refill R) h s (R + 1)) := fun ho => by
  have := (surprise_survived (g := g) hx0 ha hb hs h hc (R + 1)).1.1 ho
  omega

end OneDate

/-! ## Many surprises -/

section Many

variable {St : Type*} {e : St → Disturbance} {g : St → ℕ} {x0 : InstitutionalState} {R : ℕ}

/-- **Surprises that come with a levy in between.** Each entry is a planned shock
and the surprise on its date, newest first. The levy is set again on every date,
from the stock that is left. -/
def withSurprises (e : St → Disturbance) (g : St → ℕ) (x0 : InstitutionalState) (R : ℕ) :
    List (St × ℕ) → InstitutionalState :=
  billAt (fun p => e p.1) (fun p => g p.1 + p.2) x0 (refill R)

/-- **With a levy in between, any number of surprises is survived (PROVED).** No
date has a cut, and on each date the planned bill and the surprise are together
at most the reserve. Then financing is open after every one of them. -/
theorem many_survived (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    (hb : x0.budget ≤ adminCost x0 + R) (hs : ∀ s, e s ≠ Disturbance.costSurge)
    (l : List (St × ℕ)) (hl : ∀ p ∈ l, e p.1 ≠ Disturbance.budgetCut ∧ g p.1 + p.2 ≤ R) :
    FinancingOpen (withSurprises e g x0 R l) := by
  cases l with
  | nil => exact viable_open hx0
  | cons p l =>
    obtain ⟨h1, h2⟩ := hl p (List.mem_cons_self ..)
    exact (reserve_buys (e := fun p : St × ℕ => e p.1) (g := fun p => g p.1 + p.2) hx0 ha hb
      (fun p => hs p.1) l h1).1.2 h2

/-- **When the levy cannot respond, their sum counts (PROVED).** The levy stays at
one administration while the surprises `l` come, one a date, on quiet dates. The
stock starts full. Financing is open to the end exactly when their sum is at most
the reserve. So `N` surprises of up to `d` units each need a reserve of `N d`. -/
theorem no_response (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    (hb : x0.budget = adminCost x0 + R) (l : List ℕ) :
    (billAt (fun _ : ℕ => Disturbance.none) id x0 (fun _ x => adminCost x) l).budget
        = adminCost x0 + R - l.sum ∧
      (FinancingOpen (billAt (fun _ : ℕ => Disturbance.none) id x0 (fun _ x => adminCost x) l) ↔
        l.sum ≤ R) := by
  have hc := bill_cost (e := fun _ : ℕ => Disturbance.none) (g := id) (x0 := x0)
    (fun _ => by decide) (fun _ x => adminCost x)
  have key : (billAt (fun _ : ℕ => Disturbance.none) id x0 (fun _ x => adminCost x) l).budget
        = adminCost x0 + R - l.sum := by
    induction l with
    | nil => simpa [billAt] using hb
    | cons v l ih =>
      have h1 := hc l
      show (billStep _ _ (adminCost (billAt (fun _ : ℕ => Disturbance.none) id x0
        (fun _ x => adminCost x) l)) v Disturbance.none).budget = _
      rw [budget_bill, ite_eq_right (show Disturbance.none ≠ Disturbance.budgetCut by decide),
        adminCost_disturbed,
        ite_eq_right (show Disturbance.none ≠ Disturbance.costSurge by decide), h1, ih,
        List.sum_cons]
      omega
  refine ⟨key, ?_⟩
  rw [(bill_open_iff hx0 _).2, hc, key]
  omega

end Many

/-! ## Witness -/

/-- **The canonical institution, in numbers.** One date's administration is 100
units and the reserve is 100. After a quiet date a surprise of 100 is survived and
the levy that repays it is 200. A surprise of 101 closes financing. Without a
reserve a surprise of one unit does. -/
theorem surprise_witness :
    FinancingOpen (surprised eP gP canonicalInstitutionalState (refill 100) [0] 0 100) ∧
    refill 100 [0, 0] (surprised eP gP canonicalInstitutionalState (refill 100) [0] 0 100) = 200 ∧
    ¬ FinancingOpen (surprised eP gP canonicalInstitutionalState (refill 100) [0] 0 101) ∧
    ¬ FinancingOpen (surprised eP gP canonicalInstitutionalState (refill 0) [0] 0 1) := by
  have hv := canonical_institutional_viability
  rw [(surprised_open_iff hv _ _ _ _).2, (surprised_open_iff hv _ _ _ _).2,
    (surprised_open_iff hv _ _ _ _).2]
  decide

end CompleteLoopSurprise

#print axioms CompleteLoopSurprise.surprised_zero
#print axioms CompleteLoopSurprise.surprised_open_iff
#print axioms CompleteLoopSurprise.surprised_cost
#print axioms CompleteLoopSurprise.surprised_stock
#print axioms CompleteLoopSurprise.surprise_survived
#print axioms CompleteLoopSurprise.surprise_affordable
#print axioms CompleteLoopSurprise.surprise_restart
#print axioms CompleteLoopSurprise.surprise_ledger
#print axioms CompleteLoopSurprise.surprise_reopens
#print axioms CompleteLoopSurprise.every_rule_NEGATIVE
#print axioms CompleteLoopSurprise.beyond_reserve_NEGATIVE
#print axioms CompleteLoopSurprise.many_survived
#print axioms CompleteLoopSurprise.no_response
#print axioms CompleteLoopSurprise.surprise_witness
