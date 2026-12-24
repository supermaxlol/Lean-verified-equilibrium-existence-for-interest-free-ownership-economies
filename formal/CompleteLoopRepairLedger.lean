/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRepairEquilibrium
import EndogenousFiscalAndLevySystem

/-!
# Where the levy goes

**Status: PROVED.**

The settlement link of `CompleteLoopRepairTree` books the whole levy as used
up at the node that pays it. The institution uses only what administration
costs. The rest stays in its budget, and a budget cut destroys what is there.
This file accounts for every unit.

A unit is one unit of administration. It is made at the node that pays the
levy, out of `w K` goods. The institution holds a stock of units and uses them
at the next date.

## Results

- `step_ledger` (**PROVED**): at every step, for every shock, whether the
  repair works or fails: the stock and the levy are administration paid, the
  stock carried on, and what a cut destroyed. Nothing else.
- `step_reserve` (**PROVED**): in goods, the stock is the reserve of Stage 1398
  (`EndogenousFiscalAndLevySystem`), a cut is its shock, and the repair works
  exactly when the reserve reaches its target. That stage takes its spending
  and its shock as given numbers. Here `step_ledger` supplies them, in whole
  units and for a failed repair too.
- `cut_to_tight` (**PROVED**): Stage 1398's rate cut, which returns a surplus,
  turns any levy that pays administration into a levy of one administration.
- `tight_stock` (**PROVED**): take `tightRule`, a levy of one administration
  while financing is open and two after a failure. For any costs, and any shocks
  other than a surge in costs, the stock is one administration while open and
  zero after a failure. So it never holds more than the next date needs, and
  administration is always paid in full.
- `tight_only` (**PROVED**): no other levy does this. A rule that leaves
  nothing over and stays open on quiet dates sets exactly the cost of a quiet
  date after every history.
- `split_goods_on` (**PROVED**): settlement at a node of any tree, with the
  levy split by use, each part at that node's price in goods.

## NEGATIVE

- `surplus_grows_NEGATIVE`: a levy that exceeds administration by `g` on quiet
  dates leaves a stock that grows by `g` a date, without bound.
  `levy_150_NEGATIVE` is the example: `100 + 50 k` after `k` quiet dates, for
  the flat levy of 150 and for the one that goes from 150 to 200. Then a cut
  destroys all of it.
- `flat_NEGATIVE`: no flat levy avoids both faults. Either the stock grows
  without bound, or the first cut closes financing for good. So the levy has
  to react.

## Remaining gaps

- **A surge in costs is left out of `tight_stock`.** The levy is set before the
  shock is known. One that covers a surge leaves a surplus on a quiet date.
- **What a cut destroys is a real loss.** It has its own term. Nobody gets it.
- **The first stock is given**, like the first capital.
- **The stock is held in units, not in goods.** When a unit costs a share of
  output its price moves. `split_goods_on` values a node's units, those brought
  in too, at the price of that node.
- **Compute capacity is free.** It is the same at every node, costs nothing
  and never wears out. Votes on investment, paid from the rent, are to close
  this.
-/

namespace CompleteLoopRepairLedger

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  CompleteLoopProduction CompleteLoopRationed CompleteLoopJoins CompleteLoopOneChain
  CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopRepairRisk CompleteLoopRepairTree

/-! ## One step -/

/-- **Administration paid** at a step: its cost, or all there is if that is less. -/
def paidAdmin (x : InstitutionalState) (f : ℕ) (d : Disturbance) : ℕ :=
  min (adminCost (disturbedState x d)) ((disturbedState x d).budget + f)

/-- **What the shock destroys**: the stock that was there before it and not after. -/
def cutLoss (x : InstitutionalState) (d : Disturbance) : ℕ :=
  x.budget - (disturbedState x d).budget

/-- Only a budget cut destroys anything, and it destroys the whole stock. -/
theorem cutLoss_eq (x : InstitutionalState) (d : Disturbance) :
    cutLoss x d = if d = Disturbance.budgetCut then x.budget else 0 := by
  cases d <;> simp [cutLoss, disturbedState]

theorem budget_disturbed (x : InstitutionalState) (d : Disturbance) :
    (disturbedState x d).budget = if d = Disturbance.budgetCut then 0 else x.budget := by
  cases d <;> simp [disturbedState]

/-- **Every unit is accounted for (PROVED)**, whether the repair works or
fails. The stock before and the levy are administration paid, the stock after,
and what the shock destroyed. -/
theorem step_ledger (x0 x : InstitutionalState) (f : ℕ) (d : Disturbance) :
    x.budget + f = paidAdmin x f d + (riskStep x0 x f d).budget + cutLoss x d := by
  have h : (disturbedState x d).budget ≤ x.budget := by
    rw [budget_disturbed]; split_ifs <;> omega
  rw [budget_riskStep]
  unfold paidAdmin cutLoss
  omega

/-- A repair that works pays administration in full. -/
theorem paid_of_covered {x : InstitutionalState} {f : ℕ} {d : Disturbance}
    (h : repairCost x d ≤ f) : paidAdmin x f d = adminCost (disturbedState x d) := by
  unfold repairCost at h
  unfold paidAdmin
  omega

/-! ## The step as the public budget of Stage 1398 -/

open EndogenousFiscalAndLevySystem in
/-- **The step as a public budget** in the sense of Stage 1398, in goods. The
base is `B`, output in the core. The rate is the levy's units times the share
`u` that a unit costs. Spending is the administration paid. The reserve is the
stock, its target is the next date's administration, and the shock is what is
destroyed. Everybody pays, and collecting is free. -/
noncomputable def stepBudget (x : InstitutionalState) (f : ℕ) (d : Disturbance) (u B : ℝ) :
    FiscalSystem where
  taxBase := B
  levyRate := f * u
  transfers := 0
  infrastructureSpending := 0
  publicUpkeep := paidAdmin x f d * (u * B)
  reserveStock := x.budget * (u * B)
  reserveTarget := adminCost (disturbedState x d) * (u * B)
  income1 := 0
  income2 := 0
  exemption := 0
  surchargeBase := 0
  surchargeRate := 0
  output := B
  spendingCapRate := 0
  complianceRate := 1
  collectionCostRate := 0
  shockSize := cutLoss x d * (u * B)
  baseErosionRate := 0
  minimumReserve := 0
  transferCommitment := 0

section Fiscal

open EndogenousFiscalAndLevySystem

/-- **The institution's budget moves as Stage 1398's reserve (PROVED).** The
stock after the step is the next reserve less the shock. It is never negative,
and the repair works exactly when it reaches the target. -/
theorem step_reserve (x0 x : InstitutionalState) (f : ℕ) (d : Disturbance) {u B : ℝ}
    (huB : 0 < u * B) :
    (riskStep x0 x f d).budget * (u * B)
        = reserveNext (stepBudget x f d u B) - (stepBudget x f d u B).shockSize ∧
      0 ≤ reserveNext (stepBudget x f d u B) - (stepBudget x f d u B).shockSize ∧
      (repairCost x d ≤ f ↔ (stepBudget x f d u B).reserveTarget
        ≤ reserveNext (stepBudget x f d u B) - (stepBudget x f d u B).shockSize) := by
  have h : (x.budget : ℝ) + f = paidAdmin x f d + (riskStep x0 x f d).budget + cutLoss x d := by
    exact_mod_cast step_ledger x0 x f d
  have h1 : (riskStep x0 x f d).budget * (u * B)
      = reserveNext (stepBudget x f d u B) - (stepBudget x f d u B).shockSize := by
    simp only [reserveNext, budgetBalance, budgetBalanceOf, netRevenue, netRevenueOf,
      totalSpending, spendingOf, stepBudget]
    linear_combination (-(u * B)) * h
  refine ⟨h1, ?_, ?_⟩
  · rw [← h1]; positivity
  · rw [← h1]
    show _ ↔ (adminCost (disturbedState x d) : ℝ) * (u * B) ≤ _
    rw [mul_le_mul_iff_left₀ huB, Nat.cast_le, budget_riskStep]
    unfold repairCost
    omega

/-- **Stage 1398's rate cut gives the tight levy (PROVED).** Take a step that
pays administration in full, under any levy. Cut the rate by the surplus over
the base. What is left raises exactly the administration paid, and it is the
rate of a levy of one administration. -/
theorem cut_to_tight {x : InstitutionalState} {f : ℕ} {d : Disturbance} {u B : ℝ} (hB : B ≠ 0)
    (hp : paidAdmin x f d = adminCost (disturbedState x d)) :
    levyRevenueOf ((stepBudget x f d u B).levyRate
        - (levyRevenue (stepBudget x f d u B) - totalSpending (stepBudget x f d u B)) / B) B
        = totalSpending (stepBudget x f d u B) ∧
      (stepBudget x f d u B).levyRate
        - (levyRevenue (stepBudget x f d u B) - totalSpending (stepBudget x f d u B)) / B
        = adminCost (disturbedState x d) * u := by
  have h := (endogenous_rate_adjustment (stepBudget x f d u B)).2.2.1
    (levyRevenue (stepBudget x f d u B) - totalSpending (stepBudget x f d u B)) hB
  have h1 : levyRevenueOf ((stepBudget x f d u B).levyRate
      - (levyRevenue (stepBudget x f d u B) - totalSpending (stepBudget x f d u B)) / B) B
      = totalSpending (stepBudget x f d u B) := h.trans (sub_sub_cancel _ _)
  refine ⟨h1, mul_right_cancel₀ hB (h1.trans ?_)⟩
  simp only [totalSpending, spendingOf, stepBudget, hp]
  ring

end Fiscal

/-! ## Levies that pile up, and levies that do not -/

section Rules

variable {St : Type*} {e : St → Disturbance} {x0 : InstitutionalState}

/-- **NEGATIVE: a levy above administration piles up.** When the levy is at
least `g` more than administration costs on quiet dates, `k` quiet dates in a
row add at least `k * g` to the stock. For `g > 0` no bound holds. -/
theorem surplus_grows_NEGATIVE {f : LevyRule St} {s : St} (hs : e s = Disturbance.none) {g : ℕ}
    (hlev : ∀ k, adminCost x0 + g ≤ levyAt e x0 f (List.replicate k s)) :
    (∀ k, x0.budget + k * g ≤ (stateAt e x0 f (List.replicate k s)).budget) ∧
      (0 < g → ∀ B, ∃ k, B < (stateAt e x0 f (List.replicate k s)).budget) := by
  have key : ∀ k, adminCost (stateAt e x0 f (List.replicate k s)) = adminCost x0 ∧
      x0.budget + k * g ≤ (stateAt e x0 f (List.replicate k s)).budget := by
    intro k
    induction k with
    | zero => exact ⟨rfl, by simp [stateAt]⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 := hlev k
      rw [List.replicate_succ]
      simp only [stateAt]
      rw [adminCost_riskStep, budget_riskStep, hs]
      refine ⟨h1, ?_⟩
      show _ ≤ (stateAt e x0 f (List.replicate k s)).budget + levyAt e x0 f (List.replicate k s)
        - adminCost (stateAt e x0 f (List.replicate k s))
      rw [h1, add_mul]
      omega
  refine ⟨fun k => (key k).2, fun hg B => ⟨B + 1, ?_⟩⟩
  have h1 := (key (B + 1)).2
  have h2 : (B + 1) * 1 ≤ (B + 1) * g := Nat.mul_le_mul_left _ hg
  omega

/-- **The tight levy**: one administration while financing is open, and two
after a failure. -/
abbrev tightRule (x0 : InstitutionalState) : LevyRule St :=
  raiseRule (adminCost x0) (2 * adminCost x0)

/-- **The tight levy leaves nothing over (PROVED).** Take any administrative
costs, a first stock of one administration, and any shocks other than a surge
in costs. Then after every history the stock is one administration when
financing is open and zero when it is closed. The next shock, whatever it is,
always leaves enough to pay administration in full, and after a failure it is
always covered. -/
theorem tight_stock (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0)
    (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St) :
    adminCost (stateAt e x0 (tightRule x0) h) = adminCost x0 ∧
    (FinancingOpen (stateAt e x0 (tightRule x0) h) →
      (stateAt e x0 (tightRule x0) h).budget = adminCost x0) ∧
    (¬ FinancingOpen (stateAt e x0 (tightRule x0) h) →
      (stateAt e x0 (tightRule x0) h).budget = 0) ∧
    ∀ s, paidAdmin (stateAt e x0 (tightRule x0) h)
        (levyAt e x0 (tightRule x0) h) (e s) = adminCost x0 ∧
      (¬ FinancingOpen (stateAt e x0 (tightRule x0) h) →
        repairCost (stateAt e x0 (tightRule x0) h) (e s)
          ≤ 2 * adminCost x0) := by
  set f : LevyRule St := tightRule x0
  have hlev : ∀ h, (FinancingOpen (stateAt e x0 f h) → f h (stateAt e x0 f h) = adminCost x0) ∧
      (¬ FinancingOpen (stateAt e x0 f h) → f h (stateAt e x0 f h) = 2 * adminCost x0) :=
    raise_levy hx0 _ _
  have hcost : ∀ x s, adminCost (disturbedState x (e s)) = adminCost x := fun x s => by
    rw [adminCost_disturbed, ite_eq_right (hs s)]
  have h0 : adminCost x0 ≤ x0.budget := hx0.2.1.2.2.2.2.2.2
  have key : adminCost (stateAt e x0 f h) = adminCost x0 ∧
      (FinancingOpen (stateAt e x0 f h) → (stateAt e x0 f h).budget = adminCost x0) ∧
      (¬ FinancingOpen (stateAt e x0 f h) → (stateAt e x0 f h).budget = 0) := by
    induction h with
    | nil => exact ⟨rfl, fun _ => le_antisymm hb h0, fun hc => absurd (viable_open hx0) hc⟩
    | cons s h ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have hA : adminCost (stateAt e x0 f (s :: h)) = adminCost x0 := by
        simp only [stateAt]; rw [adminCost_riskStep, hcost, i1]
      have hB : (stateAt e x0 f (s :: h)).budget
          = (disturbedState (stateAt e x0 f h) (e s)).budget + f h (stateAt e x0 f h)
            - adminCost x0 := by
        simp only [stateAt]; rw [budget_riskStep, hcost, i1]
      have hC := (viable_cons_iff (e := e) (f := f) hx0 h s).2
      unfold Covered repairCost at hC
      rw [hcost, i1] at hC
      rw [budget_disturbed] at hB hC
      refine ⟨hA, fun ho => ?_, fun hc => ?_⟩
      · have h1 := hC.1 ho
        rw [hB]
        by_cases hh : FinancingOpen (stateAt e x0 f h)
        · rw [(hlev h).1 hh, i2 hh] at h1 ⊢
          split_ifs at h1 ⊢ <;> omega
        · rw [(hlev h).2 hh, i3 hh] at h1 ⊢
          split_ifs <;> omega
      · have h1 := mt hC.2 hc
        rw [hB]
        by_cases hh : FinancingOpen (stateAt e x0 f h)
        · rw [(hlev h).1 hh, i2 hh] at h1 ⊢
          split_ifs at h1 ⊢ <;> omega
        · rw [(hlev h).2 hh, i3 hh] at h1
          split_ifs at h1 <;> omega
  refine ⟨key.1, key.2.1, key.2.2, fun s => ⟨?_, fun hc => ?_⟩⟩
  · unfold paidAdmin levyAt
    rw [hcost, key.1]
    by_cases hh : FinancingOpen (stateAt e x0 f h)
    · rw [(hlev h).1 hh]; omega
    · rw [(hlev h).2 hh]; omega
  · unfold repairCost
    rw [hcost, key.1]; omega

/-- **No other levy leaves nothing over (PROVED).** Take any rule under which
the stock never holds more than one administration, and financing is open after
every quiet date. After every history it sets exactly what a quiet date
costs. -/
theorem tight_only (hx0 : InstitutionalViability x0) {f : LevyRule St} {s : St}
    (hs : e s = Disturbance.none)
    (hstock : ∀ h, (stateAt e x0 f h).budget ≤ adminCost (stateAt e x0 f h))
    (hopen : ∀ h, FinancingOpen (stateAt e x0 f (s :: h))) (h : List St) :
    levyAt e x0 f h = repairCost (stateAt e x0 f h) Disturbance.none := by
  have h1 : repairCost (stateAt e x0 f h) (e s) ≤ f h (stateAt e x0 f h) :=
    (viable_cons_iff hx0 h s).2.1 (hopen h)
  have h2 := hstock (s :: h)
  have h3 := hstock h
  simp only [stateAt] at h2
  rw [adminCost_riskStep, budget_riskStep] at h2
  rw [hs] at h1 h2
  unfold levyAt repairCost at *
  simp only [disturbedState] at *
  omega

/-- **NEGATIVE: no flat levy avoids both faults.** With quiet dates and budget
cuts, either the stock grows without bound, or the first cut closes financing
for good, whatever shocks follow. -/
theorem flat_NEGATIVE (ha : 0 < adminCost x0) {q c : St} (hq : e q = Disturbance.none)
    (hc : e c = Disturbance.budgetCut) (hx0 : InstitutionalViability x0) (L : ℕ) :
    (∀ B, ∃ k, B < (stateAt e x0 (fun _ _ => L) (List.replicate k q)).budget) ∨
      ∀ h, ¬ FinancingOpen (stateAt e x0 (fun _ _ => L) (h ++ [c])) := by
  by_cases hL : adminCost x0 < L
  · exact .inl ((surplus_grows_NEGATIVE (f := fun _ _ => L) hq (g := L - adminCost x0)
      fun _ => by show _ ≤ L; omega).2 (by omega))
  · refine .inr fun h => ?_
    have key : (stateAt e x0 (fun _ _ => L) (h ++ [c])).budget = 0 ∧
        ¬ FinancingOpen (stateAt e x0 (fun _ _ => L) (h ++ [c])) := by
      have hge : ∀ h s, adminCost x0
          ≤ adminCost (disturbedState (stateAt e x0 (fun _ _ => L) h) (e s)) := fun h s => by
        have := adminCost_ge (e := e) (x0 := x0) (fun _ _ => L) (s :: h)
        simp only [stateAt] at this
        rwa [adminCost_riskStep] at this
      have hstep : ∀ h s, (disturbedState (stateAt e x0 (fun _ _ => L) h) (e s)).budget = 0 →
          (stateAt e x0 (fun _ _ => L) (s :: h)).budget = 0 ∧
            ¬ FinancingOpen (stateAt e x0 (fun _ _ => L) (s :: h)) := fun h s h0 => by
        have h1 := hge h s
        refine ⟨?_, fun ho => ?_⟩
        · simp only [stateAt]; rw [budget_riskStep, h0]; omega
        · have h2 : repairCost _ (e s) ≤ L := (viable_cons_iff hx0 h s).2.1 ho
          unfold repairCost at h2
          rw [h0] at h2
          omega
      induction h with
      | nil => exact hstep [] c (by rw [hc]; rfl)
      | cons s h ih =>
        refine hstep (h ++ [c]) s ?_
        rw [budget_disturbed, ih.1]; split_ifs <;> rfl
    exact key.2

end Rules

/-! ## Settlement with the levy split by use -/

section Split

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [DecidableEq J] {St Nd : Type*}
  {tr : CompleteLoopTree.Tree Nd} {hl : Nd → List St} {e : St → Disturbance}
  {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}

omit [DecidableEq J] [Fintype J] [Fintype κ] [Fintype I] in
/-- The levy in goods is its uses at the price the units were made at. -/
theorem levy_split (hf : Follows tr hl P) (w : ℝ) {m n : Nd} (hp : tr.par n = some m) :
    ∃ s, hl n = s :: hl m ∧
      (levyAt e x0 f (hl m) : ℝ) * w + (stateAt e x0 f (hl m)).budget * w
        = paidAdmin (stateAt e x0 f (hl m)) (levyAt e x0 f (hl m)) (e s) * w
          + (stateAt e x0 f (hl n)).budget * w
          + cutLoss (stateAt e x0 f (hl m)) (e s) * w := by
  obtain ⟨s, hs⟩ := hf.step n m hp
  refine ⟨s, hs, ?_⟩
  have h : ((stateAt e x0 f (hl m)).budget : ℝ) + levyAt e x0 f (hl m)
      = paidAdmin (stateAt e x0 f (hl m)) (levyAt e x0 f (hl m)) (e s)
        + (stateAt e x0 f (hl n)).budget + cutLoss (stateAt e x0 f (hl m)) (e s) := by
    rw [hs]
    exact_mod_cast step_ledger x0 (stateAt e x0 f (hl m)) (levyAt e x0 f (hl m)) (e s)
  linear_combination w * h

variable (tr hl e x0 f P) in
/-- **Settlement at `m` with the levy split by use**, when `n` comes next:
consumption, capital carried out, compute's running cost, administration paid
at `n`, the stock carried on to `n` and what the shock destroyed use up output,
the capital that is left and the stock brought in. The units are valued at
what a unit costs at `m`, where the levy is paid. -/
def SplitOn (E : Econ I κ J) (w : ℝ → ℝ) (ut : I → ℝ → ℝ) (S : Nd → ℝ) (a : I → Nd → ℝ)
    (m n : Nd) : Prop :=
  ∃ s, hl n = s :: hl m ∧
    ∑ j, cnsA (instOn tr hl e x0 f P E w ut) S j (a j) m + S m
        + uc E.P * (clearPC E.P (Kof (instOn tr hl e x0 f P E w ut) S m)).2
        + paidAdmin (stateAt e x0 f (hl m)) (levyAt e x0 f (hl m)) (e s)
            * w (Kof (instOn tr hl e x0 f P E w ut) S m)
        + (stateAt e x0 f (hl n)).budget * w (Kof (instOn tr hl e x0 f P E w ut) S m)
        + cutLoss (stateAt e x0 f (hl m)) (e s) * w (Kof (instOn tr hl e x0 f P E w ut) S m)
      = outR E.P (Kof (instOn tr hl e x0 f P E w ut) S m)
        + (1 - E.P.δ) * Kof (instOn tr hl e x0 f P E w ut) S m
        + (stateAt e x0 f (hl m)).budget * w (Kof (instOn tr hl e x0 f P E w ut) S m)

/-- **Settlement with the levy split by use (PROVED)**, at every node of a tree
of any size and whichever child comes next, for any levy rule and any feasible
plans that clear the market. -/
theorem split_goods_on (hf : Follows tr hl P) {E : Econ I κ J} (H : Tech E) {w : ℝ → ℝ}
    {ut : I → ℝ → ℝ} {S : Nd → ℝ} {a : I → Nd → ℝ}
    (h : Plans (instOn tr hl e x0 f P E w ut) S a) {m n : Nd} (hp : tr.par n = some m)
    (hK : 0 < Kof (instOn tr hl e x0 f P E w ut) S m) :
    SplitOn tr hl e x0 f P E w ut S a m n := by
  obtain ⟨s, hs, h1⟩ := levy_split (e := e) (x0 := x0) (f := f) hf
    (w (Kof (instOn tr hl e x0 f P E w ut) S m)) hp
  have h2 : ∑ j, cnsA (instOn tr hl e x0 f P E w ut) S j (a j) m + S m
      + levyAt e x0 f (hl m) * w (Kof (instOn tr hl e x0 f P E w ut) S m)
      + uc E.P * (clearPC E.P (Kof (instOn tr hl e x0 f P E w ut) S m)).2
    = outR E.P (Kof (instOn tr hl e x0 f P E w ut) S m)
      + (1 - E.P.δ) * Kof (instOn tr hl e x0 f P E w ut) S m :=
    plan_goods_core H.reg H.shares H.out H.ℓ_sum h m hK
  exact ⟨s, hs, by linarith⟩

end Split

/-! ## The canonical institution -/

/-- **NEGATIVE: the levies of 150.** The canonical institution uses 100 units
a date and starts with 100. Under the flat levy of 150, and under the one that
goes from 150 to 200 after a failure, the stock is `100 + 50 k` after `k` quiet
dates. The next cut destroys all of it. -/
theorem levy_150_NEGATIVE {St : Type*} {e : St → Disturbance} {q c : St}
    (hq : e q = Disturbance.none) (hc : e c = Disturbance.budgetCut) (hi : ℕ) (k : ℕ) :
    let x := stateAt e canonicalInstitutionalState (fun _ _ => 150) (List.replicate k q)
    let y := stateAt e canonicalInstitutionalState (raiseRule 150 hi) (List.replicate k q)
    x.budget = 100 + 50 * k ∧ y.budget = 100 + 50 * k ∧
      cutLoss x (e c) = 100 + 50 * k ∧ cutLoss y (e c) = 100 + 50 * k := by
  have hx : ∀ k, adminCost (stateAt e canonicalInstitutionalState (fun _ _ => 150)
        (List.replicate k q)) = 100 ∧
      (stateAt e canonicalInstitutionalState (fun _ _ => 150) (List.replicate k q)).budget
        = 100 + 50 * k := fun k => by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      rw [List.replicate_succ]
      simp only [stateAt]
      rw [adminCost_riskStep, budget_riskStep, hq]
      simp only [disturbedState]
      omega
  have hy : ∀ k, adminCost (stateAt e canonicalInstitutionalState (raiseRule 150 hi)
        (List.replicate k q)) = 100 ∧
      (stateAt e canonicalInstitutionalState (raiseRule 150 hi) (List.replicate k q)).budget
        = 100 + 50 * k := fun k => by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      have hr : raiseRule 150 hi (List.replicate k q)
          (stateAt e canonicalInstitutionalState (raiseRule 150 hi) (List.replicate k q)) = 150 :=
        ite_eq_right (by omega)
      rw [List.replicate_succ]
      simp only [stateAt]
      rw [adminCost_riskStep, budget_riskStep, hq, hr]
      simp only [disturbedState]
      omega
  refine ⟨(hx k).2, (hy k).2, ?_, ?_⟩
  · rw [cutLoss_eq, ite_eq_left hc]; exact (hx k).2
  · rw [cutLoss_eq, ite_eq_left hc]; exact (hy k).2

/-- **Witness of `tight_stock`.** The canonical institution starts with one
administration, 100 units. So the levy of 100, and 200 after a failure, leaves
nothing over. -/
theorem canonical_tight : canonicalInstitutionalState.budget ≤ adminCost canonicalInstitutionalState ∧
    adminCost canonicalInstitutionalState = 100 := ⟨le_rfl, rfl⟩

end CompleteLoopRepairLedger

#print axioms CompleteLoopRepairLedger.cutLoss_eq
#print axioms CompleteLoopRepairLedger.budget_disturbed
#print axioms CompleteLoopRepairLedger.step_ledger
#print axioms CompleteLoopRepairLedger.paid_of_covered
#print axioms CompleteLoopRepairLedger.step_reserve
#print axioms CompleteLoopRepairLedger.cut_to_tight
#print axioms CompleteLoopRepairLedger.surplus_grows_NEGATIVE
#print axioms CompleteLoopRepairLedger.tight_stock
#print axioms CompleteLoopRepairLedger.tight_only
#print axioms CompleteLoopRepairLedger.flat_NEGATIVE
#print axioms CompleteLoopRepairLedger.levy_split
#print axioms CompleteLoopRepairLedger.split_goods_on
#print axioms CompleteLoopRepairLedger.levy_150_NEGATIVE
#print axioms CompleteLoopRepairLedger.canonical_tight
