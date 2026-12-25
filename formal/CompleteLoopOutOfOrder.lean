/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopAmendForever
import CompleteLoopWitness
import InstitutionStaysIn

/-!
# The complete loop from an institution that is out of order

**Status: PROVED.**

`CompleteLoopVoteTreeJoin.complete_no_last_date` starts with an institution in order. Here
the institution starts out of order: `y` in place of `x0`, where `x0` is an institution in
order that the repairs lead back to. The repair is paid from a levy on output with a cap.
Until the institution is in order nobody can add to claims.

## PROVED

- `in_order_iff`: when `y` has the charter of `x0`, the institution is in order after a date
  exactly when that date's levy covers the cost. It does not matter how far out of order `y` is.
- `survives_iff`: with shocks that take no money and raise no cost, **which starts survive.** Let the
  cap on the levy be `L` and the cost of administration `A`. Some levy rule under
  the cap brings the institution in order from some date on for good if and only if `A < L`,
  or `L = A` and the stock at the start is at least `A`. Nothing else about the start counts.
- `capped_in_order`: how long it takes. With `A < L` the rule that levies what is missing, up to the
  cap, has the institution in order after `T + 1` dates when
  `2 A ≤ stock + L + T (L - A)`.
- `start_out_of_order`: the complete loop with no last date from such a start. There is a vote
  equilibrium in a band above zero, with every use of the levy named at every node. No
  household adds to its claims while the institution is out of order. After `T + 1` dates it
  is in order for good.
- `refound_first`: an institution whose powers are captured. Its charter is changed
  before the first date (`refound`): the charter comes from `x0`, and the money, the costs and the disorder stay
  as they are. Then the loop runs as above.
- `voters_refound`: the households see to that themselves. Compare the economy after the change
  with any economy that keeps the captured charter, where financing stays shut. If the
  households that fail the condition on patience are not decisive, keeping the charter does
  not carry. If the others are decisive, the change carries.
- `out_of_order_witness`: yearly numbers. One office holds every power, no money, no facility and
  the evidence is spoiled. The levy may take 1.5% of output. The institution is in order
  from the third date on, and all households want the change.

## NEGATIVE

- `low_cap_NEGATIVE`: with the cap at or below the cost, and less than two administrations
  within reach, no levy rule under the cap ever brings the institution in order, whatever
  the shocks.
- `captured_NEGATIVE`: when one office holds every power, no run of actions and shocks of any
  length brings the institution in order. So the change of charter has to come first.

## Limits

- `start_out_of_order` leaves out shocks that take the stock or raise the cost, because under a cap
  below two administrations such shocks can come again and again. `repair_first` allows any
  shocks, for a levy rule whose failures come at most `k` in a row.
- The change of charter is one act before the first date and costs nothing. Who may
  carry it out is a question about law. Here it is voted on.
- That financing is shut while a charter is captured is an assumption of the model: new
  claims wait until the institution is in order.
- The comparison of `voters_refound` is with any allocation under the captured charter that
  exists. That one exists with no last date is not claimed.
- The limits of `complete_no_last_date` and `shut_never_carries` hold here.
-/

namespace CompleteLoopOutOfOrder

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopNodeRange CompleteLoopAmendForever CompleteLoopWitness CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (ich ipar_ich IChance)
open CompleteLoopAmendValue (PowTop)

universe u

/-! ## The institution from another start -/

section Path

variable {St : Type*} (e : St → Disturbance) (x0 y : InstitutionalState) (f : LevyRule St)

/-- **The institution along a history when it starts at `y`** and repairs lead back to the
charter and offices of `x0`. -/
def startAt : List St → InstitutionalState
  | [] => y
  | s :: h => riskStep x0 (startAt h) (f h (startAt h)) (e s)

/-- From `x0` itself this is the path of the base. -/
theorem startAt_self (h : List St) : startAt e x0 x0 f h = stateAt e x0 f h := by
  induction h with
  | nil => rfl
  | cons s h ih => show riskStep _ _ _ _ = riskStep _ _ _ _; rw [ih]

variable {e x0 y f}

theorem startAt_charter (hy : SameCharter x0 y) (h : List St) : SameCharter x0 (startAt e x0 y f h) := by
  induction h with
  | nil => exact hy
  | cons s h ih => exact sameCharter_step ih _ _

/-- **In order exactly when the levy covers the cost (PROVED).** Then financing is open, and
otherwise it is shut. -/
theorem in_order_iff (hx0 : InstitutionalViability x0) (hy : SameCharter x0 y) (h : List St) (s : St) :
    (InstitutionalViability (startAt e x0 y f (s :: h)) ↔
      repairCost (startAt e x0 y f h) (e s) ≤ f h (startAt e x0 y f h)) ∧
    (FinancingOpen (startAt e x0 y f (s :: h)) ↔
      repairCost (startAt e x0 y f h) (e s) ≤ f h (startAt e x0 y f h)) :=
  repair_iff hx0 (startAt_charter hy h) _ _

/-- **NEGATIVE: a cap too low (PROVED).** The cap is at most the cost of administration, and
the stock and the cap together are less than two administrations. No levy rule under the cap
ever brings the institution in order, whatever the shocks. -/
theorem low_cap_NEGATIVE (hx0 : InstitutionalViability x0) (hy : SameCharter x0 y) {L : ℕ}
    (hf : ∀ h x, f h x ≤ L) (hL : L ≤ adminCost y) (hb : y.budget + L < 2 * adminCost y)
    (h : List St) (s : St) : ¬ InstitutionalViability (startAt e x0 y f (s :: h)) := by
  have key : L ≤ adminCost (startAt e x0 y f h) ∧
      (startAt e x0 y f h).budget + L < 2 * adminCost (startAt e x0 y f h) := by
    induction h with
    | nil => exact ⟨hL, hb⟩
    | cons s h ih =>
      obtain ⟨i1, i2⟩ := ih
      have h1 := hf h (startAt e x0 y f h)
      simp only [startAt]
      rw [adminCost_riskStep, budget_riskStep, adminCost_disturbed, budget_disturbed]
      split_ifs <;> omega
  rw [(in_order_iff hx0 hy h s).1]
  have h1 := hf h (startAt e x0 y f h)
  unfold repairCost
  rw [adminCost_disturbed, budget_disturbed]
  split_ifs <;> omega

/-- **The levy that makes up what is missing, up to a cap.** -/
def capped (L : ℕ) : LevyRule St := fun _ x => min L (2 * adminCost x - x.budget)

/-- Along shocks that take no money and raise no cost the cost stays, and the stock grows by what the
cap leaves over the cost until the next levy covers the bill. -/
theorem capped_stock (hs : ∀ s, e s ≠ Disturbance.budgetCut ∧ e s ≠ Disturbance.costSurge) {L : ℕ}
    (hL : adminCost y ≤ L) (h : List St) :
    adminCost (startAt e x0 y (capped L) h) = adminCost y ∧
      (2 * adminCost y ≤ (startAt e x0 y (capped L) h).budget + L ∨
        y.budget + h.length * (L - adminCost y) ≤ (startAt e x0 y (capped L) h).budget) := by
  induction h with
  | nil => exact ⟨rfl, .inr (by simp [startAt])⟩
  | cons s h ih =>
    obtain ⟨i1, i2⟩ := ih
    simp only [startAt]
    rw [adminCost_riskStep, budget_riskStep, adminCost_disturbed, budget_disturbed,
      ite_eq_right (hs s).1, ite_eq_right (hs s).2, i1, List.length_cons,
      Nat.succ_mul h.length (L - adminCost y),
      show capped L h (startAt e x0 y (capped L) h) = min L (2 * adminCost y
        - (startAt e x0 y (capped L) h).budget) by unfold capped at i1 ⊢; rw [i1]]
    refine ⟨rfl, ?_⟩
    generalize h.length * (L - adminCost y) = w at i2 ⊢
    omega

/-- **How long the repair takes (PROVED).** With `T` dates to save, `T + 1` dates are enough, and
the institution then stays in order. -/
theorem capped_in_order (hx0 : InstitutionalViability x0) (hy : SameCharter x0 y)
    (hs : ∀ s, e s ≠ Disturbance.budgetCut ∧ e s ≠ Disturbance.costSurge) {L T : ℕ}
    (hL : adminCost y ≤ L) (hT : 2 * adminCost y ≤ y.budget + L + T * (L - adminCost y))
    {h : List St} (hh : T < h.length) : InstitutionalViability (startAt e x0 y (capped L) h) := by
  rcases h with _ | ⟨s, h⟩
  · exact absurd hh (Nat.not_lt_zero _)
  · rw [List.length_cons, Nat.lt_succ_iff] at hh
    obtain ⟨i1, i2⟩ := capped_stock (x0 := x0) hs hL h
    have h1 := Nat.mul_le_mul_right (L - adminCost y) hh
    rw [(in_order_iff hx0 hy h s).1]
    unfold repairCost
    rw [adminCost_disturbed, budget_disturbed, ite_eq_right (hs s).1, ite_eq_right (hs s).2]
    show _ ≤ min L _
    rw [i1]
    generalize h.length * (L - adminCost y) = w at i2 h1
    generalize T * (L - adminCost y) = w' at hT h1
    omega

/-- **Which starts survive (PROVED).** Shocks take no money and raise no cost. Some levy rule
under the cap `L` has the institution in order from some date on for good exactly when the cap
is above the cost of administration, or equal to it with a full stock at the start. -/
theorem survives_iff [Nonempty St] (hx0 : InstitutionalViability x0) (hy : SameCharter x0 y)
    (hs : ∀ s, e s ≠ Disturbance.budgetCut ∧ e s ≠ Disturbance.costSurge) (L : ℕ) :
    (∃ g : LevyRule St, (∀ h x, g h x ≤ L) ∧
      ∃ T, ∀ h : List St, T < h.length → InstitutionalViability (startAt e x0 y g h)) ↔
    adminCost y < L ∨ (adminCost y = L ∧ adminCost y ≤ y.budget) := by
  constructor
  · rintro ⟨g, hg, T, hT⟩
    by_contra hno
    push Not at hno
    obtain ⟨h1, h2⟩ := hno
    obtain ⟨s⟩ := ‹Nonempty St›
    rcases h1.eq_or_lt with h3 | h3
    · have := h2 h3.symm
      exact low_cap_NEGATIVE (e := e) hx0 hy hg h1 (by omega) (List.replicate T s) s
        (hT (s :: List.replicate T s) (by simp))
    · -- the stock falls at every date until nothing is left
      have key : ∀ h : List St, adminCost (startAt e x0 y g h) = adminCost y ∧
          (startAt e x0 y g h).budget ≤ y.budget - h.length := by
        intro h
        induction h with
        | nil => exact ⟨rfl, le_rfl⟩
        | cons s h ih =>
          obtain ⟨i1, i2⟩ := ih
          have h4 := hg h (startAt e x0 y g h)
          simp only [startAt]
          rw [adminCost_riskStep, budget_riskStep, adminCost_disturbed, budget_disturbed,
            ite_eq_right (hs s).1, ite_eq_right (hs s).2, i1, List.length_cons]
          exact ⟨rfl, by omega⟩
      set h := List.replicate (T + y.budget) s with hh
      have hl : h.length = T + y.budget := by simp [hh]
      have h5 := hT (s :: h) (by rw [List.length_cons, hl]; omega)
      rw [(in_order_iff hx0 hy h s).1] at h5
      have h6 := hg h (startAt e x0 y g h)
      obtain ⟨i1, i2⟩ := key h
      unfold repairCost at h5
      rw [adminCost_disturbed, budget_disturbed, ite_eq_right (hs s).1, ite_eq_right (hs s).2,
        i1] at h5
      omega
  · intro h
    refine ⟨capped L, fun _ _ => min_le_left _ _, 2 * adminCost y, fun h' hh =>
      capped_in_order hx0 hy hs (by omega) ?_ hh⟩
    rcases h with h | ⟨h1, h2⟩
    · have : 2 * adminCost y * 1 ≤ 2 * adminCost y * (L - adminCost y) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · omega

/-! ## A captured charter -/

/-- The institution `y` after any run of actions and shocks. -/
def after (y : InstitutionalState) : List (GovernanceAction × Disturbance) → InstitutionalState
  | [] => y
  | m :: l => successorState (after y l) m.1 m.2

/-- **NEGATIVE: actions do not undo a capture (PROVED).** One office holds every power. After any
run of actions, at any cost, and any shocks, the institution is out of order. -/
theorem captured_NEGATIVE {i : Institution} (hi : i ∈ canonicalHolders)
    (h : HoldsAllPowers y.matrix i) (l : List (GovernanceAction × Disturbance)) :
    ¬ InstitutionalViability (after y l) := by
  have hm : (after y l).matrix = y.matrix := by
    induction l with
    | nil => rfl
    | cons m l ih =>
      rw [← ih]
      show (successorState (after y l) m.1 m.2).matrix = _
      rcases m with ⟨m, d⟩
      cases d <;> rfl
  intro hv
  refine hv.2.1.2.1 i hi ?_
  rw [hm]; exact h

/-- **The change of charter.** The charter comes from `x0`. The date, the office holders, the state of
the evidence, the archive proposed, the standard, the facility, the money and the costs
stay those of `y`. -/
def refound (x0 y : InstitutionalState) : InstitutionalState :=
  { x0 with
    time := y.time, gov := y.gov,
    evidence := { x0.evidence with
      integrity := y.evidence.integrity, verification := y.evidence.verification
      observedAt := y.evidence.observedAt },
    successorArchive := y.successorArchive, standard := y.standard, facilities := y.facilities
    budget := y.budget, costVerification := y.costVerification, costAudit := y.costAudit
    costAppeal := y.costAppeal, costMaintenance := y.costMaintenance }

theorem refound_charter (x0 y : InstitutionalState) : SameCharter x0 (refound x0 y) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

end Path

/-! ## The complete loop from there -/

section Loop

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

open Classical in
/-- **The voting economy when the institution starts at `y`.** The levy is that of the rule at the state
in force, and new claims wait until the institution is in order. -/
noncomputable def fromStart (e : St → Disturbance) (x0 y : InstitutionalState) (f : LevyRule St)
    (P : List St → St → ℝ) (D : VData I κ J) (u : ℝ) : VInf St I κ J :=
  { D with
    lam := fun n => (f (ihl n) (startAt e x0 y f (ihl n)) : ℝ) * u
    kap := fun n => if InstitutionalViability (startAt e x0 y f (ihl n)) then 1 else 0
    pr := fun n => histProb P (ihl n) }

variable {e : St → Disturbance} {x0 y : InstitutionalState} {f : LevyRule St}
  {P : List St → St → ℝ} {D : VData I κ J} {u lbar : ℝ} {k : ℕ}

theorem fromStart_ok [Fintype St] (hu : 0 ≤ u) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (f (ihl n) (startAt e x0 y f (ihl n)) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fromStart e x0 y f P D u).kap n ≤ k) :
    InfOK (fromStart e x0 y f P D u) lbar k where
  lam_nonneg := fun n => mul_nonneg (Nat.cast_nonneg _) hu
  lam_le := hlev
  open_or := fun n => by
    classical
    show (if _ then (1 : ℝ) else 0) = 0 ∨ (if _ then (1 : ℝ) else 0) = 1
    split_ifs <;> simp
  rows := hrow
  pr_pos := fun n => (histProb_pos_iff (fun h s => (hP h s).le) _).2 (reach_all hP _)
  pr_root := fun h => by simp [fromStart, ihl, histProb]
  pr_sum := fun n => by
    show ∑ s, histProb P (ihl (ich n s)) = histProb P (ihl n)
    simp only [ihl_ich]; exact histProb_sum hP1 _

/-- **What holds at a node.** -/
structure StartNode (e : St → Disturbance) (x0 y : InstitutionalState) (f : LevyRule St)
    (V : VTree (IHist St) I κ J) (u : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ) (n : IHist St) :
    Prop where
  /-- ownership, dues, rent, income, saving, capacity and goods -/
  links : NodeLinks V z a n
  /-- the next date finds the institution in order exactly when the levy covers the cost -/
  next : ∀ s, InstitutionalViability (startAt e x0 y f (s :: ihl n)) ↔
    repairCost (startAt e x0 y f (ihl n)) (e s) ≤ f (ihl n) (startAt e x0 y f (ihl n))
  /-- out of order, nobody adds to its claims -/
  shut : ¬ InstitutionalViability (startAt e x0 y f (ihl n)) →
    ∀ j, a j n ≤ (1 - V.P.δ) * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
  /-- settlement with every use of the levy named, whichever shock comes next -/
  settle : ∀ s, ∑ j, eats V z a j n + ∑ j, a j n + iN V plain z n
        + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
        + paidAdmin (startAt e x0 y f (ihl n)) (f (ihl n) (startAt e x0 y f (ihl n))) (e s)
          * (u * yN V plain z n)
        + (startAt e x0 y f (s :: ihl n)).budget * (u * yN V plain z n)
        + cutLoss (startAt e x0 y f (ihl n)) (e s) * (u * yN V plain z n)
      = yN V plain z n + (1 - V.P.δ) * kN V plain z n
        + (startAt e x0 y f (ihl n)).budget * (u * yN V plain z n)

/-- **The complete loop from an institution out of order (PROVED).** Any start with the charter of `x0`,
any shocks, and any levy rule whose levies cost at most `lbar` and whose failures, those at the start
included, come at most `k` in a row. -/
theorem repair_first [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hy : SameCharter x0 y)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (f (ihl n) (startAt e x0 y f (ihl n)) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fromStart e x0 y f P D u).kap n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      (fromStart e x0 y f P D u).VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ∀ n, StartNode e x0 y f ((fromStart e x0 y f P D u).full cT) u z a n := by
  classical
  have hok : InfOK (fromStart e x0 y f P D u) lbar k := fromStart_ok hu hP hP1 hlev hrow
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := fromStart e x0 y f P D u) b hok hj
  refine ⟨m0, M, cT, ch, z, a, h1, h2, hv, h3, h4, fun n => ?_⟩
  have hl := (links_of_vote (W := fromStart e x0 y f P D u) b hok.lam_nonneg hok.lam_le hv h1 h2 h3
    (fun n => (h4 n).1) hfull hzB n).1
  refine ⟨hl, fun s => (in_order_iff hx0 hy _ s).1, fun hc j => ?_, fun s => ?_⟩
  · exact (hv.limits j n).2 (ite_eq_right hc)
  · have h5 : ((startAt e x0 y f (ihl n)).budget : ℝ) + f (ihl n) (startAt e x0 y f (ihl n))
        = paidAdmin (startAt e x0 y f (ihl n)) (f (ihl n) (startAt e x0 y f (ihl n))) (e s)
          + (startAt e x0 y f (s :: ihl n)).budget + cutLoss (startAt e x0 y f (ihl n)) (e s) := by
      exact_mod_cast step_ledger x0 (startAt e x0 y f (ihl n)) (f (ihl n) (startAt e x0 y f (ihl n))) (e s)
    have h6 := hl.goods
    have h7 : ((fromStart e x0 y f P D u).full cT).lam n
        = (f (ihl n) (startAt e x0 y f (ihl n)) : ℝ) * u := rfl
    rw [h7] at h6
    rw [← hl.carried]
    linear_combination h6
      - (u * yN ((fromStart e x0 y f P D u).full cT) plain z n) * h5

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- Gates that are open after depth `T` have at most `T + 1` closures in a row. -/
theorem row_early {kap : IHist St → ℝ} {T : ℕ} (h : ∀ n : IHist St, T < n.1 → kap n = 1)
    (n : IHist St) : row (itree St) kap n ≤ T + 1 := by
  classical
  have key : ∀ m, ∀ n : IHist St, n.1 = m → row (itree St) kap n ≤ m + 1 := by
    intro m
    induction m with
    | zero =>
      intro n hn
      rw [row_eq]
      split_ifs
      · omega
      · unfold rowBefore
        rcases hp : (itree St).par n with _ | i
        · exact le_rfl
        · have : n.1 = i.1 + 1 := (itree St).rank_par n i hp
          omega
    | succ m ih =>
      intro n hn
      rw [row_eq]
      split_ifs
      · omega
      · unfold rowBefore
        rcases hp : (itree St).par n with _ | i
        · show 0 + 1 ≤ _; omega
        · have h1 : n.1 = i.1 + 1 := (itree St).rank_par n i hp
          have h2 := ih i (by omega)
          show row _ _ i + 1 ≤ _
          omega
  by_cases hn : T < n.1
  · rw [row_eq, ite_eq_left (h n hn)]; omega
  · exact (key n.1 n rfl).trans (by omega)

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem ihl_length (n : IHist St) : (ihl n).length = n.1 := by simp [ihl]

/-- **The complete loop with no last date from an institution out of order (PROVED).** The start `y` has
the charter of `x0`. Everything else about it may be out of order. The cap `L` on the
levy is above the cost of administration, and shocks take no money and raise no cost. With
`2 A ≤ stock + L + T (L - A)` the institution is in order at every node after date `T`. -/
theorem start_out_of_order [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hy : SameCharter x0 y)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hs : ∀ s, e s ≠ Disturbance.budgetCut ∧ e s ≠ Disturbance.costSurge) {L T : ℕ}
    (hL : adminCost y ≤ L) (hT : 2 * adminCost y ≤ y.budget + L + T * (L - adminCost y))
    (hlev : (L : ℝ) * u ≤ lbar) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      (fromStart e x0 y (capped L) P D u).VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (∀ n, StartNode e x0 y (capped L) ((fromStart e x0 y (capped L) P D u).full cT) u z a n) ∧
      ∀ n : IHist St, T < n.1 → InstitutionalViability (startAt e x0 y (capped L) (ihl n)) := by
  classical
  have hin : ∀ n : IHist St, T < n.1 → InstitutionalViability (startAt e x0 y (capped L) (ihl n)) :=
    fun n hn => capped_in_order hx0 hy hs hL hT (by rw [ihl_length]; exact hn)
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6⟩ := repair_first (k := T + 1) (f := capped L)
    (P := P) (e := e) b hj hu hx0 hy hP hP1 (fun n => (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (min_le_left _ _)) hu).trans hlev)
    (row_early fun n hn => ite_eq_left (hin n hn))
  exact ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6, hin⟩

/-! ## Change of charter first, and who wants it -/

/-- **The change of charter first (PROVED).** The institution `y` may have any charter, also one where one
office holds every power. After the change of charter the loop runs with no last date, and the
institution is in order after date `T`. -/
theorem refound_first [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (y : InstitutionalState)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hs : ∀ s, e s ≠ Disturbance.budgetCut ∧ e s ≠ Disturbance.costSurge) {L T : ℕ}
    (hL : adminCost y ≤ L) (hT : 2 * adminCost y ≤ y.budget + L + T * (L - adminCost y))
    (hlev : (L : ℝ) * u ≤ lbar) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      (fromStart e x0 (refound x0 y) (capped L) P D u).VoteEq cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (∀ n, StartNode e x0 (refound x0 y) (capped L)
        ((fromStart e x0 (refound x0 y) (capped L) P D u).full cT) u z a n) ∧
      ∀ n : IHist St, T < n.1 →
        InstitutionalViability (startAt e x0 (refound x0 y) (capped L) (ihl n)) :=
  start_out_of_order b hj hu hx0 (refound_charter x0 y) hP hP1 hs hL hT hlev

/-- The first node of the tree of all histories. -/
def first : IHist St := ⟨0, Fin.elim0⟩

open Classical in
/-- **The voters see to the change of charter (PROVED).** `W` is the economy after the change, in a vote
equilibrium in a band. `W'` is any economy of the same people and technology in which
financing stays shut, as under a captured charter, with any levies and any allocation. The
vote is at the first shares.

* If the households that fail the condition on patience are not decisive, no decisive group
  prefers to keep the captured charter.
* If the others are decisive, a decisive group is ahead after the change by more than any
  amount, from some depth on. -/
theorem voters_refound [Fintype St] [Nonempty St] {W W' : VInf St I κ J} (b : VoteBase D lbar)
    (hW : W.toVData = D) (hW' : W'.toVData = D) (ho : InfOK W lbar k) (hℓ : ∀ j, 0 < D.ℓ j) {B θ : ℝ}
    (hB : PowTop D.prod B θ) {c m0 : ℝ} {z : Plan (IHist St)} {a : I → IHist St → ℝ}
    (hv : W.VoteEq c z a) (h1 : 0 < m0) (h2 : 0 < c) (h3 : ∀ n, m0 ≤ z n 0) (h4 : ∀ n, c ≤ z n 1)
    (hlam : ∀ n, 0 ≤ W'.lam n) (hshut : ∀ n, W'.kap n = 0) {c' : ℝ} {z' : Plan (IHist St)}
    {a' : I → IHist St → ℝ} (hA' : W'.Alloc c' z' a') (hz' : ∀ n, 0 < z' n 0) :
    (¬ VotingPower.Decisive (D.rule.weights D.x0) D.rule.quota
        (univ.filter fun j => ¬ 1 ≤ D.P.β j * ((1 - D.P.δ) ^ θ) ^ (1 - D.σ j)) →
      ¬ ∃ G : Finset I, VotingPower.Decisive (D.rule.weights D.x0) D.rule.quota G ∧
        ∀ i ∈ G, PrefersShut W c z a
          (fun j => cN (W'.house c') (W'.r c' z') (W'.y c' z') j (a' j)) first i) ∧
    (VotingPower.Decisive (D.rule.weights D.x0) D.rule.quota
        (univ.filter fun j => 1 ≤ D.P.β j * ((1 - D.P.δ) ^ θ) ^ (1 - D.σ j)) →
      ∃ G : Finset I, VotingPower.Decisive (D.rule.weights D.x0) D.rule.quota G ∧
        ∀ i ∈ G, ∀ A : ℝ, ∀ᶠ N in atTop,
          goingOn W i (cN (W'.house c') (W'.r c' z') (W'.y c' z') i (a' i)) first N + A
            ≤ goingOn W i (cN (W.house c) (W.r c z) (W.y c z) i (a i)) first N) := by
  obtain ⟨D1, lam, kap, pr, lq, lab, lo, hi, rl, keep⟩ := W
  obtain rfl : D1 = _ := hW
  obtain ⟨D2, lam', kap', pr', lq', lab', lo', hi', rl', keep'⟩ := W'
  obtain rfl : D2 = _ := hW'
  set W : VInf St I κ J := ⟨D2, lam, kap, pr, lq, lab, lo, hi, rl, keep⟩
  set W' : VInf St I κ J := ⟨D2, lam', kap', pr', lq', lab', lo', hi', rl', keep'⟩
  have hsh := shut_of_alloc (W := W') (n := first) b hlam hA' hz' fun n _ _ => hshut n
  have hch : IChance W.kap W.pr 1 := ⟨ho.pr_pos, ho.pr_root, ho.pr_sum, fun n => by
    rw [one_mul, ← ho.pr_sum n]
    exact sum_le_sum fun s _ => by split_ifs; exacts [(ho.pr_pos _).le, le_rfl]⟩
  have hinc : ∀ j, ∃ ylow > 0, ∀ n, ylow ≤ W.y c z j n := fun j =>
    income_floor (W := W) b ho h1 h2 hv.split_mem h3 h4 j (hℓ j)
  refine ⟨fun h => shut_never_carries (W := W) b hch hB hv.toAlloc hinc (hz' _) hsh b.x0_nonneg h,
    fun h => ⟨_, h, fun i hi A => ?_⟩⟩
  obtain ⟨yl, hy0, hy⟩ := hinc i
  exact shut_loses (W := W) b hch hB hv.toAlloc hy0 hy (mem_filter.1 hi).2 (hz' _) hsh A

end Loop

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopVoteTight CompleteLoopTreeRangeWitness CompleteLoopAmendValue
  CompleteLoopRepairEquilibrium CompleteLoopJoins CompleteLoopCapitalRange

/-- One office holds every power. There is no money and no facility, and the evidence is spoiled. -/
def brokenState : InstitutionalState :=
  { canonicalInstitutionalState with
    matrix := ⟨[(bank, Power.observation), (bank, Power.recording), (bank, Power.recognition),
      (bank, Power.verification), (bank, Power.authorization), (bank, Power.enforcement),
      (bank, Power.appeal), (bank, Power.audit), (bank, Power.amendment)]⟩
    evidence := { canonicalInstitutionalState.evidence with
      integrity := IntegrityStatus.compromised }
    facilities := [], budget := 0 }

/-- `true` is a date on which the reviewer is captured. -/
def reviewer (s : Bool) : Disturbance :=
  if s then Disturbance.reviewerCaptured else Disturbance.none

/-- **Witness (PROVED).** Yearly numbers: curvature four, patience `0.96` and `0.94`, wear `0.08`. The
institution costs 1% of output a year, and the levy may take 1.5%. It starts broken in every way at
once, and no action brings it in order. After the change of charter there is a vote
equilibrium with no last date. The institution is in order from the third date on, although the
reviewer is captured again with chance `1/4` a year. Compared with any allocation in which
financing stays shut, all households together are ahead by more than any amount. -/
theorem out_of_order_witness :
    (∀ l, ¬ InstitutionalViability (after brokenState l)) ∧
    ∃ m0 cT z a, 0 < m0 ∧ 0 < cT ∧
      (fromStart reviewer canonicalInstitutionalState (refound canonicalInstitutionalState brokenState)
        (capped 150) cutP yearF (1 / 10000)).VoteEq cT z a ∧ (∀ n, m0 ≤ z n 0) ∧
      (∀ n : IHist Bool, 1 < n.1 → InstitutionalViability (startAt reviewer canonicalInstitutionalState
        (refound canonicalInstitutionalState brokenState) (capped 150) (ihl n))) ∧
      ∀ (W' : VInf Bool (Fin 2) (Fin 1) (Fin 1)), W'.toVData = yearF → (∀ n, 0 ≤ W'.lam n) →
        (∀ n, W'.kap n = 0) → ∀ c' z' a', W'.Alloc c' z' a' → (∀ n, 0 < z' n 0) →
        ∀ i, ∀ A : ℝ, ∀ᶠ N in atTop,
          goingOn (fromStart reviewer canonicalInstitutionalState
              (refound canonicalInstitutionalState brokenState) (capped 150) cutP yearF (1 / 10000)) i
              (cN (W'.house c') (W'.r c' z') (W'.y c' z') i (a' i)) first N + A
            ≤ goingOn (fromStart reviewer canonicalInstitutionalState
              (refound canonicalInstitutionalState brokenState) (capped 150) cutP yearF (1 / 10000)) i
              (cN ((fromStart reviewer canonicalInstitutionalState
                  (refound canonicalInstitutionalState brokenState) (capped 150) cutP yearF
                  (1 / 10000)).house cT)
                ((fromStart reviewer canonicalInstitutionalState
                  (refound canonicalInstitutionalState brokenState) (capped 150) cutP yearF
                  (1 / 10000)).r cT z)
                ((fromStart reviewer canonicalInstitutionalState
                  (refound canonicalInstitutionalState brokenState) (capped 150) cutP yearF
                  (1 / 10000)).y cT z) i (a i)) first N := by
  classical
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  have hA : adminCost brokenState = 100 := rfl
  have hℓ : ∀ j, 0 < yearF.ℓ j := fun _ => by
    norm_num [yearF, CompleteLoopVoteTreeWitness.yearD]
  have hs : ∀ s, reviewer s ≠ Disturbance.budgetCut ∧ reviewer s ≠ Disturbance.costSurge :=
    fun s => by cases s <;> decide
  refine ⟨captured_NEGATIVE (i := bank) (by decide) InstitutionStaysIn.one_office, ?_⟩
  have hag : scarceP.α + scarceP.γ < 1 := by norm_num [scarceP, ordP]
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, -, h7⟩ := refound_first (St := Bool)
    (e := reviewer) (P := cutP) (u := 1 / 10000) (L := 150) (T := 1) yearF_base
    (fun j => Or.inl (hℓ j)) (by norm_num) canonical_institutional_viability brokenState hP cutP_law.2
    hs (by rw [hA]; norm_num) (by rw [hA]; norm_num [brokenState]) (by norm_num)
  refine ⟨m0, cT, z, a, h1, h2, h3, fun n => (h4 n).1, h7, fun W' hW' hl hk c' z' a' hA' hz' i A => ?_⟩
  have hok : InfOK (fromStart reviewer canonicalInstitutionalState
      (refound canonicalInstitutionalState brokenState) (capped 150) cutP yearF (1 / 10000))
      (1 / 50) 2 :=
    fromStart_ok (by norm_num) hP cutP_law.2 (fun n => by
        have h8 : (capped 150 (ihl n) (startAt reviewer canonicalInstitutionalState
          (refound canonicalInstitutionalState brokenState) (capped 150) (ihl n)) : ℝ) ≤ 150 := by
            exact_mod_cast min_le_left _ _
        linarith)
      (row_early fun n hn => ite_eq_left (h7 n hn))
  have hsh := shut_of_alloc (W := W') (n := first) (by rw [hW']; exact yearF_base) hl hA' hz'
    fun n _ _ => hk n
  rw [hW'] at hsh
  have hch : IChance (fromStart reviewer canonicalInstitutionalState
      (refound canonicalInstitutionalState brokenState) (capped 150) cutP yearF (1 / 10000)).kap
      (fromStart reviewer canonicalInstitutionalState
      (refound canonicalInstitutionalState brokenState) (capped 150) cutP yearF (1 / 10000)).pr 1 :=
    ⟨hok.pr_pos, hok.pr_root, hok.pr_sum, fun n => by
      rw [one_mul, ← hok.pr_sum n]
      exact sum_le_sum fun s _ => by split_ifs; exacts [(hok.pr_pos _).le, le_rfl]⟩
  obtain ⟨yl, hy0, hy⟩ := income_floor (W := fromStart reviewer canonicalInstitutionalState
      (refound canonicalInstitutionalState brokenState) (capped 150) cutP yearF (1 / 10000))
    yearF_base hok h1 h2 h3.split_mem (fun n => (h4 n).1) (fun n => (h5 n).1) i (hℓ i)
  exact shut_loses (W := fromStart reviewer canonicalInstitutionalState
      (refound canonicalInstitutionalState brokenState) (capped 150) cutP yearF (1 / 10000))
    yearF_base hch (fixedL_pow scarceP_regular hag) h3.toAlloc hy0 hy (yearF_patient i) (hz' _) hsh A

end Witness

end CompleteLoopOutOfOrder

#print axioms CompleteLoopOutOfOrder.startAt_self
#print axioms CompleteLoopOutOfOrder.startAt_charter
#print axioms CompleteLoopOutOfOrder.in_order_iff
#print axioms CompleteLoopOutOfOrder.low_cap_NEGATIVE
#print axioms CompleteLoopOutOfOrder.capped_stock
#print axioms CompleteLoopOutOfOrder.capped_in_order
#print axioms CompleteLoopOutOfOrder.survives_iff
#print axioms CompleteLoopOutOfOrder.captured_NEGATIVE
#print axioms CompleteLoopOutOfOrder.refound_charter
#print axioms CompleteLoopOutOfOrder.fromStart_ok
#print axioms CompleteLoopOutOfOrder.repair_first
#print axioms CompleteLoopOutOfOrder.row_early
#print axioms CompleteLoopOutOfOrder.ihl_length
#print axioms CompleteLoopOutOfOrder.start_out_of_order
#print axioms CompleteLoopOutOfOrder.refound_first
#print axioms CompleteLoopOutOfOrder.voters_refound
#print axioms CompleteLoopOutOfOrder.out_of_order_witness
