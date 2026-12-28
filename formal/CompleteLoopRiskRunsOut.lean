/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopLock
import CompleteLoopLongShareRisk

/-!
# The less patient run out of claims, with real risk

`CompleteLoopLongShareWorkers.runs_out` says that a less patient worker comes back to holding no claims. It needs a certain
future and one curvature. A worker with risky wages may save against the risk, so it was OPEN whether the
same holds then. It does. Saving against risk changes how long it takes and not whether it happens.

## PROVED

- `euler_eq`, `euler_ge`: saving at the margin, for any best plan at given returns and incomes. The equality asks for financing
  open at the node and its next nodes. The other asks for the node alone.
- `gap_step`: while `i` carries claims, at some next node its marginal utility over that of a more patient `j` is higher by
  `β j / β i` or more. Both weigh the same shocks and returns, so risk drops out.
- `gap_grows`, `runs_out_at`: so at some node `N` dates later it is higher by the power `N`. Floors and tops on what
  the two use stop this. Financing is open at every node of that stretch, on all branches.
- `runs_out_from`: from every node some history brings `i` to a node out of which it carries nothing. `j` may be an owner who
  never works. The number of dates may depend on the node.
- `runs_out_soon`: when both have a floor and a top, one number `N` of dates serves all nodes.
- `unlikely`: when every shock has a chance of at least `ε`, the chance to carry claims at all of the `q N`
  dates after a date is at most `(1 - ε^N)^q`. This is a finite sum over histories.
- `back_from`, `back_to_limit`: the same for any equilibrium with limits, on loans or as a lock.
- `holds_nothing_again`, `worker_comes_back`: in the core, with votes and levies.
- `grant_sold_again`: an equal grant that may be sold doesn't change this.
- `owes_all_again`, `small_loans_come_back`: with small loans it comes back to owing all it may. Such equilibria exist on every tree.
- `back_to_lock_risk`: with a locked part of the grant it comes back to exactly what is locked.
- `risk_runs_out_witness`, `lock_risk_witness`: yearly numbers, patience `0.96` and `0.94`, and a levy of 1% or 2% after
  each history.

## NEGATIVE

- `equal_patience_holds_NEGATIVE`: two households in proportion with the same patience carry claims at every node, whatever the
  risk. So the gap in patience cannot be dropped.

## What this says

A free market in claims takes a less patient worker's claims away again and again, with risk or without it. It may
earn them back in between. The bound on the chance goes to zero as `q` grows, so to hold claims for ever has no chance. That
last sentence is about all dates at once and is not a theorem here. What is proved is the bound for each finite stretch.

## Limits

- Financing is open at every node in the results on equilibria. `runs_out_soon` needs it only for `N` dates after the node, so it
  also speaks of economies with closures when such stretches come.
- It is not said how much of the time the less patient hold nothing, nor how much they hold in between.
- Equal patience is looked at only for households in proportion, claims to labour. Without the proportion it is not
  looked at here.
- In the two witnesses the only risk is a levy of 1% or 2% of output, which is a small risk to wages. The theorems cover any
  risk that leaves pay above a floor.
- `N` is not computed. It depends on the floors and tops, and the proof gives large numbers.
- The income of the less patient one stays above zero. Two owners who never work are in `CompleteLoopLongShareRisk`.
- The loans are small and their limits are given.
-/

namespace CompleteLoopRiskRunsOut

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopRationed CrraGeneralSigma
open CompleteLoopDebtOverhang (BestAt)
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq dat dat_succ dsum_eq)
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ}

/-! ## Saving at the margin, for any best plan -/

section Euler

variable {r : IHist S → ℝ} {y : I → IHist S → ℝ} {j : I} {p : IHist S → ℝ} {n : IHist S}

/-- The value of moving `x` from a node to its next nodes. -/
noncomputable def shift (W : VInf S I κ J) (c : ℝ) (r : IHist S → ℝ) (y : I → IHist S → ℝ) (j : I)
    (p : IHist S → ℝ) (n : IHist S) (x : ℝ) : ℝ :=
  W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j) (cN (W.house c) r y j p n - x)
    + ∑ s, W.P.β j ^ (ich n s).1 * W.pr (ich n s)
      * crraUtility (W.σ j) (cN (W.house c) r y j p (ich n s) + r (ich n s) * x)

/-- **No small move is worth making (PROVED).** Financing is open at the node. A move that saves less needs it
open at the next nodes too. The proof is the one of `CompleteLoopOutcomes.euler_tree`. -/
theorem no_shift (h : BestAt W c r y j p) (hn : W.kap n = 1) (hd : 0 ≤ 1 - W.P.δ) :
    ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ p n + x → (0 ≤ x ∨ ∀ s, W.kap (ich n s) = 1) →
      shift W c r y j p n x ≤ shift W c r y j p n 0 := by
  classical
  set ca := cN (W.house c) r y j p with hca
  have hcap : ∀ m, 0 < ca m := h.pos
  set π : IHist S → ℝ := fun m => W.P.β j ^ m.1 * W.pr m with hπ
  have e1 : Continuous fun x : ℝ => ca n - x := by fun_prop
  have hev : ∀ᶠ x : ℝ in 𝓝 0, ∀ s, 0 < ca (ich n s) + r (ich n s) * x :=
    eventually_all.2 fun s => by
      have e2 : Continuous fun x : ℝ => ca (ich n s) + r (ich n s) * x := by fun_prop
      exact (e2.tendsto 0).eventually_const_lt (by simpa using hcap _)
  filter_upwards [hev, (e1.tendsto 0).eventually_const_lt (by simpa using hcap n)] with x h2 h1 h3 h4
  set q : IHist S → ℝ := Function.update p n (p n + x) with hq
  have hqn : q n = p n + x := Function.update_self _ _ _
  have hqo : ∀ m, m ≠ n → q m = p m := fun m hm => Function.update_of_ne hm _ _
  have hchn : ∀ s, ich n s ≠ n := fun s e => by
    have := congrArg Sigma.fst e
    exact absurd this (Nat.succ_ne_self n.1)
  set cq := cN (W.house c) r y j q with hcq
  have a_ch : ∀ s, ain (W.house c) j q (ich n s) = ain (W.house c) j p (ich n s) + x := fun s => by
    have hm : (W.house c).tr.par (ich n s) = some n := ipar_ich n s
    unfold ain; rw [hm]; exact hqn
  have a_o : ∀ m, (∀ s, m ≠ ich n s) → ain (W.house c) j q m = ain (W.house c) j p m := fun m hs => by
    unfold ain
    rcases hi : (W.house c).tr.par m with _ | i
    · rfl
    · refine hqo i fun e => ?_
      rw [e] at hi
      obtain ⟨s, hs'⟩ := ich_of_par hi
      exact hs s hs'
  have h_n : cq n = ca n - x := by
    show r n * ain (W.house c) j q n + y j n - q n = r n * ain (W.house c) j p n + y j n - p n - x
    rw [a_o n fun s e => hchn s e.symm, hqn]; ring
  have h_ch : ∀ s, cq (ich n s) = ca (ich n s) + r (ich n s) * x := fun s => by
    show r _ * ain (W.house c) j q _ + y j _ - q _ = r _ * ain (W.house c) j p _ + y j _ - p _ + _
    rw [a_ch, hqo _ (hchn s)]; ring
  have h_o : ∀ m, m ≠ n → (∀ s, m ≠ ich n s) → cq m = ca m := fun m hm hs => by
    show r m * ain (W.house c) j q m + y j m - q m = r m * ain (W.house c) j p m + y j m - p m
    rw [a_o m hs, hqo m hm]
  have hlim : Limits (W.house c) j q := fun m => by
    by_cases hm : m = n
    · subst hm
      exact ⟨by rw [hqn]; exact h3, fun h0 => absurd (hn.symm.trans h0) one_ne_zero⟩
    · refine ⟨by rw [hqo m hm]; exact (h.limits m).1, fun h0 => ?_⟩
      rw [hqo m hm]
      by_cases hs : ∃ s, m = ich n s
      · obtain ⟨s, rfl⟩ := hs
        rcases h4 with h4 | h4
        · refine ((h.limits _).2 h0).trans (mul_le_mul_of_nonneg_left ?_ hd)
          rw [a_ch]; linarith
        · exact absurd ((h4 s).symm.trans h0) one_ne_zero
      · push Not at hs
        rw [a_o m hs]; exact (h.limits m).2 h0
  have hpos : ∀ m, 0 < cq m := fun m => by
    by_cases hm : m = n
    · rw [hm, h_n]; exact h1
    · by_cases hs : ∃ s, m = ich n s
      · obtain ⟨s, rfl⟩ := hs
        rw [h_ch]; exact h2 s
      · push Not at hs
        rw [h_o m hm hs]; exact hcap m
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN, hNt⟩ := ((h.best q hlim hpos ε hε).and (eventually_gt_atTop (n.1 + 1))).exists
  have hval : ∀ q, (∀ m, 0 < cN (W.house c) r y j q m) →
      valN (atNum (W.house c) r y) 0 j q N = dsum N fun m => π m
        * crraUtility (W.σ j) (cN (W.house c) r y j q m) := fun q hq => dsum_congr fun m _ => by
    show W.P.β j ^ m.1 * W.pr m * crraE (W.σ j) (cN (W.house c) r y j q m) = _
    rw [crraE_eq (hq m)]
  rw [hval q hpos, hval p hcap] at hN
  set D : IHist S → ℝ := fun m => π m * crraUtility (W.σ j) (cq m) - π m * crraUtility (W.σ j) (ca m)
    with hD
  have hDz : ∀ m, m ≠ n → (∀ s, m ≠ ich n s) → D m = 0 := fun m hm hs => by
    rw [hD]; dsimp only; rw [h_o m hm hs, sub_self]
  have hDs : dsum N D = D n + ∑ s, D (ich n s) := by
    rw [dsum_eq, ← sum_subset (s₁ := {n.1, n.1 + 1}) (fun t ht => by
      simp only [mem_insert, mem_singleton] at ht
      exact mem_range.2 (by omega)) (fun t _ ht => ?_), sum_pair (by omega)]
    · congr 1
      · refine dat_one rfl _ fun m hm hne' => hDz m hne' fun s e => ?_
        have : m.1 = n.1 + 1 := congrArg Sigma.fst e
        omega
      · rw [dat_succ]
        refine dat_one (n := n) rfl _ fun m hm hne' => sum_eq_zero fun s _ => hDz _ (fun e => ?_) fun s' e => ?_
        · have : m.1 + 1 = n.1 := congrArg Sigma.fst e
          omega
        · have e1 : ipar (ich m s) = ipar (ich n s') := by rw [e]
          rw [ipar_ich, ipar_ich] at e1
          exact hne' (Option.some.inj e1)
    · simp only [mem_insert, mem_singleton, not_or] at ht
      refine sum_eq_zero fun v _ => hDz _ (fun e => ht.1 (congrArg Sigma.fst e)) fun s e =>
        ht.2 (congrArg Sigma.fst e)
  have hdd : dsum N (fun m => π m * crraUtility (W.σ j) (cq m))
      - dsum N (fun m => π m * crraUtility (W.σ j) (ca m))
      = shift W c r y j p n x - shift W c r y j p n 0 := by
    have e : dsum N (fun m => π m * crraUtility (W.σ j) (cq m))
      - dsum N (fun m => π m * crraUtility (W.σ j) (ca m)) = dsum N D := by
      rw [hD]; unfold dsum; simp only [sum_sub_distrib]
    rw [e, hDs, hD]
    unfold shift
    simp only [h_n, h_ch, sub_zero, mul_zero, add_zero, sum_sub_distrib]
    ring
  linarith

/-- The slope of the value of a move at zero. -/
theorem shift_slope (hσ : 1 < W.σ j) (h : BestAt W c r y j p) :
    HasDerivAt (shift W c r y j p n) (W.P.β j ^ n.1 * (W.P.β j * ∑ s, W.pr (ich n s) * r (ich n s)
        * cN (W.house c) r y j p (ich n s) ^ (-W.σ j)
      - W.pr n * cN (W.house c) r y j p n ^ (-W.σ j))) 0 := by
  have hne : W.σ j ≠ 1 := by linarith
  set ca := cN (W.house c) r y j p with hca
  have hcap : ∀ m, 0 < ca m := h.pos
  have e1 : HasDerivAt (fun x : ℝ => ca n - x) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub (ca n)
  have f1 := CompleteLoopTreeRange.crra_deriv hne (x := ca n - 0) (by simpa using hcap n)
  have f3 := (f1.comp (0 : ℝ) e1).const_mul (W.P.β j ^ n.1 * W.pr n)
  have f4 : HasDerivAt (fun x => ∑ s, W.P.β j ^ (ich n s).1 * W.pr (ich n s)
        * crraUtility (W.σ j) (ca (ich n s) + r (ich n s) * x))
      (∑ s, W.P.β j ^ (ich n s).1 * W.pr (ich n s) * (ca (ich n s) ^ (-W.σ j) * r (ich n s))) 0 := by
    refine HasDerivAt.fun_sum fun s _ => ?_
    have e2 : HasDerivAt (fun x : ℝ => ca (ich n s) + r (ich n s) * x) (r (ich n s)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (r (ich n s))).const_add (ca (ich n s))
    have f2 := CompleteLoopTreeRange.crra_deriv hne (x := ca (ich n s) + r (ich n s) * 0)
      (by simpa using hcap (ich n s))
    have f5 := (f2.comp (0 : ℝ) e2).const_mul (W.P.β j ^ (ich n s).1 * W.pr (ich n s))
    rwa [mul_zero, add_zero] at f5
  rw [sub_zero] at f3
  refine (f3.add f4).congr_deriv ?_
  have e : ∑ s, W.P.β j ^ (ich n s).1 * W.pr (ich n s) * (ca (ich n s) ^ (-W.σ j) * r (ich n s))
      = W.P.β j ^ n.1 * (W.P.β j * ∑ s, W.pr (ich n s) * r (ich n s) * ca (ich n s) ^ (-W.σ j)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [show (ich n s).1 = n.1 + 1 from rfl, pow_succ]; ring
  rw [e]; ring

/-- **Saving at the margin (PROVED).** A best plan that carries something out of a node values a unit there as it
values its return at the next nodes. Financing is open at the node and at the next ones. -/
theorem euler_eq (hβ : 0 < W.P.β j) (hσ : 1 < W.σ j) (hd : 0 ≤ 1 - W.P.δ) (h : BestAt W c r y j p)
    (hn : W.kap n = 1) (hs : ∀ s, W.kap (ich n s) = 1) (ha : 0 < p n) :
    W.pr n * cN (W.house c) r y j p n ^ (-W.σ j) = W.P.β j * ∑ s, W.pr (ich n s) * r (ich n s)
      * cN (W.house c) r y j p (ich n s) ^ (-W.σ j) := by
  have hmax : IsLocalMax (shift W c r y j p n) 0 := by
    have e3 : Continuous fun x : ℝ => p n + x := by fun_prop
    filter_upwards [no_shift h hn hd, (e3.tendsto 0).eventually_const_lt (by simpa using ha)] with x hx h3
    exact hx h3.le (Or.inr hs)
  have h1 := (mul_eq_zero.1 (hmax.hasDerivAt_eq_zero (shift_slope hσ h))).resolve_left (pow_pos hβ _).ne'
  linarith

/-- **Saving is never worth more than it costs (PROVED).** Financing is open at the node. It may shut at the next. -/
theorem euler_ge (hβ : 0 < W.P.β j) (hσ : 1 < W.σ j) (hd : 0 ≤ 1 - W.P.δ) (h : BestAt W c r y j p)
    (hn : W.kap n = 1) :
    W.P.β j * ∑ s, W.pr (ich n s) * r (ich n s) * cN (W.house c) r y j p (ich n s) ^ (-W.σ j)
      ≤ W.pr n * cN (W.house c) r y j p n ^ (-W.σ j) := by
  by_contra hlt
  push Not at hlt
  have hs := mul_pos (pow_pos hβ n.1) (sub_pos.2 hlt)
  have h1 := (shift_slope (n := n) hσ h).hasDerivWithinAt (s := Set.Ioi 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1
  have h2 := h1.eventually_const_lt hs
  have h3 := (no_shift h hn hd).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨x, h4, h5, h6⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
  have hx : 0 < x := h6
  have h7 := h5 (add_nonneg (h.limits n).1 hx.le) (Or.inl hx.le)
  rw [slope_def_field, sub_zero] at h4
  exact absurd h4 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hx.le))

end Euler

/-! ## While the less patient carries claims it loses ground somewhere -/

section Ground

variable {r : IHist S → ℝ} {yi yj : I → IHist S → ℝ} {i j : I} {p q : IHist S → ℝ}

/-- What one unit more is worth to `i`, over what it is worth to `j`, at a node. -/
noncomputable def gap (W : VInf S I κ J) (c : ℝ) (r : IHist S → ℝ) (yi yj : I → IHist S → ℝ) (i j : I)
    (p q : IHist S → ℝ) (n : IHist S) : ℝ :=
  cN (W.house c) r yi i p n ^ (-W.σ i) / cN (W.house c) r yj j q n ^ (-W.σ j)

theorem gap_pos (hp : BestAt W c r yi i p) (hq : BestAt W c r yj j q) (n : IHist S) :
    0 < gap W c r yi yj i j p q n :=
  div_pos (Real.rpow_pos_of_pos (hp.pos n) _) (Real.rpow_pos_of_pos (hq.pos n) _)

/-- **One date (PROVED).** Two best plans at the same returns. While `i` carries claims, at some next node its
marginal utility over that of `j` is higher by `β j / β i` or more. Curvature may differ. Risk doesn't
matter, since both weigh the same risks. -/
theorem gap_step (ho : InfOK W lbar k) (hβi : 0 < W.P.β i) (hβj : 0 < W.P.β j) (hσi : 1 < W.σ i)
    (hσj : 1 < W.σ j) (hd : 0 ≤ 1 - W.P.δ) (hr : ∀ m, 0 ≤ r m) (hp : BestAt W c r yi i p)
    (hq : BestAt W c r yj j q) {n : IHist S} (hn : W.kap n = 1) (hs : ∀ s, W.kap (ich n s) = 1)
    (ha : 0 < p n) :
    ∃ s, W.P.β j / W.P.β i * gap W c r yi yj i j p q n ≤ gap W c r yi yj i j p q (ich n s) := by
  have e1 := euler_eq hβi hσi hd hp hn hs ha
  have e2 := euler_ge hβj hσj hd hq hn
  set ui := fun m => cN (W.house c) r yi i p m ^ (-W.σ i)
  set uj := fun m => cN (W.house c) r yj j q m ^ (-W.σ j)
  have hui : ∀ m, 0 < ui m := fun m => Real.rpow_pos_of_pos (hp.pos m) _
  have huj : ∀ m, 0 < uj m := fun m => Real.rpow_pos_of_pos (hq.pos m) _
  change W.pr n * ui n = W.P.β i * ∑ s, W.pr (ich n s) * r (ich n s) * ui (ich n s) at e1
  change W.P.β j * ∑ s, W.pr (ich n s) * r (ich n s) * uj (ich n s) ≤ W.pr n * uj n at e2
  by_contra hno
  push Not at hno
  set A := W.P.β j / W.P.β i * (ui n / uj n) with hA
  have hA0 : 0 < A := mul_pos (div_pos hβj hβi) (div_pos (hui n) (huj n))
  have hlt : ∀ s, ui (ich n s) < A * uj (ich n s) := fun s => (div_lt_iff₀ (huj _)).1 (hno s)
  have hw : ∀ s, 0 ≤ W.pr (ich n s) * r (ich n s) := fun s => mul_nonneg (ho.pr_pos _).le (hr _)
  have hL : 0 < W.pr n * ui n := mul_pos (ho.pr_pos n) (hui n)
  -- some next node has a return above zero
  obtain ⟨s0, hs0⟩ : ∃ s, 0 < W.pr (ich n s) * r (ich n s) := by
    by_contra h0
    push Not at h0
    have : ∑ s, W.pr (ich n s) * r (ich n s) * ui (ich n s) = 0 := sum_eq_zero fun s _ => by
      rw [le_antisymm (h0 s) (hw s), zero_mul]
    rw [this, mul_zero] at e1
    exact hL.ne' e1
  have h1 : ∑ s, W.pr (ich n s) * r (ich n s) * ui (ich n s)
      < A * ∑ s, W.pr (ich n s) * r (ich n s) * uj (ich n s) := by
    rw [mul_sum]
    refine sum_lt_sum (fun s _ => ?_) ⟨s0, mem_univ _, ?_⟩
    · have := mul_le_mul_of_nonneg_left (hlt s).le (hw s)
      linarith
    · have := mul_lt_mul_of_pos_left (hlt s0) hs0
      linarith
  have h2 := mul_lt_mul_of_pos_left h1 hβi
  have h3 := mul_le_mul_of_nonneg_left e2 (div_pos (hui n) (huj n)).le
  have e3 : W.P.β i * (A * ∑ s, W.pr (ich n s) * r (ich n s) * uj (ich n s))
      = ui n / uj n * (W.P.β j * ∑ s, W.pr (ich n s) * r (ich n s) * uj (ich n s)) := by
    rw [hA]; field_simp
  have e4 : ui n / uj n * (W.pr n * uj n) = W.pr n * ui n := by
    have := (huj n).ne'
    field_simp
  linarith

/-- The nodes within `N` dates after `n`, on all branches. -/
def Within (n : IHist S) (N : ℕ) (m : IHist S) : Prop := Below (itree S) n m ∧ m.1 ≤ n.1 + N

/-- **Several dates (PROVED).** If `i` carries claims at every node of the next `N` dates, the ratio is higher by
`(β j / β i) ^ N` at some node `N` dates later. -/
theorem gap_grows (ho : InfOK W lbar k) (hβi : 0 < W.P.β i) (hβj : 0 < W.P.β j) (hσi : 1 < W.σ i)
    (hσj : 1 < W.σ j) (hd : 0 ≤ 1 - W.P.δ) (hr : ∀ m, 0 ≤ r m) (hp : BestAt W c r yi i p)
    (hq : BestAt W c r yj j q) (n : IHist S) (N : ℕ) (hopen : ∀ m, Within n N m → W.kap m = 1)
    (ha : ∀ m, Below (itree S) n m → m.1 < n.1 + N → 0 < p m) :
    ∃ m, Below (itree S) n m ∧ m.1 = n.1 + N ∧
      (W.P.β j / W.P.β i) ^ N * gap W c r yi yj i j p q n ≤ gap W c r yi yj i j p q m := by
  induction N with
  | zero => exact ⟨n, .refl, rfl, by rw [pow_zero, one_mul]⟩
  | succ N ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih (fun m hm => hopen m ⟨hm.1, by have := hm.2; omega⟩)
      fun m hm hN => ha m hm (by omega)
    obtain ⟨s, hs⟩ := gap_step ho hβi hβj hσi hσj hd hr hp hq (hopen m ⟨h1, by omega⟩)
      (fun s => hopen _ ⟨h1.step (ipar_ich m s), by show m.1 + 1 ≤ _; omega⟩) (ha m h1 (by omega))
    refine ⟨ich m s, h1.step (ipar_ich m s), by show m.1 + 1 = _; omega, le_trans ?_ hs⟩
    have := mul_le_mul_of_nonneg_left h3 (div_pos hβj hβi).le
    rw [pow_succ]; linarith

/-- **The less patient runs out, whatever the risk (PROVED).** Two best plans at the same returns, `i` less patient.
`i` never uses less than `li` and `j` never more than `Bj` after the node. When the ratio at the
node times `(β j / β i) ^ N` is more than these allow, then within fewer than `N` dates some history
brings `i` to a node out of which it carries nothing. Financing is open at every node of that stretch. -/
theorem runs_out_at (ho : InfOK W lbar k) (hβi : 0 < W.P.β i) (hβj : 0 < W.P.β j) (hσi : 1 < W.σ i)
    (hσj : 1 < W.σ j) (hd : 0 ≤ 1 - W.P.δ) (hr : ∀ m, 0 ≤ r m) (hp : BestAt W c r yi i p)
    (hq : BestAt W c r yj j q) (n : IHist S) (N : ℕ) (hopen : ∀ m, Within n N m → W.kap m = 1)
    {li Bj : ℝ} (hli : 0 < li) (hBj : 0 < Bj)
    (h1 : ∀ m, Below (itree S) n m → li ≤ cN (W.house c) r yi i p m)
    (h2 : ∀ m, Below (itree S) n m → cN (W.house c) r yj j q m ≤ Bj)
    (hN : li ^ (-W.σ i) / Bj ^ (-W.σ j) < (W.P.β j / W.P.β i) ^ N * gap W c r yi yj i j p q n) :
    ∃ m, Below (itree S) n m ∧ m.1 < n.1 + N ∧ p m = 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨m, h3, -, h4⟩ := gap_grows ho hβi hβj hσi hσj hd hr hp hq n N hopen fun m hm hmN =>
    lt_of_le_of_ne (hp.limits m).1 (hno m hm hmN).symm
  have h5 : gap W c r yi yj i j p q m ≤ li ^ (-W.σ i) / Bj ^ (-W.σ j) :=
    div_le_div₀ (Real.rpow_nonneg hli.le _)
      (Real.rpow_le_rpow_of_nonpos hli (h1 m h3) (by linarith))
      (Real.rpow_pos_of_pos hBj _) (Real.rpow_le_rpow_of_nonpos (hq.pos m) (h2 m h3) (by linarith))
  linarith

/-- **From any node (PROVED).** The number of dates may depend on the node. Nothing is asked of `j` but a top
on what it uses, so `j` may be an owner who never works. -/
theorem runs_out_from (ho : InfOK W lbar k) (hk : ∀ m, W.kap m = 1) (hβi : 0 < W.P.β i) (hβ : W.P.β i < W.P.β j)
    (hσi : 1 < W.σ i) (hσj : 1 < W.σ j) (hd : 0 ≤ 1 - W.P.δ) (hr : ∀ m, 0 ≤ r m) (hp : BestAt W c r yi i p)
    (hq : BestAt W c r yj j q) {li Bj : ℝ} (hli : 0 < li)
    (h1 : ∀ m, li ≤ cN (W.house c) r yi i p m) (h2 : ∀ m, cN (W.house c) r yj j q m ≤ Bj) (n : IHist S) :
    ∃ m, Below (itree S) n m ∧ p m = 0 := by
  have hg : 1 < W.P.β j / W.P.β i := (one_lt_div hβi).2 hβ
  have hG := gap_pos hp hq n
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (li ^ (-W.σ i) / Bj ^ (-W.σ j) / gap W c r yi yj i j p q n) hg
  obtain ⟨m, h3, -, h4⟩ := runs_out_at ho hβi (hβi.trans hβ) hσi hσj hd hr hp hq n N (fun m _ => hk m) hli
    ((hq.pos n).trans_le (h2 n)) (fun m _ => h1 m) (fun m _ => h2 m) ((div_lt_iff₀ hG).1 hN)
  exact ⟨m, h3, h4⟩

/-- **One number of dates for every node (PROVED).** When both never use less than a floor and never more
than a top, one `N` serves all nodes and all plans in these bounds. Financing needs to be open only within `N`
dates after the node, on all branches. -/
theorem runs_out_soon (hβi : 0 < W.P.β i) (hβ : W.P.β i < W.P.β j)
    (hσi : 1 < W.σ i) (hσj : 1 < W.σ j) (hd : 0 ≤ 1 - W.P.δ) {li Bi lj Bj : ℝ} (hli : 0 < li) (hBi : 0 < Bi)
    (hlj : 0 < lj) (hBj : 0 < Bj) :
    ∃ N : ℕ, ∀ (lbar : ℝ) (k : ℕ) (r : IHist S → ℝ) (yi yj : I → IHist S → ℝ) (p q : IHist S → ℝ), InfOK W lbar k →
      (∀ m, 0 ≤ r m) → BestAt W c r yi i p → BestAt W c r yj j q →
      (∀ m, li ≤ cN (W.house c) r yi i p m ∧ cN (W.house c) r yi i p m ≤ Bi) →
      (∀ m, lj ≤ cN (W.house c) r yj j q m ∧ cN (W.house c) r yj j q m ≤ Bj) →
      ∀ n, (∀ m, Within n N m → W.kap m = 1) → ∃ m, Below (itree S) n m ∧ m.1 < n.1 + N ∧ p m = 0 := by
  have hg : 1 < W.P.β j / W.P.β i := (one_lt_div hβi).2 hβ
  have hb : 0 < Bi ^ (-W.σ i) / lj ^ (-W.σ j) :=
    div_pos (Real.rpow_pos_of_pos hBi _) (Real.rpow_pos_of_pos hlj _)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt
    (li ^ (-W.σ i) / Bj ^ (-W.σ j) / (Bi ^ (-W.σ i) / lj ^ (-W.σ j))) hg
  refine ⟨N, fun lbar k r yi yj p q ho hr hp hq h1 h2 n hopen => ?_⟩
  refine runs_out_at ho hβi (hβi.trans hβ) hσi hσj hd hr hp hq n N hopen hli hBj (fun m _ => (h1 m).1)
    (fun m _ => (h2 m).2) (((div_lt_iff₀ hb).1 hN).trans_le ?_)
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos (by linarith) N).le
  exact div_le_div₀ (Real.rpow_nonneg (hp.pos n).le _)
    (Real.rpow_le_rpow_of_nonpos (hp.pos n) (h1 n).2 (by linarith))
    (Real.rpow_pos_of_pos (hq.pos n) _) (Real.rpow_le_rpow_of_nonpos hlj (h2 n).1 (by linarith))

end Ground

/-! ## How likely it is to go on carrying claims -/

section Chance

variable {x : IHist S → Prop} [DecidablePred x]

/-- The chance of the histories that go on for `d` dates from `m` and meet `x` at every node after `m`, with the
last nodes weighed by `g`. -/
noncomputable def still (x : IHist S → Prop) [DecidablePred x] : ℕ → (IHist S → ℝ) → IHist S → ℝ
  | 0, g, m => g m
  | d + 1, g, m => ∑ s, if x (ich m s) then still x d g (ich m s) else 0

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem still_succ (d : ℕ) (g : IHist S → ℝ) (m : IHist S) :
    still x (d + 1) g m = still x d (fun m => ∑ s, if x (ich m s) then g (ich m s) else 0) m := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    show ∑ s, (if x (ich m s) then still x (d + 1) g (ich m s) else 0) = _
    simp only [ih]; rfl

/-- All histories of `T + d` dates on which `x` holds at every node after date `T`. -/
theorem still_sum (T d : ℕ) (g : IHist S → ℝ) :
    dat (T + d) (open Classical in fun m => if ∀ i, Below (itree S) i m → T < i.1 → x i then g m else 0)
      = dat T (still x d g) := by
  classical
  induction d generalizing g with
  | zero =>
    unfold dat
    refine sum_congr rfl fun h _ => ite_eq_left fun i hi hT => ?_
    rcases CompleteLoopAmendForever.below_rank hi with e | e
    · rw [← e] at hT; exact absurd hT (lt_irrefl _)
    · exact absurd e (by show ¬ i.1 < T + 0; omega)
  | succ d ih =>
    rw [funext fun m => still_succ (x := x) d g m, ← ih, ← Nat.add_assoc, dat_succ]
    unfold dat
    refine sum_congr rfl fun h _ => ?_
    set m : IHist S := ⟨T + d, h⟩
    have hiff : ∀ s, (∀ i, Below (itree S) i (ich m s) → T < i.1 → x i) ↔
        (∀ i, Below (itree S) i m → T < i.1 → x i) ∧ x (ich m s) := fun s => by
      constructor
      · exact fun H => ⟨fun i hi hT => H i (hi.step (ipar_ich m s)) hT,
          H _ .refl (by show T < T + d + 1; omega)⟩
      · rintro ⟨H1, H2⟩ i hi hT
        cases hi with
        | refl => exact H2
        | @step i' _ hb hp =>
          have : i' = m := (Option.some.inj ((ipar_ich m s).symm.trans hp)).symm
          subst this
          exact H1 i hb hT
    by_cases hm : ∀ i, Below (itree S) i m → T < i.1 → x i
    · dsimp only
      rw [ite_eq_left hm]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : x (ich m s)
      · rw [ite_eq_left hs, ite_eq_left ((hiff s).2 ⟨hm, hs⟩)]
      · rw [ite_eq_right hs, ite_eq_right fun H => hs ((hiff s).1 H).2]
    · dsimp only
      rw [ite_eq_right hm]
      exact sum_eq_zero fun s _ => ite_eq_right fun H => hm ((hiff s).1 H).1

theorem still_le (ho : InfOK W lbar k) (d : ℕ) (m : IHist S) :
    0 ≤ still x d W.pr m ∧ still x d W.pr m ≤ W.pr m := by
  induction d generalizing m with
  | zero => exact ⟨(ho.pr_pos m).le, le_rfl⟩
  | succ d ih =>
    refine ⟨sum_nonneg fun s _ => ?_, ?_⟩
    · split_ifs
      · exact (ih _).1
      · exact le_rfl
    · rw [← ho.pr_sum m]
      refine sum_le_sum fun s _ => ?_
      split_ifs
      · exact (ih _).2
      · exact (ho.pr_pos _).le

/-- One node within reach where `x` fails takes away the chance `ε ^ N` at least. -/
theorem still_hit (ho : InfOK W lbar k) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hε : ∀ m s, ε * W.pr m ≤ W.pr (ich m s)) (N : ℕ) {n m : IHist S} (hb : Below (itree S) n m)
    (hn : n.1 < m.1) (hN : m.1 ≤ n.1 + N) (hx : ¬ x m) :
    still x N W.pr n ≤ (1 - ε ^ N) * W.pr n := by
  classical
  induction N generalizing n with
  | zero => omega
  | succ N ih =>
    -- the first step towards the node
    obtain ⟨s, hs⟩ : ∃ s, Below (itree S) (ich n s) m := by
      clear ih hN hx
      induction hb with
      | refl => exact absurd hn (lt_irrefl _)
      | @step i m hi hp ih2 =>
        rcases CompleteLoopAmendForever.below_rank hi with e | e
        · subst e
          obtain ⟨s, rfl⟩ := ich_of_par hp
          exact ⟨s, .refl⟩
        · obtain ⟨s, hs⟩ := ih2 e
          exact ⟨s, hs.step hp⟩
    have hP := ho.pr_pos (ich n s)
    have h2 : (if x (ich n s) then still x N W.pr (ich n s) else 0) ≤ (1 - ε ^ N) * W.pr (ich n s) := by
      have h3 : 0 ≤ 1 - ε ^ N := sub_nonneg.2 (pow_le_one₀ h0 h1)
      rcases CompleteLoopAmendForever.below_rank hs with e | e
      · rw [ite_eq_right (by rw [← e]; exact hx)]
        exact mul_nonneg h3 hP.le
      · split_ifs
        · exact ih hs e (by have : (ich n s).1 = n.1 + 1 := rfl; omega)
        · exact mul_nonneg h3 hP.le
    have h4 : still x (N + 1) W.pr n ≤ ∑ s', (W.pr (ich n s') - if s' = s then ε ^ N * W.pr (ich n s) else 0) := by
      refine sum_le_sum fun s' _ => ?_
      by_cases e : s' = s
      · subst e; rw [ite_eq_left rfl]; linarith
      · rw [ite_eq_right e, sub_zero]
        split_ifs
        · exact (still_le ho N _).2
        · exact (ho.pr_pos _).le
    rw [sum_sub_distrib, ho.pr_sum, sum_ite_eq' univ s, ite_eq_left (mem_univ s)] at h4
    have h5 := mul_le_mul_of_nonneg_left (hε n s) (pow_nonneg h0 N)
    rw [pow_succ]; linarith

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem still_mono (d : ℕ) {f g : IHist S → ℝ} (h : ∀ m, f m ≤ g m) (m : IHist S) :
    still x d f m ≤ still x d g m := by
  induction d generalizing m with
  | zero => exact h m
  | succ d ih =>
    refine sum_le_sum fun s _ => ?_
    split_ifs
    · exact ih _
    · exact le_rfl

theorem still_mul (d : ℕ) (e : ℝ) (f : IHist S → ℝ) (m : IHist S) :
    still x d (fun m => e * f m) m = e * still x d f m := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    show ∑ s, _ = e * ∑ s, _
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    split_ifs
    · exact ih _
    · rw [mul_zero]

theorem still_add (d e : ℕ) (f : IHist S → ℝ) (m : IHist S) :
    still x (d + e) f m = still x d (still x e f) m := by
  induction d generalizing m with
  | zero => rw [Nat.zero_add]; rfl
  | succ d ih =>
    rw [Nat.succ_add]
    exact sum_congr rfl fun s _ => by rw [ih]

/-- The bound for one stretch gives the bound for `q` of them. -/
theorem still_pow {a : ℝ} (ha : 0 ≤ a) {N : ℕ}
    (h : ∀ m, still x N W.pr m ≤ a * W.pr m) (q : ℕ) (m : IHist S) :
    still x (q * N) W.pr m ≤ a ^ q * W.pr m := by
  induction q generalizing m with
  | zero => rw [Nat.zero_mul, pow_zero, one_mul]; exact le_rfl
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_comm, still_add]
    refine (still_mono N ih m).trans ?_
    rw [still_mul, pow_succ]
    have := mul_le_mul_of_nonneg_left (h m) (pow_nonneg ha q)
    linarith

/-- **To go on meeting `x` for long is unlikely (PROVED).** Every shock has a chance of at least `ε` after every
history. After every node some history fails `x` within `N` dates. Then after any date `T` the chance to meet `x` at every node
of the next `q N` dates is at most `(1 - ε^N)^q`. The left side is a finite sum over histories. -/
theorem unlikely [Nonempty S] (ho : InfOK W lbar k) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
    (hε : ∀ m s, ε * W.pr m ≤ W.pr (ich m s)) {N : ℕ}
    (hx : ∀ n, ∃ m, Below (itree S) n m ∧ n.1 < m.1 ∧ m.1 ≤ n.1 + N ∧ ¬ x m) (T q : ℕ) :
    dat (T + q * N) (open Classical in fun m => if ∀ i, Below (itree S) i m → T < i.1 → x i then W.pr m else 0)
      ≤ (1 - ε ^ N) ^ q := by
  rw [still_sum]
  have h2 : ∀ m, still x N W.pr m ≤ (1 - ε ^ N) * W.pr m := fun n => by
    obtain ⟨m, h3, h4, h5, h6⟩ := hx n
    exact still_hit ho h0 h1 hε N h3 h4 h5 h6
  refine (sum_le_sum fun h _ => still_pow (sub_nonneg.2 (pow_le_one₀ h0 h1)) h2 q ⟨T, h⟩).trans ?_
  rw [← mul_sum]
  have h7 : dat T W.pr = 1 := by
    have hch : CompleteLoopTreeRangeInfinite.IChance W.kap W.pr 1 :=
      { p_pos := ho.pr_pos
        p_root := ho.pr_root
        p_sum := ho.pr_sum
        close := fun n => by
          rw [one_mul, ← ho.pr_sum n]
          refine sum_le_sum fun s _ => ?_
          split_ifs
          · exact (ho.pr_pos _).le
          · exact le_rfl }
    exact CompleteLoopTreeRangeInfinite.dat_p hch T
  show _ * dat T W.pr ≤ _
  rw [h7, mul_one]

end Chance

/-! ## Any equilibrium with limits on what is held -/

section Limits

variable {s : I → IHist S → ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ} {m0 M ch : ℝ}

/-- Counted from its limit, a household's plan is a best plan at the incomes that the limit leaves. The limit may
be on loans (`s` above zero) or a lock (`s` below zero). -/
theorem plan_from_limit (h : AllocF W s c z a) (j : I) :
    BestAt W c (W.r c z) (lift (itree S) s (W.r c z) (W.y c z)) j (fun n => a j n + s j n) := by
  have hcl : ∀ (b : IHist S → ℝ) n, cN (W.house c) (W.r c z)
      (lift (itree S) s (W.r c z) (W.y c z)) j (fun n => b n + s j n) n
      = cN (W.house c) (W.r c z) (W.y c z) j b n := fun b n =>
    cN_lift (T := W.house c) (a := fun _ => b) j n
  refine ⟨h.limits j, fun n => by rw [hcl]; exact h.pos j n, fun b hb hb0 ε hε => ?_⟩
  have e : b = fun n => (b n - s j n) + s j n := by funext n; ring
  have hv : ∀ (b : IHist S → ℝ) N, valN (atNum (W.house c) (W.r c z)
      (lift (itree S) s (W.r c z) (W.y c z))) 0 j (fun n => b n + s j n) N
      = valN (W.at c z (W.y c z)) 0 j b N := fun b N => dsum_congr fun n _ => by
    show _ * crraE _ (cN (W.house c) (W.r c z)
      (lift (itree S) s (W.r c z) (W.y c z)) j (fun n => b n + s j n) n) = _
    rw [hcl]; rfl
  rw [e]
  simp only [hv]
  refine h.best j _ (by rw [← e]; exact hb) (fun n => ?_) ε hε
  rw [← hcl, ← e]; exact hb0 n

/-- **A top on what one household uses (PROVED).** All of them together use no more than what is there. -/
theorem meal_top (h : AllocF W s c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (j : I) (n : IHist S) :
    cN (W.house c) (W.r c z) (W.y c z) j (a j) n ≤ W.prod.top M + M := by
  have hK : ∑ j, ain (W.house c) j (a j) n = kN (W.full c) plain z n := by
    unfold kN
    rcases hp : (W.full c).tr.par n with _ | i
    · have e : ∀ l, ain (W.house c) l (a l) n = W.x0 l * W.P.K0 := fun l => by
        unfold ain; rw [show (W.house c).tr.par n = none from hp]; rfl
      simp only [e]
      rw [← sum_mul, show ∑ l, W.x0 l = 1 from hfull.x0_sum, one_mul]; rfl
    · have e : ∀ l, ain (W.house c) l (a l) n = a l i := fun l => by
        unfold ain; rw [show (W.house c).tr.par n = some i from hp]
      simp only [e]
      exact (h.clear i).symm
  have hk := kN_plain (V := W.full c) (ψ := fun _ => m0) (M := M) fun n _ => hband n
  have hs := spN_plain (V := W.full c) (ψ := fun _ => m0) (M := M) fun n _ => hband n
  have hKp : 0 < kN (W.full c) plain z n := by rw [← hk]; exact kN_pos hfull z n
  have hKM : kN (W.full c) plain z n ≤ M := by rw [← hk]; exact (kN_mem hfull z n).2
  have h1 := single_le_sum (f := fun j => cN (W.house c) (W.r c z) (W.y c z) j (a j) n)
    (fun i _ => (h.pos i n).le) (mem_univ j)
  have e : ∑ j, cN (W.house c) (W.r c z) (W.y c z) j (a j) n
      = capI (W.full c) plain z n + wgN (W.full c) plain z n - z n 0 := by
    unfold cN
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hK, ← h.clear]
    show capI (W.full c) plain z n / kN (W.full c) plain z n * kN (W.full c) plain z n
      + ∑ j, W.lab j n * wgN (W.full c) plain z n - _ = _
    rw [div_mul_cancel₀ _ hKp.ne', ← sum_mul, W.keep.lab_sum hfull.ℓ_sum n, one_mul]
  have hY := yN_pos hfull hzB n
  have h5 := (spN_bounds hfull hzB n (hzB n).2.2.2).1
  have h6 := (rnN_bounds hfull hzB n).2
  have h7 := mul_nonneg (hfull.lam_nonneg n) hY.le
  have h8 := mul_le_mul_of_nonneg_right hfull.mreg.shares hY.le
  have h9 := (hfull.mreg.Y_le_top (cap_pos hfull hzB n) hKp).trans (hfull.mreg.top_mono hKp hKM)
  have h10 := mul_nonneg hfull.δ_nonneg hKp.le
  have h11 := hfull.ψ_pos n
  have ey : yN (W.full c) (hold (fun _ => m0) M) z n = yN (W.full c) plain z n := by unfold yN; rw [hk]
  have er : rnN (W.full c) (hold (fun _ => m0) M) z n = rnN (W.full c) plain z n := by unfold rnN; rw [hk]
  rw [hs] at h5
  rw [ey, er] at h6
  rw [ey] at h7 h8
  change yN (W.full c) plain z n ≤ W.prod.top M at h9
  have h12 := (hband n).1
  refine h1.trans ?_
  rw [e]
  unfold capI wgN iN
  linarith

/-- **A floor on what one household uses (PROVED)**, when its income stays above `w > 0`. The proof is the one of
`CompleteLoopOutcomes.even_floor`, for any best plan. -/
theorem plan_floor (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {r : IHist S → ℝ} {y : I → IHist S → ℝ}
    {j : I} {f : IHist S → ℝ} (h : BestAt W c r y j f)
    (hr : ∀ n, 0 ≤ r n) {w : ℝ} (hw0 : 0 < w) (hw : ∀ n, w ≤ y j n) (n : IHist S) :
    w * (1 - W.P.β j) ^ (1 / (W.σ j - 1)) ≤ cN (W.house c) r y j f n := by
  classical
  set σ := W.σ j with hσd
  set β := W.P.β j with hβd
  have hσ1 : 1 < σ := b.σ_gt_one j
  have hs : 0 < σ - 1 := by linarith
  have hβ : 0 < β := b.reg.β_pos j
  have hβ1 : β < 1 := b.β_lt_one j
  have h1β : 0 < 1 - β := by linarith
  set ca := cN (W.house c) r y j f with hca
  have hcap : ∀ m, 0 < ca m := h.pos
  set p : IHist S → ℝ := fun m => if Below (itree S) n m then 0 else f m with hp
  set cp := cN (W.house c) r y j p with hcp
  have hp0 : ∀ m, 0 ≤ p m := fun m => by
    rw [hp]; dsimp only; split_ifs
    · exact le_rfl
    · exact (h.limits m).1
  have hx : ∀ m, 0 ≤ ain (W.house c) j p m := fun m => by
    unfold ain
    rcases (W.house c).tr.par m with _ | i
    · exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
    · exact hp0 i
  have hin : ∀ m, Below (itree S) n m → w ≤ cp m := fun m hb => by
    have e : p m = 0 := ite_eq_left hb
    show w ≤ r m * ain (W.house c) j p m + y j m - p m
    rw [e, sub_zero]
    linarith [hw m, mul_nonneg (hr m) (hx m)]
  have hainq : ∀ m, ¬ Below (itree S) n m → ain (W.house c) j p m = ain (W.house c) j f m := by
    intro m hb
    unfold ain
    rcases hm : (W.house c).tr.par m with _ | i
    · rfl
    · exact ite_eq_right fun hi => hb (hi.step hm)
  have hout : ∀ m, ¬ Below (itree S) n m → cp m = ca m := fun m hb => by
    rw [hcp, hca]; unfold cN
    rw [hainq m hb, show p m = f m from ite_eq_right hb]
  have hcpp : ∀ m, 0 < cp m := fun m => by
    by_cases hb : Below (itree S) n m
    · exact hw0.trans_le (hin m hb)
    · rw [hout m hb]; exact hcap m
  have hlim : Limits (W.house c) j p := fun m => by
    refine ⟨hp0 m, fun h0 => ?_⟩
    by_cases hb : Below (itree S) n m
    · rw [show p m = 0 from ite_eq_left hb]
      exact mul_nonneg (show (0 : ℝ) ≤ 1 - W.P.δ by linarith [b.δ_lt_one]) (hx m)
    · rw [show p m = f m from ite_eq_right hb, hainq m hb]; exact (h.limits m).2 h0
  have hcr : ∀ x, crraUtility σ x = 1 / (σ - 1) - x ^ (1 - σ) / (σ - 1) := fun x => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]
  have hπ : ∀ m, 0 < β ^ m.1 * W.pr m := fun m => mul_pos (pow_pos hβ _) (ho.pr_pos m)
  have hval : ∀ q, (∀ m, 0 < cN (W.house c) r y j q m) → ∀ N,
      valN (atNum (W.house c) r y) 0 j q N = dsum N fun m => β ^ m.1 * W.pr m
        * crraUtility σ (cN (W.house c) r y j q m) := fun q hq N => dsum_congr fun m _ => by
    show β ^ m.1 * W.pr m * crraE σ (cN (W.house c) r y j q m) = _
    rw [crraE_eq (hq m)]
  set B := w ^ (1 - σ) with hB
  have hB0 : 0 < B := Real.rpow_pos_of_pos hw0 _
  have hπn := hπ n
  -- the weight of the node itself
  have key : ca n ^ (1 - σ) ≤ B / (1 - β) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, h1, h2⟩ := ((h.best p hlim hcpp (ε * (β ^ n.1 * W.pr n) / (σ - 1))
      (div_pos (mul_pos hε hπn) hs)).and (eventually_gt_atTop n.1)).exists
    rw [hval p hcpp, hval f hcap] at h1
    have h3 : dsum N (fun m => (if m = n then β ^ n.1 * W.pr n * ca n ^ (1 - σ) else 0)
        - B * if Below (itree S) n m then β ^ m.1 * W.pr m else 0)
        ≤ dsum N fun m => (σ - 1) * (β ^ m.1 * W.pr m * crraUtility σ (cp m)
          - β ^ m.1 * W.pr m * crraUtility σ (ca m)) := by
      refine dsum_mono' (fun m => ?_) N
      have e : (σ - 1) * (β ^ m.1 * W.pr m * crraUtility σ (cp m)
          - β ^ m.1 * W.pr m * crraUtility σ (ca m))
          = β ^ m.1 * W.pr m * (ca m ^ (1 - σ) - cp m ^ (1 - σ)) := by
        rw [hcr, hcr]; field_simp; ring
      rw [e]
      by_cases hb : Below (itree S) n m
      · have h4 : cp m ^ (1 - σ) ≤ B :=
          Real.rpow_le_rpow_of_nonpos hw0 (hin m hb) (by linarith)
        have h5 := mul_le_mul_of_nonneg_left h4 (hπ m).le
        have h6 := mul_pos (hπ m) (Real.rpow_pos_of_pos (hcap m) (1 - σ))
        rw [ite_eq_left hb]
        split_ifs with hmn
        · subst hmn; linarith
        · linarith
      · have hmn : m ≠ n := fun h => hb (h ▸ .refl)
        rw [ite_eq_right hb, ite_eq_right hmn, hout m hb]; simp
    have h4 : dsum N (fun m => (if m = n then β ^ n.1 * W.pr n * ca n ^ (1 - σ) else 0)
        - B * if Below (itree S) n m then β ^ m.1 * W.pr m else 0)
        = β ^ n.1 * W.pr n * ca n ^ (1 - σ) - B * CompleteLoopAmendForever.subsum n N fun k => β ^ k.1 * W.pr k := by
      unfold CompleteLoopAmendForever.subsum
      rw [← dsum_cmul]
      have e : dsum N (fun m => if m = n then β ^ n.1 * W.pr n * ca n ^ (1 - σ) else 0)
          = β ^ n.1 * W.pr n * ca n ^ (1 - σ) := by
        rw [dsum_eq, sum_eq_single n.1]
        · rw [dat_one rfl _ fun k _ hne => ite_eq_right hne, ite_eq_left rfl]
        · intro t _ ht
          exact sum_eq_zero fun v _ => ite_eq_right fun e => ht (congrArg Sigma.fst e)
        · intro ht; exact absurd (mem_range.2 h2) ht
      nth_rw 2 [← e]
      unfold dsum
      simp only [sum_sub_distrib]
    have h5 := CompleteLoopOutcomes.subsum_sharp (chance_of ho) hβ1 n N
    have h6 : 0 ≤ β ^ max N n.1 * W.pr n / (1 - β) :=
      div_nonneg (mul_nonneg (pow_nonneg hβ.le _) (ho.pr_pos n).le) h1β.le
    have h7 : CompleteLoopAmendForever.subsum n N (fun k => β ^ k.1 * W.pr k) ≤ β ^ n.1 * W.pr n / (1 - β) := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 hB0.le
    have h9 : dsum N (fun m => (σ - 1) * (β ^ m.1 * W.pr m * crraUtility σ (cp m)
          - β ^ m.1 * W.pr m * crraUtility σ (ca m))) ≤ ε * (β ^ n.1 * W.pr n) := by
      rw [dsum_cmul]
      have e : dsum N (fun m => β ^ m.1 * W.pr m * crraUtility σ (cp m)
          - β ^ m.1 * W.pr m * crraUtility σ (ca m))
          = dsum N (fun m => β ^ m.1 * W.pr m * crraUtility σ (cp m))
            - dsum N fun m => β ^ m.1 * W.pr m * crraUtility σ (ca m) := by
        unfold dsum; simp only [sum_sub_distrib]
      rw [e]
      have h10 : dsum N (fun m => β ^ m.1 * W.pr m * crraUtility σ (cp m))
            - dsum N (fun m => β ^ m.1 * W.pr m * crraUtility σ (ca m))
          ≤ ε * (β ^ n.1 * W.pr n) / (σ - 1) := by linarith [h1]
      have h11 := mul_le_mul_of_nonneg_left h10 hs.le
      rwa [mul_div_cancel₀ _ hs.ne'] at h11
    rw [h4] at h3
    have h12 : β ^ n.1 * W.pr n * ca n ^ (1 - σ) ≤ β ^ n.1 * W.pr n * (B / (1 - β) + ε) := by
      have e : B * (β ^ n.1 * W.pr n / (1 - β)) = β ^ n.1 * W.pr n * (B / (1 - β)) := by ring
      rw [e] at h8
      linarith
    exact le_of_mul_le_mul_left h12 hπn
  by_contra hlt
  push Not at hlt
  have h5 := Real.rpow_lt_rpow_of_neg (hcap n) hlt (by linarith : 1 - σ < 0)
  rw [Real.mul_rpow hw0.le (Real.rpow_nonneg h1β.le _), ← Real.rpow_mul h1β.le,
    show 1 / (σ - 1) * (1 - σ) = -1 by field_simp; ring, Real.rpow_neg_one, ← div_eq_mul_inv] at h5
  exact absurd key (not_le.2 h5)

omit [Fintype S] in
/-- The return is at least what is left of capital after wear. -/
theorem ret_left (b : VoteBase W.toVData lbar) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (n : IHist S) :
    1 - W.P.δ ≤ W.r c z n := by
  have h1 := (ret_mem hfull hzB (lt_min (hfull.ψ_pos n) b.reg.K0_pos) (fun l => ?_) n).1
  · rwa [(nums_hold_plain (V := W.full c) fun n _ => hband n).1] at h1
  · unfold kFl
    rcases (W.full c).tr.par l with _ | m
    · exact min_le_right _ _
    · exact min_le_left _ _

omit [Fintype S] in
theorem below_child {n m : IHist S} {v : S} (h : Below (itree S) (ich n v) m) : Below (itree S) n m := by
  induction h with
  | refl => exact Below.refl.step (ipar_ich n v)
  | step _ hp ih => exact ih.step hp

/-- What `i` uses never falls under a floor, and nobody uses more than the top. -/
theorem limit_bounds (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : AllocF W s c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (l : I) (n : IHist S) :
    (∀ w, 0 < w → (∀ n, w ≤ lift (itree S) s (W.r c z) (W.y c z) l n) →
      w * (1 - W.P.β l) ^ (1 / (W.σ l - 1)) ≤ cN (W.house c) (W.r c z)
        (lift (itree S) s (W.r c z) (W.y c z)) l (fun n => a l n + s l n) n) ∧
    cN (W.house c) (W.r c z) (lift (itree S) s (W.r c z) (W.y c z)) l
      (fun n => a l n + s l n) n ≤ W.prod.top M + M :=
  ⟨fun _ hw0 hw => plan_floor b ho (plan_from_limit h l) (fun n =>
      (by linarith [b.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans (ret_left b hfull hzB hband n)) hw0 hw n,
    (le_of_eq (cN_lift (T := W.house c) (a := a) l n)).trans (meal_top h hfull hzB hband l n)⟩

/-- **The less patient comes back to its limit, whatever the risk (PROVED).** Financing is always open, and the income of
`i` after its limit stays above zero. `i` is less patient than `j`. Curvature may differ, and `j` may be an owner who
never works. After every node some history ends where `i` holds exactly its limit. The number of dates may depend on the
node. -/
theorem back_from [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : AllocF W s c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    {i j : I} (hβ : W.P.β i < W.P.β j) {w : ℝ} (hw0 : 0 < w)
    (hi : ∀ n, w ≤ lift (itree S) s (W.r c z) (W.y c z) i n) (n : IHist S) :
    ∃ m, Below (itree S) n m ∧ n.1 < m.1 ∧ a i m = -s i m := by
  obtain ⟨v⟩ := ‹Nonempty S›
  have hd : 0 < 1 - W.P.δ := by linarith [b.δ_lt_one]
  have hB := limit_bounds b ho h hfull hzB hband
  obtain ⟨m, h1, h2⟩ := runs_out_from ho hk (b.reg.β_pos i) hβ (b.σ_gt_one i) (b.σ_gt_one j) hd.le
    (fun m => hd.le.trans (ret_left b hfull hzB hband m)) (plan_from_limit h i) (plan_from_limit h j)
    (mul_pos hw0 (Real.rpow_pos_of_pos (by linarith [b.β_lt_one i]) _))
    (fun m => (hB i m).1 w hw0 hi) (fun m => (hB j m).2) (ich n v)
  have e : (ich n v).1 = n.1 + 1 := rfl
  refine ⟨m, below_child h1, ?_, by linarith⟩
  rcases CompleteLoopAmendForever.below_rank h1 with e' | e'
  · have := congrArg Sigma.fst e'; omega
  · omega

/-- What is said below: one number of dates for every node, and the chance to stay away from `x`. -/
def ComesBack (W : VInf S I κ J) (f x : IHist S → ℝ) : Prop :=
  ∃ N : ℕ, (∀ n, ∃ m, Below (itree S) n m ∧ n.1 < m.1 ∧ m.1 ≤ n.1 + N ∧ f m = x m) ∧
    ∀ ε, 0 ≤ ε → ε ≤ 1 → (∀ m v, ε * W.pr m ≤ W.pr (ich m v)) → ∀ T q,
      dat (T + q * N) (open Classical in fun m =>
        if ∀ l, Below (itree S) l m → T < l.1 → f l ≠ x l then W.pr m else 0) ≤ (1 - ε ^ N) ^ q

/-- **One number of dates for all nodes, and how likely it is to stay away (PROVED).** Financing is always open, and in
this equilibrium both households have an income after their limit that stays above zero. `i` is less patient than `j`.
Curvature may differ. Then one number `N` of dates serves all nodes: after every node some history of at most
`N` dates ends where `i` holds exactly its limit. When every shock has a chance of at least `ε` after every history,
the chance that `i` stays away from its limit for the `q N` dates after a date is at most `(1 - ε^N)^q`. -/
theorem back_to_limit [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : AllocF W s c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    {i j : I} (hβ : W.P.β i < W.P.β j) {w : ℝ} (hw0 : 0 < w)
    (hi : ∀ n, w ≤ lift (itree S) s (W.r c z) (W.y c z) i n)
    (hj : ∀ n, w ≤ lift (itree S) s (W.r c z) (W.y c z) j n) :
    ComesBack W (a i) (fun n => -s i n) := by
  classical
  have hd : 0 < 1 - W.P.δ := by linarith [b.δ_lt_one]
  have hr := fun n => hd.le.trans (ret_left b hfull hzB hband n)
  have pl := plan_from_limit h
  have hfl := fun l hl n => (limit_bounds b ho h hfull hzB hband l n).1 w hw0 hl
  have htop := fun l n => (limit_bounds b ho h hfull hzB hband l n).2
  have hp : ∀ l, 0 < w * (1 - W.P.β l) ^ (1 / (W.σ l - 1)) := fun l =>
    mul_pos hw0 (Real.rpow_pos_of_pos (by linarith [b.β_lt_one l]) _)
  have r0 : IHist S := ⟨0, Fin.elim0⟩
  have hB : 0 < W.prod.top M + M := (hp i).trans_le ((hfl i hi r0).trans (htop i r0))
  obtain ⟨N, hN⟩ := runs_out_soon (S := S) (W := W) (c := c) (b.reg.β_pos i) hβ (b.σ_gt_one i) (b.σ_gt_one j) hd.le
    (hp i) hB (hp j) hB
  have key : ∀ n, ∃ m, Below (itree S) n m ∧ n.1 < m.1 ∧ m.1 ≤ n.1 + N ∧ a i m = -s i m := fun n => by
    obtain ⟨v⟩ := ‹Nonempty S›
    obtain ⟨m, h1, h2, h3⟩ := hN lbar k _ _ _ _ _ ho hr (pl i) (pl j) (fun m => ⟨hfl i hi m, htop i m⟩)
      (fun m => ⟨hfl j hj m, htop j m⟩) (ich n v) fun m _ => hk m
    have e : (ich n v).1 = n.1 + 1 := rfl
    have h4 : (ich n v).1 ≤ m.1 := by
      rcases CompleteLoopAmendForever.below_rank h1 with e | e
      · rw [e]
      · exact e.le
    have h5 := below_child h1
    exact ⟨m, h5, by omega, by omega, by linarith⟩
  refine ⟨N, key, fun ε h0 h1 hε T q => ?_⟩
  exact unlikely (x := fun l => a i l ≠ -s i l) ho h0 h1 hε (fun n => by
    obtain ⟨m, h1, h2, h3, h4⟩ := key n
    exact ⟨m, h1, h2, h3, not_not.2 h4⟩) T q

/-! ## The core: it holds no claims again and again -/

omit [Fintype S] [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
theorem lift_none (r : IHist S → ℝ) (y : I → IHist S → ℝ) :
    lift (itree S) (fun _ _ => 0) r y = y := by
  funext j n
  unfold lift bef
  rcases (itree S).par n with _ | i <;> simp

section Core

variable [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
  (h : W.VoteEq c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
  (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hc : 0 < c) (hcap : ∀ n, c ≤ z n 1) {i j : I} (hβ : W.P.β i < W.P.β j)
include b ho hk h hfull hzB hband hc hcap hβ

omit [Fintype S] [Nonempty S] ho hk h hzB hc hcap hβ in
theorem capital_pos (n : IHist S) : 0 < kN (W.full c) plain z n := by
  unfold kN
  rcases (W.full c).tr.par n with _ | p
  · exact b.reg.K0_pos
  · exact (hfull.ψ_pos p).trans_le (hband p).1

/-- **A less patient worker holds nothing again and again, whatever the risk (PROVED).** Votes and levies as in the core, on
any tree of shocks, with financing open. After every node some history ends where a worker who is less patient than
somebody else carries no claims. The other may be an owner who never works, and curvature may differ. -/
theorem holds_nothing_again (hi : 0 < W.ℓ i) (n : IHist S) :
    ∃ m, Below (itree S) n m ∧ n.1 < m.1 ∧ a i m = 0 := by
  have hF := ((zero_is_core_inf b.reg.K0_pos b.x0_nonneg (capital_pos b hfull hband)).2 h).toAllocF
  obtain ⟨w, hw0, hw⟩ := CompleteLoopAmendForever.income_floor b ho (hfull.ψ_pos n) hc hF.split_mem
    (fun n => (hband n).1) hcap i hi
  obtain ⟨m, h1, h2, h3⟩ := back_from b ho hk hF hfull hzB hband hβ hw0
    (fun n => by rw [lift_none]; exact hw n) n
  exact ⟨m, h1, h2, by simpa using h3⟩

/-- **And within a fixed number of dates, with a chance that can be bounded (PROVED)**, when both work. -/
theorem worker_comes_back (hi : 0 < W.ℓ i) (hj : 0 < W.ℓ j) : ComesBack W (a i) (fun _ => 0) := by
  have hF := ((zero_is_core_inf b.reg.K0_pos b.x0_nonneg (capital_pos b hfull hband)).2 h).toAllocF
  have hm0 : 0 < m0 := hfull.ψ_pos ⟨0, Fin.elim0⟩
  obtain ⟨w, hw0, hw⟩ := CompleteLoopAmendForever.income_floor b ho hm0 hc hF.split_mem
    (fun n => (hband n).1) hcap i hi
  obtain ⟨w', hw0', hw'⟩ := CompleteLoopAmendForever.income_floor b ho hm0 hc hF.split_mem
    (fun n => (hband n).1) hcap j hj
  have := back_to_limit b ho hk hF hfull hzB hband hβ (lt_min hw0 hw0')
    (fun n => by rw [lift_none]; exact (min_le_left _ _).trans (hw n))
    (fun n => by rw [lift_none]; exact (min_le_right _ _).trans (hw' n))
  rwa [show (fun _ : IHist S => -(0 : ℝ)) = fun _ => 0 from funext fun _ => neg_zero] at this

end Core

/-- **With equal patience it is false (NEGATIVE).** Two households or more, in proportion, with the same patience and
curvature. Each carries claims at every node of every vote equilibrium, whatever the risk. So the gap in
patience cannot be dropped. -/
theorem equal_patience_holds_NEGATIVE [Nonempty S] [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hA : CompleteLoopOneOutcome.InProportion W.toVData) (h : W.VoteEq c z a) (hz : ∀ n, 0 < z n 0) (n : IHist S) (j : I) :
    0 < a j n := by
  obtain ⟨v⟩ := ‹Nonempty S›
  have hℓ : 0 < W.ℓ j := (b.able j).elim id fun h => by rwa [hA.own j] at h
  have h1 := CompleteLoopOneOutcome.alike_share b ho hA h (ich n v) j
  have h2 : ain (W.house c) j (a j) (ich n v) = a j n :=
    CompleteLoopLongShareRisk.ain_par (show (itree S).par (ich n v) = some n from ipar_ich n v) _
  have h3 : kN (W.full c) plain z (ich n v) = z n 0 := by
    unfold kN; rw [show (W.full c).tr.par (ich n v) = some n from ipar_ich n v]; rfl
  rw [h2, h3] at h1
  rw [h1]; exact mul_pos hℓ (hz n)

open CompleteLoopGrant in
/-- **A grant that may be sold is sold off again, whatever the risk (PROVED).** Everybody gets an equal grant each date. After every
node some history of at most `N` dates ends where a household who is less patient than another carries no claims, whatever its labour is. -/
theorem grant_sold_again [Nonempty S] [Nonempty I] {D : VData I κ J} {θ : ℝ} (b : GrantBase D lbar θ)
    (hW : W.toVData = grantD D θ) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1) (h : W.VoteEq c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hc : 0 < c) (hcap : ∀ n, c ≤ z n 1) {i j : I}
    (hβ : D.P.β i < D.P.β j) : ComesBack W (a i) (fun _ => 0) := by
  have b' : VoteBase W.toVData lbar := hW ▸ grant_base b
  have hℓ : ∀ l, 0 < W.ℓ l := fun l => by
    have e : W.ℓ l = (grantD D θ).ℓ l := by rw [← hW]
    rw [e]; exact grant_part_pos b.mreg.ω_pos b.ℓ_nonneg b.grant_pos l
  have e : W.P = D.P := by
    have : W.P = (grantD D θ).P := by rw [← hW]
    exact this
  exact worker_comes_back b' ho hk h hfull hzB hband hc hcap (by rw [e]; exact hβ) (hℓ i) (hℓ j)

/-! ## Small loans and the lock -/

/-- **With small loans the less patient comes back to owing all it may (PROVED)**, whatever the risk.
`CompleteLoopBorrowForever.small_limit_data` gives equilibria that meet all the conditions here. -/
theorem owes_all_again [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (h : VoteEqF W s c z a) (hs : LoanOK (W.full c) lbar M m0 4 (fun _ => m0) s) (hc : 0 < c) (hm : m0 ≤ W.P.K0)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) {i j : I} (hβ : W.P.β i < W.P.β j) (hi : 0 < W.ℓ i) (hj : 0 < W.ℓ j) :
    ComesBack W (a i) (fun n => -s i n) := by
  have hm0 : 0 < m0 := hfull.ψ_pos ⟨0, Fin.elim0⟩
  have hc' : 0 < min c (capTot W.P) := lt_min hc (capTot_pos b.reg)
  have hY := b.mreg.Y_pos hc' hm0
  have hw := sub_pos.2 b.wage_ok
  have low : ∀ l, 0 < W.ℓ l → ∀ n, W.lq * W.ℓ l * ((W.prod.ω - (1 - W.tlo) * lbar)
      * W.prod.Y (min c (capTot W.P)) m0) / 2 ≤ lift (itree S) s (W.r c z) (W.y c z) l n := fun l hl n => by
    have h1 := lift_low hfull hzB hs (by norm_num) hm0 (kFl_ge hfull hm) l n
    rw [(nums_hold_plain (V := W.full c) fun n _ => hband n).1] at h1
    have h2 : (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y (min c (capTot W.P)) m0
        ≤ (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y (cFl (W.full c) n) (kFl (W.full c) (fun _ => m0) n) := by
      refine mul_le_mul_of_nonneg_left (b.mreg.Y_mono hc' ?_ hm0 (kFl_ge hfull hm n)) hw.le
      unfold cFl
      rcases (W.full c).tr.par n with _ | i
      · exact min_le_right _ _
      · exact min_le_left _ _
    have h3 := mul_le_mul (W.keep.lab_low l n) h2 (mul_pos hw hY).le
      ((mul_pos W.keep.lq_pos hl).le.trans (W.keep.lab_low l n))
    have h4 := hs.nonneg l n
    refine le_trans ?_ h1
    have h5 : (W.full c).lab l n * (((W.full c).prod.ω - (1 - (W.full c).tlo) * lbar)
        * (W.full c).prod.Y (cFl (W.full c) n) (kFl (W.full c) (fun _ => m0) n))
        = W.lab l n * ((W.prod.ω - (1 - W.tlo) * lbar)
        * W.prod.Y (cFl (W.full c) n) (kFl (W.full c) (fun _ => m0) n)) := rfl
    rw [h5]; linarith
  have pos : ∀ l, 0 < W.ℓ l → 0 < W.lq * W.ℓ l * ((W.prod.ω - (1 - W.tlo) * lbar)
      * W.prod.Y (min c (capTot W.P)) m0) / 2 := fun l hl =>
    half_pos (mul_pos (mul_pos W.keep.lq_pos hl) (mul_pos hw hY))
  exact back_to_limit b ho hk h.toAllocF hfull hzB hband hβ (lt_min (pos i hi) (pos j hj))
    (fun n => (min_le_left _ _).trans (low i hi n)) (fun n => (min_le_right _ _).trans (low j hj n))

/-- **Loans that exist (PROVED).** For given data of the economy one `ε > 0` serves every tree of shocks. When no limit on loans
is above `ε` for one unit of labour, there is a vote equilibrium in which every worker who is less patient than another worker comes
back to owing all it may. -/
theorem small_loans_come_back [Nonempty I] {D : VData I κ J} (b : VoteBase D lbar) (k : ℕ) (hℓ : ∀ j, 0 < D.ℓ j) :
    ∃ ε > 0, ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = D →
      InfOK W lbar k → (∀ n, W.kap n = 1) → ∀ s, SmallF W s ε →
        ∃ (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), VoteEqF W s c z a ∧
          ∀ i j, W.P.β i < W.P.β j → ComesBack W (a i) (fun n => -s i n) := by
  obtain ⟨m0, M, c, ch, ε, h1, h2, h3, h4, h5, H⟩ := small_limit_data.{u} b k fun j => Or.inl (hℓ j)
  refine ⟨ε, h5, fun S _ _ _ W hW ho hk s hs => ?_⟩
  obtain ⟨hfull, H⟩ := H S W hW ho
  obtain ⟨l, z, a, hv, hband, hzB⟩ := H s hs
  subst hW
  exact ⟨c, z, a, hv, fun i j hβ => owes_all_again b ho hk hv l h4 h2 hfull hzB hband hβ (hℓ i) (hℓ j)⟩

open CompleteLoopLock in
/-- **With a locked part of the grant the less patient comes back to exactly what is locked (PROVED)**, whatever
the risk. `CompleteLoopLock.back_to_lock` said this for a certain future and one curvature. -/
theorem back_to_lock_risk [Nonempty S] {g ℓ0 : ℝ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) (h : LockEq W g c z a) (hℓ : ∀ j, ℓ0 ≤ W.lq * W.ℓ j)
    (f : LockFit W.toVData lbar ℓ0 k g c M) (hfull : VHypT (W.full c) lbar M ch (fun _ => floorK W.toVData k g))
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, floorK W.toVData k g ≤ z n 0 ∧ z n 0 ≤ M)
    {i j : I} (hβ : W.P.β i < W.P.β j) : ComesBack W (a i) (lock (itree S) W.kap W.P.δ g) := by
  have hg := f.g_pos
  have hin := lockIn_nonneg (tr := itree S) b.δ_pos b.δ_lt_one hg.le ho.open_or
  have low : ∀ l n, g ≤ lift (itree S) (held W g) (W.r c z) (W.y c z) l n := fun l n => by
    have h1 := paid_twice hfull hℓ f hzB hband l n
    have h2 := lock_eq (tr := itree S) (kap := W.kap) (δ := W.P.δ) (g := g) n
    rw [hk] at h2
    have h3 := mul_le_mul_of_nonneg_right (ret_left b hfull hzB hband n) (hin n)
    unfold lift
    rw [bef_held]; unfold held
    linarith
  have := back_to_limit b ho hk (VoteEqF.toAllocF h) hfull hzB hband hβ hg (low i) (low j)
  rwa [show (fun n => -held W g i n) = lock (itree S) W.kap W.P.δ g from funext fun _ => neg_neg _] at this

end Limits

/-! ## Yearly numbers with a levy that jumps -/

section Witness

open CompleteLoopGrant CompleteLoopLongShareWorkers CompleteLoopOneOutcome

/-- The levy at a node: 2% after a bad shock and 1% otherwise. -/
noncomputable def jump : IHist Bool → ℝ
  | ⟨0, _⟩ => 1 / 100
  | ⟨t + 1, h⟩ => if h (Fin.last t) then 1 / 50 else 1 / 100

/-- The two workers of `CompleteLoopLongShareWorkers.pairW`, of patience `0.96` and `0.94`. After every history the
levy is 1% or 2%, each with chance one half. -/
noncomputable def jumpW : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { pairW.toVData with
    lam := jump
    kap := fun _ => 1
    pr := fun n => (1 / 2) ^ n.1 }

theorem jump_mem (n : IHist Bool) : 1 / 100 ≤ jump n ∧ jump n ≤ 1 / 50 := by
  rcases n with ⟨_ | t, h⟩
  · unfold jump; norm_num
  · unfold jump; dsimp only; split_ifs <;> norm_num

theorem jumpW_ok : InfOK jumpW (1 / 50) 0 where
  lam_nonneg := fun n => by have := (jump_mem n).1; show 0 ≤ jump n; linarith
  lam_le := fun n => (jump_mem n).2
  open_or := fun _ => Or.inr rfl
  rows := fun n => by show row _ (fun _ => 1) n ≤ 0; rw [row_eq]; simp
  pr_pos := fun _ => pow_pos (by norm_num) _
  pr_root := fun _ => pow_zero _
  pr_sum := fun n => by
    show ∑ _s : Bool, (1 / 2 : ℝ) ^ (n.1 + 1) = (1 / 2) ^ n.1
    rw [Fintype.sum_bool, pow_succ]; ring

/-- **Witness (PROVED).** Yearly numbers. Two workers with the same labour and the same first claims, one of patience
`0.96` and one of patience `0.94`. The levy after two different shocks is not the same. There is a vote
equilibrium with no last date in which the less patient worker comes back to holding nothing, within a fixed
number `N` of dates from every node. The chance that it holds claims at all of the `q N` dates after a date is at most
`(1 - (1/2)^N)^q`. -/
theorem risk_runs_out_witness : ∃ (c : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    jumpW.VoteEq c z a ∧ (∀ n, 0 < z n 0) ∧ (∀ n, jump (ich n true) ≠ jump (ich n false)) ∧
      ∃ N : ℕ, (∀ n, ∃ m, Below (itree Bool) n m ∧ n.1 < m.1 ∧ m.1 ≤ n.1 + N ∧ a 1 m = 0) ∧
        ∀ T q, dat (T + q * N) (open Classical in fun m =>
          if ∀ l, Below (itree Bool) l m → T < l.1 → a 1 l ≠ 0 then jumpW.pr m else 0)
            ≤ (1 - (1 / 2) ^ N) ^ q := by
  have b : VoteBase jumpW.toVData (1 / 50) := pairW_base
  have ho := jumpW_ok
  have hℓ : ∀ j, 0 < jumpW.ℓ j := fun _ => by show (0 : ℝ) < 1 / 2; norm_num
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := jumpW) b ho fun j => Or.inl (hℓ j)
  obtain ⟨N, h5, h6⟩ := worker_comes_back b ho (fun _ => rfl) hv hfull hzB h3 h2 (fun n => (h4 n).1)
    (i := 1) (j := 0) (by show pairP.β 1 < pairP.β 0; norm_num [pairP]) (hℓ 1) (hℓ 0)
  refine ⟨c, z, a, hv, fun n => h1.trans_le (h3 n).1, fun n => ?_, N, h5, fun T q => ?_⟩
  · have e : ∀ v, jump (ich n v) = if v then 1 / 50 else 1 / 100 := fun v => by
      show (if (Fin.snoc n.2 v : Fin (n.1 + 1) → Bool) (Fin.last n.1) = true then _ else _) = _
      rw [Fin.snoc_last]
    rw [e, e]; norm_num
  · refine h6 (1 / 2) (by norm_num) (by norm_num) (fun m v => ?_) T q
    show (1 / 2 : ℝ) * (1 / 2) ^ m.1 ≤ (1 / 2) ^ (m.1 + 1)
    rw [pow_succ]; linarith

open CompleteLoopLock in
/-- The same levy that jumps, with the data of `CompleteLoopLock.idleW`. -/
noncomputable def jumpIdle : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { idleW.toVData with
    lam := jump
    kap := fun _ => 1
    pr := fun n => (1 / 2) ^ n.1 }

open CompleteLoopLock in
/-- **Witness for the lock (PROVED).** Yearly numbers and the levy that jumps, with claims worth 1/256 a year locked out of each
grant. There is a vote equilibrium in which the less patient household comes back to exactly what is locked, within a fixed number
of dates from every node. -/
theorem lock_risk_witness : ∃ (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    LockEq jumpIdle (1 / 256) (1 / 256) z a ∧
      ComesBack jumpIdle (a 1) (lock (itree Bool) jumpIdle.kap jumpIdle.P.δ (1 / 256)) := by
  have b : VoteBase jumpIdle.toVData (1 / 50) := grant_base idleD_grant
  have ho : InfOK jumpIdle (1 / 50) 0 := ⟨jumpW_ok.lam_nonneg, jumpW_ok.lam_le, jumpW_ok.open_or, jumpW_ok.rows,
    jumpW_ok.pr_pos, jumpW_ok.pr_root, jumpW_ok.pr_sum⟩
  have hℓ : ∀ j, grantPart idleD (1 / 100) ≤ jumpIdle.lq * jumpIdle.ℓ j := fun j => by
    rw [show jumpIdle.lq = 1 from rfl, one_mul]; exact grantPart_le idleD_grant j
  obtain ⟨ch, z, a, hv, hband, hzB, hfull⟩ := lock_loop (W := jumpIdle) b ho (fun _ _ => rfl) hℓ idle_fit
  exact ⟨z, a, hv, back_to_lock_risk b ho (fun _ => rfl) hv hℓ idle_fit hfull hzB hband (i := 1) (j := 0)
    (by show pairP.β 1 < pairP.β 0; norm_num [pairP])⟩

end Witness

end CompleteLoopRiskRunsOut

#print axioms CompleteLoopRiskRunsOut.shift
#print axioms CompleteLoopRiskRunsOut.no_shift
#print axioms CompleteLoopRiskRunsOut.shift_slope
#print axioms CompleteLoopRiskRunsOut.euler_eq
#print axioms CompleteLoopRiskRunsOut.euler_ge
#print axioms CompleteLoopRiskRunsOut.gap
#print axioms CompleteLoopRiskRunsOut.gap_pos
#print axioms CompleteLoopRiskRunsOut.gap_step
#print axioms CompleteLoopRiskRunsOut.Within
#print axioms CompleteLoopRiskRunsOut.gap_grows
#print axioms CompleteLoopRiskRunsOut.runs_out_at
#print axioms CompleteLoopRiskRunsOut.runs_out_from
#print axioms CompleteLoopRiskRunsOut.runs_out_soon
#print axioms CompleteLoopRiskRunsOut.still
#print axioms CompleteLoopRiskRunsOut.still_succ
#print axioms CompleteLoopRiskRunsOut.still_sum
#print axioms CompleteLoopRiskRunsOut.still_le
#print axioms CompleteLoopRiskRunsOut.still_hit
#print axioms CompleteLoopRiskRunsOut.still_mono
#print axioms CompleteLoopRiskRunsOut.still_mul
#print axioms CompleteLoopRiskRunsOut.still_add
#print axioms CompleteLoopRiskRunsOut.still_pow
#print axioms CompleteLoopRiskRunsOut.unlikely
#print axioms CompleteLoopRiskRunsOut.plan_from_limit
#print axioms CompleteLoopRiskRunsOut.meal_top
#print axioms CompleteLoopRiskRunsOut.plan_floor
#print axioms CompleteLoopRiskRunsOut.ret_left
#print axioms CompleteLoopRiskRunsOut.below_child
#print axioms CompleteLoopRiskRunsOut.limit_bounds
#print axioms CompleteLoopRiskRunsOut.back_from
#print axioms CompleteLoopRiskRunsOut.ComesBack
#print axioms CompleteLoopRiskRunsOut.back_to_limit
#print axioms CompleteLoopRiskRunsOut.lift_none
#print axioms CompleteLoopRiskRunsOut.capital_pos
#print axioms CompleteLoopRiskRunsOut.holds_nothing_again
#print axioms CompleteLoopRiskRunsOut.worker_comes_back
#print axioms CompleteLoopRiskRunsOut.equal_patience_holds_NEGATIVE
#print axioms CompleteLoopRiskRunsOut.grant_sold_again
#print axioms CompleteLoopRiskRunsOut.owes_all_again
#print axioms CompleteLoopRiskRunsOut.small_loans_come_back
#print axioms CompleteLoopRiskRunsOut.back_to_lock_risk
#print axioms CompleteLoopRiskRunsOut.jump
#print axioms CompleteLoopRiskRunsOut.jumpW
#print axioms CompleteLoopRiskRunsOut.jump_mem
#print axioms CompleteLoopRiskRunsOut.jumpW_ok
#print axioms CompleteLoopRiskRunsOut.risk_runs_out_witness
#print axioms CompleteLoopRiskRunsOut.jumpIdle
#print axioms CompleteLoopRiskRunsOut.lock_risk_witness
