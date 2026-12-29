/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreLockCost

/-!
# The locks survive foresight, for a small levy

In `CoreBothKeep` two towns at rest each keep their own first rule. Voters there take prices and capital as given. Here they do not. They foresee the whole path of capital, wages and returns that a change brings about.

## Which foresight

The motion is one change, for good, voted once at the first date. Everybody plans rightly on the true path after it, and compares that life with the rest they leave. There are two motions. One moves the levy to the other side. The other changes the **voting rule itself**.

## PROVED

At yearly numbers, with any levy up to 0.2% of output:

- `foresight_keeps_heads_rule`, the main result in the town that votes by heads. The motion is to vote by claims. In every outcome under that rule each vote puts the levy on work, for ever. Both small owners lose over their lives. They are the majority, so the motion fails.
- `foresight_keeps_claims_rule`, the same in the town that votes by claims. The motion is to vote by heads. In every outcome under that rule each vote puts the levy on claims. The first household, with 70% of all claims and half of the work, loses. So the motion fails.
- `foresight_keeps_heads`, `foresight_keeps_claims`: the motion that moves the whole levy to the other side, and leaves the voting rule. It fails in both towns, with the same losers. In the town that votes by heads the first household gains.

In general:

- All four hold in **every** outcome after the change, so nothing hangs on which path people foresee. `path_exists` says that there is one.
- `foresight_below`, `foresight_above`: the losers in any economy of the setting `Steady`, with one inequality that says how small the levy must be. Claims may be divided in any way between two classes.
- `Steady.seq_path_full`, `SeqPath`, `seq_never_below`, `seq_never_above`, `seq_above_window`, `seq_barrier_below`, `seq_barrier_above`, `seq_barrier_above_of_step`, `seq_barrier_above_window`, `loses_two_date`, `rest_or_two_date`, `rest_or_two_date_window`, `foresight_below_two_date`, `foresight_above_two_date`, `foresight_below_window`, `sunset`, `sunsetOutcome_exists`, `heads_two_date`, `claims_two_date`, `heads_charter_two_date`, `claims_charter_two_date` (**PARTIAL** as a game, see Limits): the split may change with the date, and an outcome is read at the split of each date, with its Euler conditions, ownership and consumption floor, in any setting plain but for its ballot with the same economy (`SameEconomy`). Capital never falls below the lower of the two rests, whoever owns what, because what all together have does not depend on the split, and, in a `Steady` setting with its named bound `Kb`, never above `Kb` in an outcome (`kN_le_of_vote`, from `good_of_vote`). Capital never passes the higher rest when the split never rises. When the split rises, as in the town that votes by heads, exact `K ≤ K1` is not claimed, but capital is within `δ` of the higher rest at dates at least two windows before the sunset (`seq_barrier_above_window`, from `seq_above_window`), with no step bound `hstep` and no wage step `hwage` assumed: `hstep` is needed only at steps with `u + 1 < T`, where the split does not rise, and is proved there; `hwage` is needed at steps with `u < T`, including `u = T - 1`, the step into `T`, and is proved there from the split not falling and capital rising. Only the sunset `hstep` slack inequality is never needed. In `seq_barrier_above_window` `δ` and the window are given, subject to the stated window inequality; in `foresight_below_window` `δ` is then chosen small from the strict margin and the window after it, both from pre-outcome data only, uniform in `T` and in the outcome. The share bound along a changing split is `CoreAboveStays.above_stays`. With those, the two-date bounds are proved in both directions at the envelope of `Steady.date_le`, valued at the prices of the rest and not the gain itself. The `extra(δ)` and `Dcrude` form is the heads direction only (`foresight_below_window`): before the threshold each later date gains at most `D + extra(δ)`, with `extra(δ)` explicit and linear in `δ`, paid by the strict margin of the permanent motion, and from the threshold on at most `D + extra(δ) + Dcrude`, with `Dcrude` uniform in `T` and in the outcome, paid by discounting. The claims direction uses `D` before `T` and `D + D2` from `T` on, with no `δ`. A charter sunset outcome exists (`sunsetOutcome_exists`): the ballot is pinned by the charter to one split before `T` and the other from `T` on, in one outcome whose capital and claims at `T` are identified once. The split is **PAID** by the charter clause and is **NOWHERE** the voters' choice at `T`. In both towns some `T0 ≥ 1`, not claimed sharp, exists and every `T ≥ T0` works in the charter outcome, with no `hstep` or `hwage` hypothesis; those who gain cannot carry the motion, with no gain conclusion needed. Not every `T` is claimed: `two_date_zero_NEGATIVE` is only the rest outcome at `T = 0`, where nobody loses against itself, and small `T` remains **OPEN**. `payAt_jump`, `step_iff_slack`, `step_of_not_rise`, `sunset_step_iff`: the step bound at every rising step, with no barrier condition, is the wage jump at the sunset paid by the slack in capital income at the old split, a stronger statement than the barrier hypothesis `hstep`; the wage jump is **PAID** by aggregate capital income, and the levy receiver is **NOWHERE** in this account. `pinned_split`, `sunsetOutcome_ballot`: a pinned ballot pins the split, and a sunset sequence in one fixed ballot needs both splits on the ballot, a necessary condition only. The earlier `RebasedAt` definition was hollow and is deleted, superseded for existence by the charter clause; rebasing by a second vote remains **OPEN**.
- `account`: what a household gains against its meal at rest, valued at the prices of the rest. It is exact. `by_parts` writes it with the wage weighed by what the household has more of the work than of the claims.
- `never_above`, `never_below`: with a certain future, capital never passes the rest it goes to, **whoever owns what**, also when some run out of claims. `CoreForgetsStart.order_kept` has shocks, but needs everybody in proportion.

## NEGATIVE

- `below_needed_NEGATIVE`: in the town that votes by heads, the first household meets every condition of `foresight_below` but one. It holds more than its part of the work. It gains from the same motion, with the same foresight.
- `step_fails_at_rise_NEGATIVE`: at a rising split with flat capital the step bound `hstep` is false as an inequality, since the pay for all the work jumps and all resources do not. It is not a counterexample to the upper barrier, not barrier sharpness, and no such outcome is constructed; the window barrier needs no sunset `hstep` slack instead of paying the jump there; its `hwage` at `u = T - 1` is proved, not assumed.
- `sunsetOutcome_pinned_NEGATIVE`: no outcome in a constant pinned ballot has the sunset sequence, dropping exactly the node-varying ballot of the charter clause, so pinning one fixed ballot cannot force the sunset.

## How

At the first date capital has not moved. A household with the part `x` of the claims and `l` of the work pays `(l - x)` times the levy at once, if the levy moves to it. Wages take the levy back only as capital moves. What is left at later dates is of second order in
the levy. So for a small levy the first date decides.

## What is old here

Votes over taxes with foresight are an old subject. That a tax on capital falls on wages in the long run is Judd (1985) and Chamley (1986). What is added is that two voting rules each keep themselves under such foresight.

## Limits

- **One vote on the rule.** The votes on the levy after it are in. Later votes on the **rule** are not. A voter who foresees those is **OPEN**. A majority may accept a loss now if the change can be undone. What is proved below toward that question is **PARTIAL** as a game: `Steady.seq_path_full` reads any outcome date by date when the split may change with the date, as a `SeqPath` with Euler conditions, ownership and floor, and `heads_charter_two_date` and `claims_charter_two_date` give a `T0 ≥ 1`, not claimed sharp, such that at every second date `T ≥ T0` a charter sunset outcome exists — split on the other side before `T`, back at the rest split from `T` on, the ballot pinned by the charter clause — and in it the losers of the permanent motion still lose over their lives against the rest, with no step bound `hstep` and no wage step `hwage` assumed in either town. Those who gain cannot carry the motion in either town. Each charter sunset keeps that town's own voting rule at every node; only the ballot's pinned split changes at `T`. This stage is **PARTIAL**: there is no NEGATIVE or non-vacuity witness for the `δ` window itself, and no witness that the sunset slack can fail in an outcome; `step_fails_at_rise_NEGATIVE` is only the flat-capital inequality. The bounds are proved from the barriers between the two rests, the window barrier within `δ` of the higher rest far enough before `T`, and the share bound, at the envelope of `Steady.date_le`, valued at the prices of the rest and not the gain itself; in the heads direction the early extra part `extra(δ)` is paid by the strict margin and the crude part after the threshold is uniform in `T` and in the outcome and paid by discounting; the claims direction has no `δ` part. The permanent motion's `D` is second order in the levy and does not serve after the undo, where the wage term is first order; that is why the extra parts and a far enough `T` are needed, and why no claim is made for small `T`. The sunset split is **PAID** by the charter clause and is **NOWHERE** the voters' choice at `T`: still **OPEN** are the second vote on the rule itself, voters choosing or amending the sunset clause, rebasing at `T`, a sharp `T0`, small `T`, and `LifeGain` for the two-date motion. The capital and claims at `T` are the charter outcome's own, identified once, with no splice and no terminal double count. The levy taken at each date has no named receiver in this account: the receiver is **NOWHERE** here. `first_date_gain_NEGATIVE` is only the sign of the first date when the claims part is above the work part; it is not a life gain.
- `CoreRuleKeepsItself.KeepsItself` asks for no gain at any date, against every path of splits, at given prices. Here the motion comes at the first date, from the rest, and is for good.
- **The two rests are not compared here.** At a levy of 1% `CoreLockCost.heads_keep_costs_NEGATIVE` shows that the small owners eat less at the rest they keep than at the other.
- **A small levy.** At 1% there are numbers from a solver only, and no proof. They say the same.
- A certain future, financing open, everybody with one patience and one curvature. Compute is plentiful all along the path and does not wear out. Real shocks are **OPEN**.
- One household does not think that its own saving moves prices.
- `never_above` and `never_below` keep capital on one side of the new rest. They do not say that it gets there.
-/

namespace CoreForesight

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CrraGeneralSigma CorePriceWhenShut CoreRuleKeepsItself CoreBothKeep
open CompleteLoopTreeRangeInfinite (ich ipar_ich)
open CorePartPrices (eatN)

universe u

/-! ## One household -/

/-- What a household gains against its meal at rest, valued at the prices of the rest (PROVED). Exact, for any plan `A` of claims, any returns `R` and any wages `w`. -/
theorem account {β l w0 : ℝ} (hβ : β ≠ 0) (R w A : ℕ → ℝ) (N : ℕ) :
    ∑ t ∈ range (N + 1), β ^ t * ((R t * A t + l * w t - A (t + 1)) - (l * w0 + (1 / β - 1) * A 0))
      = ∑ t ∈ range (N + 1), β ^ t * (l * (w t - w0) + A t * (R t - 1 / β)) - β ^ N * (A (N + 1) - A 0) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    have e : β * (1 / β) = 1 := mul_one_div_cancel hβ
    rw [sum_range_succ, ih, sum_range_succ _ (N + 1), pow_succ]
    linear_combination β ^ N * (A (N + 1) - A 0) * e

/-- The same gain, by parts: the wage weighs with what the household has more of the work than of the claims, and the total with its part `x` of the claims (PROVED). -/
theorem by_parts {β l w0 K R w x : ℝ} : l * (w - w0) + x * K * (R - 1 / β) = (l - x) * (w - w0) + x * ((w + R * K - K / β) - w0) := by ring

theorem eats_more {σ q x y : ℝ} (hσ : 0 < σ) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) (h : q * y ^ (-σ) ≤ x ^ (-σ)) : q ^ (1 / σ) * x ≤ y := by
  by_contra hlt
  push Not at hlt
  have h1 := Real.rpow_lt_rpow_of_neg hy hlt (neg_lt_zero.2 hσ)
  rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) hx.le, ← Real.rpow_mul hq.le, show 1 / σ * -σ = -1 by field_simp, Real.rpow_neg_one] at h1
  have h2 := mul_lt_mul_of_pos_left h1 hq
  rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at h2
  linarith

theorem eats_less {σ q x y : ℝ} (hσ : 0 < σ) (hq : 0 < q) (hx : 0 < x) (h : x ^ (-σ) ≤ q * y ^ (-σ)) : y ≤ q ^ (1 / σ) * x := by
  by_contra hlt
  push Not at hlt
  have h1 := Real.rpow_lt_rpow_of_neg (mul_pos (Real.rpow_pos_of_pos hq _) hx) hlt (neg_lt_zero.2 hσ)
  rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) hx.le, ← Real.rpow_mul hq.le, show 1 / σ * -σ = -1 by field_simp, Real.rpow_neg_one] at h1
  have h2 := mul_lt_mul_of_pos_left h1 hq
  rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at h2
  linarith

/-! ## A path of capital, with any division of claims -/

/-- **What the technology gives at each amount of capital**: a return `R` that falls, and wages `w` and returns on all capital that do not. -/
structure Tech (R w : ℝ → ℝ) : Prop where
  falls : ∀ {K K'}, 0 < K → K < K' → R K' < R K
  all_up : ∀ {K K'}, 0 < K → K ≤ K' → R K * K ≤ R K' * K'
  wage_up : ∀ {K K'}, 0 < K → K ≤ K' → w K ≤ w K'
  ret_pos : ∀ {K}, 0 < K → 0 < R K
  wage_pos : ∀ {K}, 0 < K → 0 < w K

/-- **A path**: everybody plans rightly at the returns and wages that all together bring about. Nobody owes. Claims are divided in any way, and may reach zero. -/
structure Path {I : Type*} [Fintype I] (σ β : ℝ) (l : I → ℝ) (R w : ℝ → ℝ) (K : ℕ → ℝ) (A e : I → ℕ → ℝ) : Prop where
  own : ∀ t, ∑ j, A j t = K t
  cap : ∀ t, 0 < K t
  nonneg : ∀ j t, 0 ≤ A j t
  eat : ∀ j t, e j t = R (K t) * A j t + l j * w (K t) - A j (t + 1)
  pos : ∀ j t, 0 < e j t
  save_ge : ∀ j t, β * R (K (t + 1)) * e j (t + 1) ^ (-σ) ≤ e j t ^ (-σ)
  save : ∀ j t, 0 < A j (t + 1) → e j t ^ (-σ) = β * R (K (t + 1)) * e j (t + 1) ^ (-σ)
  works : ∀ j, 0 < l j
  work_all : ∑ j, l j = 1
  floor : ∀ j T {g : ℝ}, 0 < g → (∀ s, T ≤ s → g ≤ l j * w (K s)) → ∃ fl > 0, ∀ s, fl ≤ e j s

variable {I : Type*} [Fintype I] {σ β : ℝ} {l : I → ℝ} {R w : ℝ → ℝ} {K : ℕ → ℝ} {A e : I → ℕ → ℝ}

theorem Path.all_eat (h : Path σ β l R w K A e) (t : ℕ) : ∑ j, e j t = R (K t) * K t + w (K t) - K (t + 1) := by
  rw [sum_congr rfl fun j _ => h.eat j t, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, h.own, h.own, h.work_all, one_mul]

theorem Path.one (h : Path σ β l R w K A e) : Nonempty I := by
  by_contra hn
  have := not_nonempty_iff.1 hn
  have := h.work_all
  simp at this

/-- **A path when the split may change with the date**: as `Path`, but the return `Rs t` and the pay for all the work `ws t` are read at each date. Everybody plans rightly at those prices. Nobody owes. Claims are divided in any way, and may reach zero. The Euler conditions `save_ge` and `save`, who owns the capital `own`, and the consumption floor `floor` are all here, as in `Path`. -/
structure SeqPath {I : Type*} [Fintype I] (σ β : ℝ) (l : I → ℝ) (Rs ws : ℕ → ℝ) (K : ℕ → ℝ) (A e : I → ℕ → ℝ) : Prop where
  own : ∀ t, ∑ j, A j t = K t
  cap : ∀ t, 0 < K t
  nonneg : ∀ j t, 0 ≤ A j t
  eat : ∀ j t, e j t = Rs t * A j t + l j * ws t - A j (t + 1)
  pos : ∀ j t, 0 < e j t
  save_ge : ∀ j t, β * Rs (t + 1) * e j (t + 1) ^ (-σ) ≤ e j t ^ (-σ)
  save : ∀ j t, 0 < A j (t + 1) → e j t ^ (-σ) = β * Rs (t + 1) * e j (t + 1) ^ (-σ)
  works : ∀ j, 0 < l j
  work_all : ∑ j, l j = 1
  floor : ∀ j T {g : ℝ}, 0 < g → (∀ s, T ≤ s → g ≤ l j * ws s) → ∃ fl > 0, ∀ s, fl ≤ e j s

variable {Rs ws : ℕ → ℝ}

theorem SeqPath.all_eat (h : SeqPath σ β l Rs ws K A e) (t : ℕ) : ∑ j, e j t = Rs t * K t + ws t - K (t + 1) := by
  rw [sum_congr rfl fun j _ => h.eat j t, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, h.own, h.own, h.work_all, one_mul]

theorem SeqPath.one (h : SeqPath σ β l Rs ws K A e) : Nonempty I := by
  by_contra hn
  have := not_nonempty_iff.1 hn
  have := h.work_all
  simp at this

/-- **Capital never falls below a lower barrier when the split changes (PROVED)**, whoever owns what. `G` is what all together have at the barrier, the same from either side: at or below the barrier the resources `Rs t * K t + ws t` are at most `G`, at or above it at least `G`. At or below the barrier saving pays at least patience, `1 ≤ β * Rs t`, and a fixed amount below it saving pays a fixed amount more. This is `never_below` read date by date. -/
theorem seq_never_below (hσ : 0 < σ) (_hβ : 0 < β) (h : SeqPath σ β l Rs ws K A e) {Klo G : ℝ} (_hlo : 0 < Klo) (h0 : Klo ≤ K 0)
    (hRes_le : ∀ t, K t ≤ Klo → Rs t * K t + ws t ≤ G) (hRes_ge : ∀ t, Klo ≤ K t → G ≤ Rs t * K t + ws t)
    (hRge : ∀ t, K t ≤ Klo → 1 ≤ β * Rs t)
    (hq : ∀ ε : ℝ, 0 < ε → ε < Klo → ∃ q : ℝ, 1 < q ∧ ∀ t, K t ≤ Klo - ε → q ≤ β * Rs t) (t : ℕ) :
    Klo ≤ K t := by
  obtain ⟨i⟩ := h.one
  induction t with
  | zero => exact h0
  | succ t ih =>
    by_contra hlt
    push Not at hlt
    have hε0 : 0 < ∑ j, e j t - (G - Klo) := by rw [h.all_eat]; have := hRes_ge t ih; linarith
    set ε := ∑ j, e j t - (G - Klo) with hε
    have up : ∀ s, K (s + 1) ≤ Klo → ∀ j, e j s ≤ e j (s + 1) := fun s hs j => by
      have k1 : 1 ≤ β * Rs (s + 1) := hRge _ hs
      have k2 := eats_more hσ one_pos (h.pos j s) (h.pos j (s + 1)) (by
        rw [one_mul]
        refine le_trans ?_ (h.save_ge j s)
        exact le_mul_of_one_le_left (Real.rpow_nonneg (h.pos j _).le _) k1)
      rwa [Real.one_rpow, one_mul] at k2
    have key : ∀ s, K (t + 1 + s) < Klo ∧ ∑ j, e j t ≤ ∑ j, e j (t + 1 + s) := fun s => by
      induction s with
      | zero => exact ⟨hlt, sum_le_sum fun j _ => up t hlt.le j⟩
      | succ s ih2 =>
        have k1 := h.all_eat (t + 1 + s)
        have k2 := hRes_le _ ih2.1.le
        have k3 : K (t + 1 + s + 1) < Klo := by linarith
        exact ⟨k3, ih2.2.trans (sum_le_sum fun j _ => up _ k3.le j)⟩
    have low : ∀ s, K (t + 1 + s + 1) ≤ Klo - ε := fun s => by
      have k1 := h.all_eat (t + 1 + s)
      have k2 := hRes_le _ (key s).1.le
      linarith [(key s).2]
    have hKε : 0 < Klo - ε := (h.cap _).trans_le (low 0)
    obtain ⟨q, hq1, hqle⟩ := hq ε hε0 (by linarith)
    have hθ : 1 < q ^ (1 / σ) := Real.one_lt_rpow hq1 (by positivity)
    have grow : ∀ s, (q ^ (1 / σ)) ^ s * e i (t + 1) ≤ e i (t + 1 + s) := fun s => by
      induction s with
      | zero => simp
      | succ s ih2 =>
        have k1 : q ≤ β * Rs (t + 1 + s + 1) := hqle _ (low s)
        have k2 := eats_more hσ (by linarith : 0 < q) (h.pos i (t + 1 + s)) (h.pos i (t + 1 + s + 1))
          ((mul_le_mul_of_nonneg_right k1 (Real.rpow_nonneg (h.pos i _).le _)).trans (h.save_ge i _))
        rw [pow_succ']
        have := mul_le_mul_of_nonneg_left ih2 (by linarith : 0 ≤ q ^ (1 / σ))
        show _ ≤ e i (t + 1 + s + 1)
        linarith
    have hinf : Tendsto (fun s => (q ^ (1 / σ)) ^ s * e i (t + 1)) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt hθ).atTop_mul_const (h.pos i _)
    obtain ⟨s, hs⟩ := (hinf.eventually_gt_atTop G).exists
    have k1 := h.all_eat (t + 1 + s)
    have k2 := hRes_le _ (key s).1.le
    have k3 := single_le_sum (fun j _ => (h.pos j (t + 1 + s)).le) (mem_univ i)
    linarith [grow s, h.cap (t + 1 + s + 1)]

/-- **Capital never passes an upper barrier when the split changes (PROVED, conditional on the step bound `hstep`)**, whoever owns what. Above the barrier saving pays a fixed amount less than patience once capital is a fixed amount above it, and the pay for all the work stays above a fixed positive amount. The one step that a changing split can break is `hstep`: when capital rises above the barrier, the rise in the pay for all the work, if it rises, is at most the rise in all resources `Rs t * K t + ws t`. With a split that never rises this step is proved below (`seq_barrier_above`); with a split that rises it is a named hypothesis, and the barrier is then **PARTIAL**. This is `never_above` read date by date. -/
theorem seq_never_above (hσ : 0 < σ) (_hβ : 0 < β) (h : SeqPath σ β l Rs ws K A e) {Khi : ℝ} (_hhi : 0 < Khi) (h0 : K 0 ≤ Khi)
    (hRpos : ∀ t, 0 < Rs t)
    (hq : ∀ K2 : ℝ, Khi < K2 → ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ t, K2 ≤ K t → β * Rs t ≤ q)
    (hwmin : ∃ wmin : ℝ, 0 < wmin ∧ ∀ t, Khi < K t → wmin ≤ ws t)
    (hstep : ∀ t, K t ≤ K (t + 1) → Khi < K (t + 1) →
      max (ws (t + 1) - ws t) 0 ≤ (Rs (t + 1) * K (t + 1) + ws (t + 1)) - (Rs t * K t + ws t))
    (hwage : ∃ T0 : ℕ, ∀ t, T0 ≤ t → K t ≤ K (t + 1) → Khi < K (t + 1) → ws t ≤ ws (t + 1)) (t : ℕ) :
    K t ≤ Khi := by
  obtain ⟨wmin, hwmin0, hwmin⟩ := hwmin
  obtain ⟨T0, hwage⟩ := hwage
  induction t with
  | zero => exact h0
  | succ t ih =>
    by_contra hlt
    push Not at hlt
    obtain ⟨q, hq0, hq1, hqle⟩ := hq _ hlt
    set θ := q ^ (1 / σ) with hθ
    have hθ0 : 0 < θ := Real.rpow_pos_of_pos hq0 _
    have hθ1 : θ < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
    -- capital rises for ever
    have rise : ∀ s, K (t + s) ≤ K (t + s + 1) ∧ Khi < K (t + s + 1) ∧ K (t + 1) ≤ K (t + s + 1) := fun s => by
      induction s with
      | zero => exact ⟨ih.trans hlt.le, hlt, le_rfl⟩
      | succ s ih2 =>
        obtain ⟨u1, u2, u3⟩ := ih2
        have k0 : β * Rs (t + s + 1) ≤ 1 := (hqle _ u3).trans hq1.le
        have k1 : ∀ j, e j (t + s + 1) - e j (t + s) ≤ max (l j * (ws (t + s + 1) - ws (t + s))) 0 := fun j => by
          rcases (h.nonneg j (t + s + 1)).eq_or_lt with g | g
          · have g1 := h.eat j (t + s + 1)
            have g2 := h.eat j (t + s)
            rw [← g] at g1 g2
            have g3 := h.nonneg j (t + s + 1 + 1)
            have g4 := mul_nonneg (hRpos (t + s)).le (h.nonneg j (t + s))
            have g5 : e j (t + s + 1) - e j (t + s) ≤ l j * (ws (t + s + 1) - ws (t + s)) := by linarith
            exact g5.trans (le_max_left _ _)
          · have g1 := eats_less (y := e j (t + s + 1)) hσ one_pos (h.pos j (t + s)) (by
              rw [h.save j _ g]
              exact mul_le_mul_of_nonneg_right k0 (Real.rpow_nonneg (h.pos j _).le _))
            rw [Real.one_rpow, one_mul] at g1
            have g2 : e j (t + s + 1) - e j (t + s) ≤ 0 := by linarith
            exact g2.trans (le_max_right _ _)
        have hsum : ∑ j, max (l j * (ws (t + s + 1) - ws (t + s))) 0 = max (ws (t + s + 1) - ws (t + s)) 0 := by
          by_cases hΔ : 0 ≤ ws (t + s + 1) - ws (t + s)
          · rw [max_eq_left hΔ, sum_congr rfl (fun j _ => max_eq_left (mul_nonneg (h.works j).le hΔ)), ← sum_mul, h.work_all, one_mul]
          · rw [max_eq_right (le_of_not_ge hΔ)]
            exact sum_eq_zero fun j _ => max_eq_right (mul_nonpos_of_nonneg_of_nonpos (h.works j).le (le_of_not_ge hΔ))
        have k2 := (sum_le_sum fun j (_ : j ∈ univ) => k1 j).trans hsum.le
        rw [sum_sub_distrib, h.all_eat, h.all_eat] at k2
        have k3 := hstep (t + s) u1 u2
        have k4 : K (t + s + 1) ≤ K (t + s + 1 + 1) := by linarith
        exact ⟨k4, u2.trans_le k4, u3.trans k4⟩
    have mono : ∀ s s', s ≤ s' → K (t + s) ≤ K (t + s') := fun s s' hs => by
      induction s', hs using Nat.le_induction with
      | base => exact le_rfl
      | succ n _ ih2 => exact ih2.trans (rise n).1
    have fall : ∀ s, 1 ≤ s → ∀ j, 0 < A j (t + s + 1) → e j (t + s + 1) ≤ θ * e j (t + s) := fun s hs j g =>
      eats_less hσ hq0 (h.pos j _) (by
        rw [h.save j _ g]
        exact mul_le_mul_of_nonneg_right (hqle _ (mono 1 (s + 1) (by omega))) (Real.rpow_nonneg (h.pos j _).le _))
    -- nobody holds for ever
    have out : ∀ j s, 1 ≤ s → ∃ s', s ≤ s' ∧ A j (t + s' + 1) = 0 := fun j s hs => by
      by_contra hno
      push Not at hno
      have g0 : ∀ s', s ≤ s' → 0 < A j (t + s' + 1) := fun s' hs' => lt_of_le_of_ne (h.nonneg j _) (hno s' hs').symm
      obtain ⟨fl, f0, f1⟩ := h.floor j (t + s) (mul_pos (h.works j) hwmin0) fun s' hs' => by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ s' by omega)
        exact mul_le_mul_of_nonneg_left (hwmin _ ((rise 0).2.1.trans_le (mono 1 r (by omega)))) (h.works j).le
      have g1 : ∀ d, e j (t + s + d) ≤ θ ^ d * e j (t + s) := fun d => by
        induction d with
        | zero => simp
        | succ d ih2 =>
          have g2 := fall (s + d) (by omega) j (g0 _ (by omega))
          simp only [← Nat.add_assoc] at g2
          rw [pow_succ', mul_assoc]
          exact g2.trans (mul_le_mul_of_nonneg_left ih2 hθ0.le)
      have g2 : Tendsto (fun d => θ ^ d * e j (t + s)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const (e j (t + s))
      obtain ⟨d, hd⟩ := (g2.eventually_lt_const f0).exists
      exact absurd (f1 (t + s + d)) (not_le.2 ((g1 d).trans_lt hd))
    -- and who has run out never comes back
    have stay : ∀ j s, 1 ≤ s → T0 ≤ t + s → A j (t + s + 1) = 0 → A j (t + s + 1 + 1) = 0 := fun j s hs hsT g => by
      by_contra hne
      have g0 : 0 < A j (t + s + 1 + 1) := lt_of_le_of_ne (h.nonneg j _) (Ne.symm hne)
      have g1 : ∀ d, 0 < A j (t + (s + 1 + d) + 1) ∧ e j (t + (s + 1 + d)) < l j * ws (t + (s + 1 + d)) := fun d => by
        induction d with
        | zero =>
          refine ⟨g0, ?_⟩
          have := h.eat j (t + s + 1)
          rw [g, mul_zero, zero_add] at this
          show e j (t + s + 1) < l j * ws (t + s + 1)
          linarith
        | succ d ih2 =>
          obtain ⟨v1, v2⟩ := ih2
          have v3 := fall (s + 1 + d) (by omega) j v1
          have v4 : e j (t + (s + 1 + d) + 1) < l j * ws (t + (s + 1 + d) + 1) := by
            have v5 : ws (t + (s + 1 + d)) ≤ ws (t + (s + 1 + d) + 1) :=
              hwage _ (by omega) (rise (s + 1 + d)).1 (rise (s + 1 + d)).2.1
            have v6 : θ * e j (t + (s + 1 + d)) ≤ 1 * e j (t + (s + 1 + d)) := mul_le_mul_of_nonneg_right hθ1.le (h.pos j _).le
            have v7 := mul_le_mul_of_nonneg_left v5 (h.works j).le
            linarith
          have v7 := h.eat j (t + (s + 1 + d) + 1)
          have v8 := mul_nonneg (hRpos (t + (s + 1 + d) + 1)).le (h.nonneg j (t + (s + 1 + d) + 1))
          exact ⟨by show 0 < A j (t + (s + 1 + d) + 1 + 1); linarith, v4⟩
      obtain ⟨s', v1, v2⟩ := out j (s + 1) (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le v1
      exact (g1 d).1.ne' v2
    have gone : ∀ j, ∃ s, 1 ≤ s ∧ ∀ s', s ≤ s' → A j (t + s' + 1) = 0 := fun j => by
      obtain ⟨s, v1, v2⟩ := out j (max 1 T0) (le_max_left _ _)
      refine ⟨s, (le_max_left _ _).trans v1, fun s' hs' => ?_⟩
      induction s', hs' using Nat.le_induction with
      | base => exact v2
      | succ n hn ih2 => exact stay j n ((le_max_left _ _).trans (v1.trans hn)) (by have := (le_max_right 1 T0).trans (v1.trans hn); omega) ih2
    choose s v1 v2 using gone
    have v3 := h.own (t + univ.sup s + 1)
    rw [sum_eq_zero fun j _ => v2 j _ (le_sup (mem_univ j))] at v3
    exact (h.cap _).ne v3

/-- A positive floor under finitely many positive numbers (PROVED). -/
theorem exists_pos_le_all {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ j, 0 < f j) :
    ∃ fl > 0, ∀ j ∈ s, fl ≤ f j := by
  induction s using Finset.induction with
  | empty => exact ⟨1, one_pos, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert a s ha ih =>
    obtain ⟨fl, hfl, hle⟩ := ih
    refine ⟨min fl (f a), lt_min hfl (hf a), fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle j hj)

/-- **Capital stays within `δ` of an upper barrier, far enough before a second
date (PROVED).** This is the window form of `seq_never_above`. Capital starts at
or below `Khi + δ`. At dates up to `T` where capital is at or above `Khi + δ`,
saving pays at most the fixed `q < 1` of patience (`hR`). The step bound
`hstep` is needed only at steps with `u + 1 < T`; the wage step `hwage` is
needed at steps with `u < T`, including `u = T - 1`, the step into `T` itself.
So the sunset `hstep` slack inequality is never needed, while `hwage` into
`T` is used and must be proved by the caller. Everybody eats at least the uniform floor
`fl` at every date (`hfloor`), and all together eat at most the uniform `Emax`
at dates up to `T` (`hEmax`), both uniform in the date and in the outcome. When
the window `W` is long enough that `(q ^ (1 / σ)) ^ W * Emax < fl`, capital at
every date `s` with `s + 2 * W ≤ T` is at most `Khi + δ`, with no step bound at
or after `T` and no claim at dates after `T - 2 * W`. Two windows are used: in
the first, a holder's meal falls by the factor `q ^ (1 / σ)` at each step, so
everybody is out of claims within `W` dates of the first crossing; in the
second, who is out stays out, since coming back would make the meal fall from
at most `Emax` for at least `W` steps and through the floor. The rise chain and
the meal-fall step adapt the corresponding steps of `seq_never_above`. -/
theorem seq_above_window (hσ : 0 < σ) (h : SeqPath σ β l Rs ws K A e) {Khi δ q fl Emax : ℝ}
    {T W s : ℕ}
    (hδ : 0 ≤ δ) (hKhi : 0 ≤ Khi) (hq0 : 0 < q) (hq1 : q < 1) (hfl : 0 < fl)
    (hstart : K 0 ≤ Khi + δ) (hsW : s + 2 * W ≤ T)
    (hRpos : ∀ u, 0 ≤ Rs u)
    (hR : ∀ u, u ≤ T → Khi + δ ≤ K u → β * Rs u ≤ q)
    (hstep : ∀ u, u + 1 < T → K u ≤ K (u + 1) → Khi + δ < K (u + 1) →
      max (ws (u + 1) - ws u) 0 ≤ (Rs (u + 1) * K (u + 1) + ws (u + 1)) - (Rs u * K u + ws u))
    (hwage : ∀ u, u < T → K u ≤ K (u + 1) → Khi + δ < K (u + 1) → ws u ≤ ws (u + 1))
    (hfloor : ∀ j u, fl ≤ e j u)
    (hEmax : ∀ u, u ≤ T → ∑ j, e j u ≤ Emax)
    (hW : (q ^ (1 / σ)) ^ W * Emax < fl) :
    K s ≤ Khi + δ := by
  classical
  by_contra hlt
  push Not at hlt
  set θ := q ^ (1 / σ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hq0 _
  have hθ1 : θ < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
  have heat_le : ∀ j u, u ≤ T → e j u ≤ Emax := fun j u hu =>
    (single_le_sum (fun j _ => (h.pos j u).le) (mem_univ j)).trans (hEmax u hu)
  by_cases hW0 : W = 0
  · subst hW0
    obtain ⟨j0⟩ := h.one
    simp only [pow_zero, one_mul] at hW
    exact absurd (hfloor j0 s) (not_le.2 ((heat_le j0 s (by omega)).trans_lt hW))
  have hWpos : 0 < W := Nat.pos_of_ne_zero hW0
  -- the first crossing
  have hex : ∃ t, t ≤ s ∧ Khi + δ < K t := ⟨s, le_rfl, hlt⟩
  set t0 := Nat.find hex with ht0d
  obtain ⟨ht0s, ht0K⟩ := Nat.find_spec hex
  have ht0pos : 0 < t0 := by
    rcases Nat.eq_zero_or_pos t0 with h0 | h0
    · rw [h0] at ht0K; linarith
    · exact h0
  have hprev : K (t0 - 1) ≤ Khi + δ := by
    by_contra hc
    push Not at hc
    exact Nat.find_min' hex (m := t0 - 1) ⟨by omega, hc⟩ (by omega)
  -- one rise step, as in `seq_never_above`
  have step_rise : ∀ u, u + 1 < T → K u ≤ K (u + 1) → Khi + δ < K (u + 1) →
      K (u + 1) ≤ K (u + 2) := by
    intro u hu h1 h2
    have k0 : β * Rs (u + 1) ≤ 1 := (hR (u + 1) (by omega) h2.le).trans hq1.le
    have k1 : ∀ j, e j (u + 1) - e j u ≤ max (l j * (ws (u + 1) - ws u)) 0 := fun j => by
      rcases (h.nonneg j (u + 1)).eq_or_lt with g | g
      · have g1 := h.eat j (u + 1)
        have g2 := h.eat j u
        rw [← g] at g1 g2
        have g3 := h.nonneg j (u + 1 + 1)
        have g4 := mul_nonneg (hRpos u) (h.nonneg j u)
        have g5 : e j (u + 1) - e j u ≤ l j * (ws (u + 1) - ws u) := by linarith
        exact g5.trans (le_max_left _ _)
      · have g1 := eats_less (y := e j (u + 1)) hσ one_pos (h.pos j u) (by
          rw [h.save j u g]
          exact mul_le_mul_of_nonneg_right k0 (Real.rpow_nonneg (h.pos j _).le _))
        rw [Real.one_rpow, one_mul] at g1
        have g2 : e j (u + 1) - e j u ≤ 0 := by linarith
        exact g2.trans (le_max_right _ _)
    have hsum : ∑ j, max (l j * (ws (u + 1) - ws u)) 0 = max (ws (u + 1) - ws u) 0 := by
      by_cases hΔ : 0 ≤ ws (u + 1) - ws u
      · rw [max_eq_left hΔ, sum_congr rfl (fun j _ => max_eq_left (mul_nonneg (h.works j).le hΔ)),
          ← sum_mul, h.work_all, one_mul]
      · rw [max_eq_right (le_of_not_ge hΔ)]
        exact sum_eq_zero fun j _ =>
          max_eq_right (mul_nonpos_of_nonneg_of_nonpos (h.works j).le (le_of_not_ge hΔ))
    have k2 := (sum_le_sum fun j (_ : j ∈ univ) => k1 j).trans hsum.le
    rw [sum_sub_distrib, h.all_eat, h.all_eat] at k2
    have k3 := hstep u hu h1 h2
    have e1 : u + 1 + 1 = u + 2 := by omega
    rw [e1] at k2
    linarith
  -- capital rises from the first crossing to `T`
  have hchain : ∀ u, t0 ≤ u → u ≤ T → Khi + δ < K u ∧ (u < T → K u ≤ K (u + 1)) := by
    intro u hu huT
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
    induction d with
    | zero =>
      refine ⟨ht0K, fun hT => ?_⟩
      have h1 := step_rise (t0 - 1) (by omega) (by
        have e1 : t0 - 1 + 1 = t0 := by omega
        rw [e1]; exact hprev.trans ht0K.le) (by
        have e1 : t0 - 1 + 1 = t0 := by omega
        rw [e1]; exact ht0K)
      have e1 : t0 - 1 + 1 = t0 := by omega
      have e2 : t0 - 1 + 2 = t0 + 1 := by omega
      rw [e1, e2] at h1
      exact h1
    | succ d ih =>
      have hdT : t0 + d ≤ T := by omega
      obtain ⟨hb, hrise⟩ := ih hdT
      have hlt' : t0 + d < T := by omega
      have hr := hrise hlt'
      have hb' : Khi + δ < K (t0 + d + 1) := hb.trans_le hr
      refine ⟨by have e1 : t0 + (d + 1) = t0 + d + 1 := by omega; rw [e1]; exact hb', fun hT => ?_⟩
      have h1 := step_rise (t0 + d) (by omega) hr hb'
      have e1 : t0 + (d + 1) = t0 + d + 1 := by omega
      have e2 : t0 + d + 2 = t0 + (d + 1) + 1 := by omega
      rw [e1, ← e2]
      exact h1
  -- a holder's meal falls
  have fall : ∀ j u, t0 ≤ u → u < T → 0 < A j (u + 1) → e j (u + 1) ≤ θ * e j u :=
    fun j u hu huT g => eats_less hσ hq0 (h.pos j u) (by
      rw [h.save j u g]
      exact mul_le_mul_of_nonneg_right
        (hR (u + 1) (by omega) (hchain (u + 1) (by omega) (by omega)).1.le)
        (Real.rpow_nonneg (h.pos j _).le _))
  -- everybody is out within the first window
  have out : ∀ j, ∃ v, t0 < v ∧ v ≤ t0 + W ∧ A j v = 0 := by
    intro j
    by_cases hall : ∀ u, t0 ≤ u → u < t0 + W → 0 < A j (u + 1)
    · exfalso
      have hfall : ∀ d, d ≤ W → e j (t0 + d) ≤ θ ^ d * e j t0 := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have g1 := fall j (t0 + d) (by omega) (by omega) (hall _ (by omega) (by omega))
          have g2 := ih (by omega)
          have e1 : t0 + (d + 1) = t0 + d + 1 := by omega
          rw [e1, pow_succ', mul_assoc]
          exact g1.trans (mul_le_mul_of_nonneg_left g2 hθ0.le)
      have g1 := hfall W le_rfl
      have g2 : θ ^ W * e j t0 ≤ θ ^ W * Emax :=
        mul_le_mul_of_nonneg_left (heat_le j t0 (by omega)) (pow_nonneg hθ0.le _)
      exact absurd (hfloor j (t0 + W)) (not_le.2 ((g1.trans g2).trans_lt hW))
    · push Not at hall
      obtain ⟨u, hu1, hu2, hu3⟩ := hall
      exact ⟨u + 1, by omega, by omega,
        le_antisymm (le_of_not_gt hu3) (h.nonneg j (u + 1))⟩
  -- who is out stays out through the second window
  have stay : ∀ j v, t0 ≤ v → v ≤ T - W → A j v = 0 → A j (T - W + 1) = 0 := by
    intro j v hv1 hv2 hv3
    have key : ∀ d, v + d ≤ T - W + 1 → A j (v + d) = 0 := by
      intro d
      induction d with
      | zero => intro _; simpa using hv3
      | succ d ih =>
        intro hd
        have hu : v + d ≤ T - W := by omega
        have hzero : A j (v + d) = 0 := ih (by omega)
        by_contra hne
        have hpos : 0 < A j (v + d + 1) :=
          lt_of_le_of_ne (h.nonneg j _) (Ne.symm (by
            have e1 : v + (d + 1) = v + d + 1 := by omega
            rw [e1] at hne; exact hne))
        set u := v + d with hud
        have huT : u ≤ T - W := hu
        have hut0 : t0 ≤ u := by omega
        have hlt_eat : e j u < l j * ws u := by
          have g1 := h.eat j u
          rw [hzero, mul_zero, zero_add] at g1
          linarith
        have hold : ∀ d', u + d' ≤ T → 0 < A j (u + d' + 1)
            ∧ e j (u + d') ≤ θ ^ d' * e j u ∧ e j (u + d') < l j * ws (u + d') := by
          intro d'
          induction d' with
          | zero => intro _; exact ⟨hpos, by simp, hlt_eat⟩
          | succ d' ih =>
            intro hd'
            obtain ⟨g1, g2, g3⟩ := ih (by omega)
            have hu' : u + d' < T := by omega
            have gfall := fall j (u + d') (by omega) hu' g1
            have e1 : u + (d' + 1) = u + d' + 1 := by omega
            have hw : ws (u + d') ≤ ws (u + d' + 1) :=
              hwage (u + d') hu' ((hchain (u + d') (by omega) (by omega)).2 hu')
                (hchain (u + d' + 1) (by omega) (by omega)).1
            have hlt' : e j (u + d' + 1) < l j * ws (u + d' + 1) := by
              have v1 : θ * e j (u + d') < e j (u + d') :=
                mul_lt_of_lt_one_left (h.pos j _) hθ1
              have v2 := mul_le_mul_of_nonneg_left hw (h.works j).le
              linarith
            have hpos' : 0 < A j (u + d' + 1 + 1) := by
              have g4 := h.eat j (u + d' + 1)
              have g5 := mul_nonneg (hRpos (u + d' + 1)) g1.le
              linarith
            refine ⟨by rw [e1]; exact hpos', ?_, by rw [e1]; exact hlt'⟩
            rw [e1, pow_succ', mul_assoc]
            exact gfall.trans (mul_le_mul_of_nonneg_left g2 hθ0.le)
        obtain ⟨-, g2, -⟩ := hold (T - u) (by omega)
        have e1 : u + (T - u) = T := by omega
        rw [e1] at g2
        have g3 : θ ^ (T - u) * e j u ≤ θ ^ W * Emax := by
          refine mul_le_mul (pow_le_pow_of_le_one hθ0.le hθ1.le (by omega))
            (heat_le j u (by omega)) (h.pos j u).le (pow_nonneg hθ0.le _)
        exact absurd (hfloor j T) (not_le.2 ((g2.trans g3).trans_lt hW))
    have h1 := key (T - W + 1 - v) (by omega)
    have e1 : v + (T - W + 1 - v) = T - W + 1 := by omega
    rw [e1] at h1
    exact h1
  -- nobody holds at `T - W + 1`, but capital there is above the barrier
  have hnone : ∀ j, A j (T - W + 1) = 0 := by
    intro j
    obtain ⟨v, hv1, hv2, hv3⟩ := out j
    exact stay j v (by omega) (by omega) hv3
  have hK0 : K (T - W + 1) = 0 := by
    rw [← h.own (T - W + 1), sum_eq_zero fun j _ => hnone j]
  have hKb := (hchain (T - W + 1) (by omega) (by omega)).1
  rw [hK0] at hKb
  linarith

/-- **Capital that starts above its rest never falls below it (PROVED)**, whoever owns what. -/
theorem never_below (hσ : 0 < σ) (hβ : 0 < β) (T : Tech R w) (h : Path σ β l R w K A e) {K1 : ℝ} (h1 : 0 < K1) (hR : β * R K1 = 1) (h0 : K1 ≤ K 0) (t : ℕ) :
    K1 ≤ K t := by
  obtain ⟨i⟩ := h.one
  induction t with
  | zero => exact h0
  | succ t ih =>
    by_contra hlt
    push Not at hlt
    set G := R K1 * K1 + w K1 with hG
    have hGl : ∀ s, K s ≤ K1 → R (K s) * K s + w (K s) ≤ G := fun s hs => add_le_add (T.all_up (h.cap s) hs) (T.wage_up (h.cap s) hs)
    have hGt : G ≤ R (K t) * K t + w (K t) := add_le_add (T.all_up h1 ih) (T.wage_up h1 ih)
    set ε := ∑ j, e j t - (G - K1) with hε
    have hε0 : 0 < ε := by rw [hε, h.all_eat]; linarith
    -- below the rest, everybody eats more at each date
    have up : ∀ s, K (s + 1) ≤ K1 → ∀ j, e j s ≤ e j (s + 1) := fun s hs j => by
      have k1 : 1 ≤ β * R (K (s + 1)) := by
        rcases hs.eq_or_lt with h2 | h2
        · rw [h2, hR]
        · have := mul_lt_mul_of_pos_left (T.falls (h.cap _) h2) hβ
          linarith
      have k2 := eats_more hσ one_pos (h.pos j s) (h.pos j (s + 1)) (by
        rw [one_mul]
        refine le_trans ?_ (h.save_ge j s)
        exact le_mul_of_one_le_left (Real.rpow_nonneg (h.pos j _).le _) k1)
      rwa [Real.one_rpow, one_mul] at k2
    have key : ∀ s, K (t + 1 + s) < K1 ∧ ∑ j, e j t ≤ ∑ j, e j (t + 1 + s) := fun s => by
      induction s with
      | zero => exact ⟨hlt, sum_le_sum fun j _ => up t hlt.le j⟩
      | succ s ih2 =>
        have k1 := h.all_eat (t + 1 + s)
        have k2 := hGl _ ih2.1.le
        have k3 : K (t + 1 + s + 1) < K1 := by linarith
        exact ⟨k3, ih2.2.trans (sum_le_sum fun j _ => up _ k3.le j)⟩
    have low : ∀ s, K (t + 1 + s + 1) ≤ K1 - ε := fun s => by
      have k1 := h.all_eat (t + 1 + s)
      have k2 := hGl _ (key s).1.le
      linarith [(key s).2]
    have hKε : 0 < K1 - ε := (h.cap _).trans_le (low 0)
    set q := β * R (K1 - ε) with hq
    have hq1 : 1 < q := by
      have := mul_lt_mul_of_pos_left (T.falls hKε (by linarith : K1 - ε < K1)) hβ
      linarith
    have hθ : 1 < q ^ (1 / σ) := Real.one_lt_rpow hq1 (by positivity)
    have grow : ∀ s, (q ^ (1 / σ)) ^ s * e i (t + 1) ≤ e i (t + 1 + s) := fun s => by
      induction s with
      | zero => simp
      | succ s ih2 =>
        have k1 : q ≤ β * R (K (t + 1 + s + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ hβ.le
          rcases (low s).eq_or_lt with h2 | h2
          · rw [h2]
          · exact (T.falls (h.cap _) h2).le
        have k2 := eats_more hσ (by linarith : 0 < q) (h.pos i (t + 1 + s)) (h.pos i (t + 1 + s + 1))
          ((mul_le_mul_of_nonneg_right k1 (Real.rpow_nonneg (h.pos i _).le _)).trans (h.save_ge i _))
        rw [pow_succ']
        have := mul_le_mul_of_nonneg_left ih2 (by linarith : 0 ≤ q ^ (1 / σ))
        show _ ≤ e i (t + 1 + s + 1)
        linarith
    have hinf : Tendsto (fun s => (q ^ (1 / σ)) ^ s * e i (t + 1)) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt hθ).atTop_mul_const (h.pos i _)
    obtain ⟨s, hs⟩ := (hinf.eventually_gt_atTop G).exists
    have k1 := h.all_eat (t + 1 + s)
    have k2 := hGl _ (key s).1.le
    have k3 := single_le_sum (fun j _ => (h.pos j (t + 1 + s)).le) (mem_univ i)
    linarith [grow s, h.cap (t + 1 + s + 1)]

/-- **Capital that starts below its rest never passes it (PROVED)**, whoever owns what. A household that has run out of claims may eat more as wages rise. It cannot eat more than the rise in its pay, so all together still save. -/
theorem never_above (hσ : 0 < σ) (hβ : 0 < β) (T : Tech R w) (h : Path σ β l R w K A e) {K1 : ℝ} (h1 : 0 < K1) (hR : β * R K1 = 1) (h0 : K 0 ≤ K1) (t : ℕ) :
    K t ≤ K1 := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    by_contra hlt
    push Not at hlt
    -- capital rises for ever
    have rise : ∀ s, K (t + s) ≤ K (t + s + 1) ∧ K1 < K (t + s + 1) := fun s => by
      induction s with
      | zero => exact ⟨ih.trans hlt.le, hlt⟩
      | succ s ih2 =>
        obtain ⟨u1, u2⟩ := ih2
        have k0 : β * R (K (t + s + 1)) ≤ 1 := by
          have := mul_lt_mul_of_pos_left (T.falls h1 u2) hβ
          linarith
        have k1 : ∀ j, e j (t + s + 1) - e j (t + s) ≤ l j * (w (K (t + s + 1)) - w (K (t + s))) := fun j => by
          have g0 := mul_nonneg (h.works j).le (sub_nonneg.2 (T.wage_up (h.cap (t + s)) u1))
          rcases (h.nonneg j (t + s + 1)).eq_or_lt with g | g
          · have g1 := h.eat j (t + s + 1)
            have g2 := h.eat j (t + s)
            rw [← g] at g1 g2
            have g3 := h.nonneg j (t + s + 1 + 1)
            have g4 := mul_nonneg (T.ret_pos (h.cap (t + s))).le (h.nonneg j (t + s))
            linarith
          · have g1 := eats_less (y := e j (t + s + 1)) hσ one_pos (h.pos j (t + s)) (by
              rw [h.save j _ g]
              exact mul_le_mul_of_nonneg_right k0 (Real.rpow_nonneg (h.pos j _).le _))
            rw [Real.one_rpow, one_mul] at g1
            linarith
        have k2 := sum_le_sum fun j (_ : j ∈ univ) => k1 j
        rw [sum_sub_distrib, ← sum_mul, h.work_all, one_mul, h.all_eat, h.all_eat] at k2
        have k3 := T.all_up (h.cap (t + s)) u1
        have k4 : K (t + s + 1) ≤ K (t + s + 1 + 1) := by linarith
        exact ⟨k4, u2.trans_le k4⟩
    set K2 := K (t + 1) with hK2
    have mono : ∀ s s', s ≤ s' → K (t + s) ≤ K (t + s') := fun s s' hs => by
      induction s', hs using Nat.le_induction with
      | base => exact le_rfl
      | succ n _ ih2 => exact ih2.trans (rise n).1
    set q := β * R K2 with hq
    have hq0 : 0 < q := mul_pos hβ (T.ret_pos (h.cap _))
    have hq1 : q < 1 := by
      have := mul_lt_mul_of_pos_left (T.falls h1 hlt) hβ
      linarith
    set θ := q ^ (1 / σ) with hθ
    have hθ0 : 0 < θ := Real.rpow_pos_of_pos hq0 _
    have hθ1 : θ < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
    have fall : ∀ s, 1 ≤ s → ∀ j, 0 < A j (t + s + 1) → e j (t + s + 1) ≤ θ * e j (t + s) := fun s hs j g =>
      eats_less hσ hq0 (h.pos j _) (by
        rw [h.save j _ g]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hβ.le) (Real.rpow_nonneg (h.pos j _).le _)
        rcases (mono 1 (s + 1) (by omega)).eq_or_lt with g1 | g1
        · exact (congrArg R g1).ge
        · exact (T.falls (h.cap _) g1).le)
    -- nobody holds for ever
    have out : ∀ j s, 1 ≤ s → ∃ s', s ≤ s' ∧ A j (t + s' + 1) = 0 := fun j s hs => by
      by_contra hno
      push Not at hno
      have g0 : ∀ s', s ≤ s' → 0 < A j (t + s' + 1) := fun s' hs' => lt_of_le_of_ne (h.nonneg j _) (hno s' hs').symm
      have hg : 0 < l j * w (K (t + s)) := mul_pos (h.works j) (T.wage_pos (h.cap _))
      obtain ⟨fl, f0, f1⟩ := h.floor j (t + s) hg fun s' hs' => by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ s' by omega)
        exact mul_le_mul_of_nonneg_left (T.wage_up (h.cap _) (mono s r (by omega))) (h.works j).le
      have g1 : ∀ d, e j (t + s + d) ≤ θ ^ d * e j (t + s) := fun d => by
        induction d with
        | zero => simp
        | succ d ih2 =>
          have g2 := fall (s + d) (by omega) j (g0 _ (by omega))
          simp only [← Nat.add_assoc] at g2
          rw [pow_succ', mul_assoc]
          exact g2.trans (mul_le_mul_of_nonneg_left ih2 hθ0.le)
      have g2 : Tendsto (fun d => θ ^ d * e j (t + s)) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const (e j (t + s))
      obtain ⟨d, hd⟩ := (g2.eventually_lt_const f0).exists
      exact absurd (f1 (t + s + d)) (not_le.2 ((g1 d).trans_lt hd))
    -- and who has run out never comes back
    have stay : ∀ j s, 1 ≤ s → A j (t + s + 1) = 0 → A j (t + s + 1 + 1) = 0 := fun j s hs g => by
      by_contra hne
      have g0 : 0 < A j (t + s + 1 + 1) := lt_of_le_of_ne (h.nonneg j _) (Ne.symm hne)
      have g1 : ∀ d, 0 < A j (t + (s + 1 + d) + 1) ∧ e j (t + (s + 1 + d)) < l j * w (K (t + (s + 1 + d))) := fun d => by
        induction d with
        | zero =>
          refine ⟨g0, ?_⟩
          have := h.eat j (t + s + 1)
          rw [g, mul_zero, zero_add] at this
          show e j (t + s + 1) < l j * w (K (t + s + 1))
          have : 0 < A j (t + s + 1 + 1) := g0
          linarith
        | succ d ih2 =>
          obtain ⟨v1, v2⟩ := ih2
          have v3 := fall (s + 1 + d) (by omega) j v1
          have v4 : e j (t + (s + 1 + d) + 1) < l j * w (K (t + (s + 1 + d) + 1)) := by
            have v5 := mul_le_mul_of_nonneg_left (T.wage_up (h.cap _) (rise (s + 1 + d)).1) (h.works j).le
            have v6 : θ * e j (t + (s + 1 + d)) ≤ 1 * e j (t + (s + 1 + d)) := mul_le_mul_of_nonneg_right hθ1.le (h.pos j _).le
            linarith
          have v7 := h.eat j (t + (s + 1 + d) + 1)
          have v8 := mul_nonneg (T.ret_pos (h.cap (t + (s + 1 + d) + 1))).le (h.nonneg j (t + (s + 1 + d) + 1))
          exact ⟨by show 0 < A j (t + (s + 1 + d) + 1 + 1); linarith, v4⟩
      obtain ⟨s', v1, v2⟩ := out j (s + 1) (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le v1
      exact (g1 d).1.ne' v2
    have gone : ∀ j, ∃ s, 1 ≤ s ∧ ∀ s', s ≤ s' → A j (t + s' + 1) = 0 := fun j => by
      obtain ⟨s, v1, v2⟩ := out j 1 le_rfl
      refine ⟨s, v1, fun s' hs' => ?_⟩
      induction s', hs' using Nat.le_induction with
      | base => exact v2
      | succ n hn ih2 => exact stay j n (v1.trans hn) ih2
    choose s v1 v2 using gone
    have v3 := h.own (t + univ.sup s + 1)
    rw [sum_eq_zero fun j _ => v2 j _ (le_sup (mem_univ j))] at v3
    exact (h.cap _).ne v3

/-- **Who loses from a path (PROVED).** Its first date costs at least `g` at the prices of the rest, and no later date gives more than `D`. When `D` for ever is worth less than `g`, it is worse off over its life, and the loss does not
fade with the last date looked at. -/
theorem loses {β σ c g D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hβ : 0 < β) (hβ1 : β < 1) {l w0 : ℝ} {R w A : ℕ → ℝ} (hA : ∀ t, 0 ≤ A t) (hc : 0 < c)
    (hrest : c = l * w0 + (1 / β - 1) * A 0) (hpos : ∀ t, 0 < R t * A t + l * w t - A (t + 1))
    (h0 : l * (w 0 - w0) + A 0 * (R 0 - 1 / β) ≤ -g) (h1 : ∀ t, l * (w (t + 1) - w0) + A (t + 1) * (R (t + 1) - 1 / β) ≤ D) (hD : 0 ≤ D)
    (hgD : D * β < g * (1 - β)) :
    ∃ η > 0, ∀ᶠ N in atTop, ∑ t ∈ range N, β ^ t * crraUtility σ (R t * A t + l * w t - A (t + 1)) + η ≤ ∑ t ∈ range N, β ^ t * crraUtility σ c := by
  obtain ⟨u0, u1⟩ := crra_supergradient_general hσ hσ1 hc
  set m := c ^ (-σ) with hm
  set L := g - D * β / (1 - β) with hL
  have h1β : 0 < 1 - β := by linarith
  have hL0 : 0 < L := by rw [hL, sub_pos, div_lt_iff₀ h1β]; exact hgD
  refine ⟨m * (L / 2), mul_pos u0 (by linarith), ?_⟩
  have hlim : Tendsto (fun N : ℕ => β ^ N * A 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const (A 0)
  have ev := hlim.eventually_lt_const (show 0 < L / 2 by linarith)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ev
  filter_upwards [eventually_ge_atTop (N0 + 1)] with M hM
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have hN := hN0 N (by omega)
  have k1 : ∑ t ∈ range (N + 1), β ^ t * crraUtility σ (R t * A t + l * w t - A (t + 1))
      ≤ ∑ t ∈ range (N + 1), β ^ t * crraUtility σ c + m * ∑ t ∈ range (N + 1), β ^ t * ((R t * A t + l * w t - A (t + 1)) - c) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have := mul_le_mul_of_nonneg_left (u1 _ (hpos t)) (pow_pos hβ t).le
    linarith
  have k0 : ∑ t ∈ range (N + 1), β ^ t * ((R t * A t + l * w t - A (t + 1)) - c)
      = ∑ t ∈ range N, β ^ (t + 1) * (l * (w (t + 1) - w0) + A (t + 1) * (R (t + 1) - 1 / β)) + (l * (w 0 - w0) + A 0 * (R 0 - 1 / β))
        - β ^ N * (A (N + 1) - A 0) := by
    rw [hrest, account hβ.ne', sum_range_succ', pow_zero, one_mul]
  rw [k0] at k1
  have k2 : ∑ t ∈ range N, β ^ (t + 1) * (l * (w (t + 1) - w0) + A (t + 1) * (R (t + 1) - 1 / β)) ≤ D * β / (1 - β) := by
    have k3 : ∑ t ∈ range N, β ^ (t + 1) * (l * (w (t + 1) - w0) + A (t + 1) * (R (t + 1) - 1 / β)) ≤ ∑ t ∈ range N, D * β * β ^ t :=
      sum_le_sum fun t _ => (mul_le_mul_of_nonneg_left (h1 t) (pow_pos hβ _).le).trans (le_of_eq (by rw [pow_succ]; ring))
    refine k3.trans ?_
    rw [← mul_sum, div_eq_mul_inv, geom_sum_eq hβ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hD hβ.le)
    exact mul_le_of_le_one_left (inv_pos.2 h1β).le (by linarith [pow_pos hβ N])
  have k4 := mul_nonneg (pow_pos hβ N).le (hA (N + 1))
  have k5 : ∑ t ∈ range N, β ^ (t + 1) * (l * (w (t + 1) - w0) + A (t + 1) * (R (t + 1) - 1 / β)) + (l * (w 0 - w0) + A 0 * (R 0 - 1 / β))
      - β ^ N * (A (N + 1) - A 0) ≤ -(L / 2) := by rw [mul_sub]; linarith
  have k6 := mul_le_mul_of_nonneg_left k5 u0.le
  linarith

/-- **Who loses from a path, with a worse bound from a later date (PROVED).** As `loses`, but from date `T` on each later date may gain up to `D + D2` at the prices of the rest instead of `D`. The extra part is discounted by `β ^ T`, so for `T` large it is worth little against a first date that costs `g`. This is the form an undo at date `T` needs: the wage term after the undo is of first order in the levy, not second order as `D` is, but it only starts at `T`. -/
theorem loses_two_date {β σ c g D D2 : ℝ} {T : ℕ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hβ : 0 < β) (hβ1 : β < 1) {l w0 : ℝ} {R w A : ℕ → ℝ} (hA : ∀ t, 0 ≤ A t) (hc : 0 < c)
    (hrest : c = l * w0 + (1 / β - 1) * A 0) (hpos : ∀ t, 0 < R t * A t + l * w t - A (t + 1))
    (h0 : l * (w 0 - w0) + A 0 * (R 0 - 1 / β) ≤ -g)
    (h1 : ∀ t, l * (w (t + 1) - w0) + A (t + 1) * (R (t + 1) - 1 / β) ≤ D + (if T ≤ t + 1 then D2 else 0)) (hD : 0 ≤ D) (hD2 : 0 ≤ D2)
    (hgD : D * β + D2 * β ^ T < g * (1 - β)) :
    ∃ η > 0, ∀ᶠ N in atTop, ∑ t ∈ range N, β ^ t * crraUtility σ (R t * A t + l * w t - A (t + 1)) + η ≤ ∑ t ∈ range N, β ^ t * crraUtility σ c := by
  obtain ⟨u0, u1⟩ := crra_supergradient_general hσ hσ1 hc
  set m := c ^ (-σ) with hm
  set L := g - (D * β + D2 * β ^ T) / (1 - β) with hL
  have h1β : 0 < 1 - β := by linarith
  have hL0 : 0 < L := by rw [hL, sub_pos, div_lt_iff₀ h1β]; exact hgD
  refine ⟨m * (L / 2), mul_pos u0 (by linarith), ?_⟩
  have hlim : Tendsto (fun N : ℕ => β ^ N * A 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const (A 0)
  have ev := hlim.eventually_lt_const (show 0 < L / 2 by linarith)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ev
  filter_upwards [eventually_ge_atTop (N0 + 1)] with M hM
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have hN := hN0 N (by omega)
  have k1 : ∑ t ∈ range (N + 1), β ^ t * crraUtility σ (R t * A t + l * w t - A (t + 1))
      ≤ ∑ t ∈ range (N + 1), β ^ t * crraUtility σ c + m * ∑ t ∈ range (N + 1), β ^ t * ((R t * A t + l * w t - A (t + 1)) - c) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have := mul_le_mul_of_nonneg_left (u1 _ (hpos t)) (pow_pos hβ t).le
    linarith
  have k0 : ∑ t ∈ range (N + 1), β ^ t * ((R t * A t + l * w t - A (t + 1)) - c)
      = ∑ t ∈ range N, β ^ (t + 1) * (l * (w (t + 1) - w0) + A (t + 1) * (R (t + 1) - 1 / β)) + (l * (w 0 - w0) + A 0 * (R 0 - 1 / β))
        - β ^ N * (A (N + 1) - A 0) := by
    rw [hrest, account hβ.ne', sum_range_succ', pow_zero, one_mul]
  rw [k0] at k1
  have hgeom : ∑ u ∈ range (N + 1), β ^ u ≤ 1 / (1 - β) := by
    have hb1 : β - 1 ≠ 0 := sub_ne_zero.2 hβ1.ne
    have hb2 : (1 : ℝ) - β ≠ 0 := ne_of_gt h1β
    rw [geom_sum_eq hβ1.ne, show (β ^ (N + 1) - 1) / (β - 1) = (1 - β ^ (N + 1)) / (1 - β) by field_simp; ring,
      div_le_iff₀ h1β, one_div, inv_mul_cancel₀ hb2]
    linarith [pow_pos hβ (N + 1)]
  have hite : ∑ t ∈ range N, (if T ≤ t + 1 then β ^ (t + 1) else 0) ≤ β ^ T / (1 - β) := by
    rw [← sum_filter]
    have himg : ∑ t ∈ (range N).filter (fun t => T ≤ t + 1), β ^ (t + 1)
        = β ^ T * ∑ u ∈ ((range N).filter (fun t => T ≤ t + 1)).image (fun t => t + 1 - T), β ^ u := by
      rw [mul_sum, sum_image (fun x hx y hy hxy => by
        have hx2 := (mem_filter.1 hx).2
        have hy2 := (mem_filter.1 hy).2
        omega)]
      refine sum_congr rfl fun t ht => ?_
      have ht2 := (mem_filter.1 ht).2
      show β ^ (t + 1) = β ^ T * β ^ (t + 1 - T)
      rw [← pow_add]
      congr 1
      omega
    rw [himg]
    have hsub : ((range N).filter (fun t => T ≤ t + 1)).image (fun t => t + 1 - T) ⊆ range (N + 1) := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hu
      have htN := mem_range.1 (mem_filter.1 ht).1
      exact mem_range.2 (by omega)
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => (pow_pos hβ u).le)
    have := mul_le_mul_of_nonneg_left (hle.trans hgeom) (pow_pos hβ T).le
    rwa [mul_one_div] at this
  have k2 : ∑ t ∈ range N, β ^ (t + 1) * (l * (w (t + 1) - w0) + A (t + 1) * (R (t + 1) - 1 / β)) ≤ (D * β + D2 * β ^ T) / (1 - β) := by
    have k3 : ∑ t ∈ range N, β ^ (t + 1) * (l * (w (t + 1) - w0) + A (t + 1) * (R (t + 1) - 1 / β))
        ≤ ∑ t ∈ range N, (D * β * β ^ t + D2 * (if T ≤ t + 1 then β ^ (t + 1) else 0)) := by
      refine sum_le_sum fun t _ => ?_
      have g1 := mul_le_mul_of_nonneg_left (h1 t) (pow_pos hβ (t + 1)).le
      have g2 : β ^ (t + 1) * (D + (if T ≤ t + 1 then D2 else 0)) = D * β * β ^ t + D2 * (if T ≤ t + 1 then β ^ (t + 1) else 0) := by
        by_cases ht : T ≤ t + 1 <;> simp [ht, pow_succ] <;> ring
      linarith
    refine k3.trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have g3 : D * β * ∑ t ∈ range N, β ^ t ≤ D * β / (1 - β) := by
      have hle : ∑ t ∈ range N, β ^ t ≤ 1 / (1 - β) := by
        refine (sum_le_sum_of_subset_of_nonneg (fun u hu => mem_range.2 (Nat.lt_succ_of_lt (mem_range.1 hu))) (fun u _ _ => (pow_pos hβ u).le)).trans hgeom
      have := mul_le_mul_of_nonneg_left hle (mul_nonneg hD hβ.le)
      rwa [mul_one_div] at this
    have g4 : D2 * ∑ t ∈ range N, (if T ≤ t + 1 then β ^ (t + 1) else 0) ≤ D2 * β ^ T / (1 - β) := by
      have := mul_le_mul_of_nonneg_left hite hD2
      rwa [← mul_div_assoc] at this
    have e1 : (D * β + D2 * β ^ T) / (1 - β) = D * β / (1 - β) + D2 * β ^ T / (1 - β) := by rw [add_div]
    linarith
  have k4 := mul_nonneg (pow_pos hβ N).le (hA (N + 1))
  have k5 : ∑ t ∈ range N, β ^ (t + 1) * (l * (w (t + 1) - w0) + A (t + 1) * (R (t + 1) - 1 / β)) + (l * (w 0 - w0) + A 0 * (R 0 - 1 / β))
      - β ^ N * (A (N + 1) - A 0) ≤ -(L / 2) := by rw [mul_sub]; linarith
  have k6 := mul_le_mul_of_nonneg_left k5 u0.le
  linarith

/-! ## The economy -/

section Economy

open CompleteLoopLongShare CompleteLoopOneOutcome CompleteLoopOutcomes CompleteLoopVoteMarket

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {W : VInf Unit I κ J} {lbar c lam Kb e : ℝ} {k : ℕ}
  {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}

/-- **The setting.** A certain future with financing always open and a steady levy `lam`. Compute is plentiful and does not wear out. Everybody works, and all have one patience and one curvature. Claims are divided in any way. -/
structure Steady (W : VInf Unit I κ J) (lbar : ℝ) (k : ℕ) (lam Kb e : ℝ) : Prop where
  base : VoteBase W.toVData lbar
  ok : InfOK W lbar k
  opened : ∀ n, W.kap n = 1
  levy : ∀ n, W.lam n = lam
  lasts : W.dc = 0
  rent_only : W.topUp = 0
  none : ∀ C, W.prod.Y C 0 = 0
  start : W.P.K0 ≤ Kb
  high : W.prod.top Kb ≤ W.P.δ * Kb
  room : W.prod.D Kb ≤ capTot W.P
  works : ∀ j, 0 < W.ℓ j
  β : ∀ i j, W.P.β i = W.P.β j
  σ : ∀ i j, W.σ i = W.σ j
  top : TopReg W.prod
  tangent : Tangent W.prod
  e_pos : 0 < e
  falls : Falls W.prod e

/-- The return at capital `K` when the levy is split at `τ`, with plenty of compute. -/
noncomputable def retAt (W : VInf Unit I κ J) (lam τ K : ℝ) : ℝ := (W.prod.α - τ * lam) * (W.prod.top K / K) + (1 - W.P.δ)

/-- Pay for all the work there. -/
noncomputable def payAt (W : VInf Unit I κ J) (lam τ K : ℝ) : ℝ := (W.prod.ω - (1 - τ) * lam) * W.prod.top K

namespace Steady

variable (S : Steady W lbar k lam Kb e)
include S

theorem levy_in : 0 ≤ lam ∧ lam ≤ lbar := ⟨S.levy (at' 0) ▸ S.ok.lam_nonneg _, S.levy (at' 0) ▸ S.ok.lam_le _⟩

theorem full {C K : ℝ} (hK : 0 < K) (hC : W.prod.D K ≤ C) : W.prod.Y C K = W.prod.top K :=
  le_antisymm (S.base.mreg.Y_le_top ((S.base.mreg.D_pos hK).trans_le hC) hK)
    ((S.top.full hK).trans (S.base.mreg.Y_mono (S.base.mreg.D_pos hK) hC hK le_rfl))

theorem top_pos {K : ℝ} (hK : 0 < K) : 0 < W.prod.top K := by
  rw [← S.full hK le_rfl]; exact S.base.mreg.Y_pos (S.base.mreg.D_pos hK) hK

theorem ratio_falls {K K' : ℝ} (hK : 0 < K) (h : K < K') : W.prod.top K' / K' < W.prod.top K / K := by
  have hK' := hK.trans h
  have h1 := S.falls (W.prod.D K') K K' (S.base.mreg.D_pos hK') hK h.le
  rw [S.full hK' le_rfl, S.full hK (S.base.mreg.D_mono hK h.le)] at h1
  have h2 : K / K' < 1 := (div_lt_one hK').2 h
  have h3 := mul_pos (div_pos (S.top_pos hK) hK) (mul_pos S.e_pos (sub_pos.2 h2))
  linarith

theorem covers {τ : ℝ} (hτ : τ ∈ Set.Icc W.tlo W.thi) : 0 < W.prod.α - τ * lam ∧ 0 < W.prod.ω - (1 - τ) * lam := by
  obtain ⟨h0, h1⟩ := S.levy_in
  have := S.base.tlo_nonneg
  have := S.base.thi_le_one
  constructor
  · have := mul_le_mul hτ.2 h1 h0 (by linarith [hτ.1, hτ.2])
    linarith [S.base.cap_ok]
  · have := mul_le_mul (by linarith [hτ.1] : 1 - τ ≤ 1 - W.tlo) h1 h0 (by linarith [hτ.1, hτ.2])
    linarith [S.base.wage_ok]

theorem tech {τ : ℝ} (hτ : τ ∈ Set.Icc W.tlo W.thi) : Tech (retAt W lam τ) (payAt W lam τ) := by
  obtain ⟨c1, c2⟩ := S.covers hτ
  have hd : 0 < 1 - W.P.δ := by linarith [S.base.δ_lt_one]
  refine ⟨fun hK h => ?_, fun {K K'} hK h => ?_, fun hK h => mul_le_mul_of_nonneg_left (S.base.mreg.top_mono hK h) c2.le,
    fun hK => add_pos (mul_pos c1 (div_pos (S.top_pos hK) hK)) hd, fun hK => mul_pos c2 (S.top_pos hK)⟩
  · have := mul_lt_mul_of_pos_left (S.ratio_falls hK h) c1
    unfold retAt; linarith
  · have e : ∀ {K}, 0 < K → retAt W lam τ K * K = (W.prod.α - τ * lam) * W.prod.top K + (1 - W.P.δ) * K := fun {K} hK => by
      unfold retAt; field_simp
    rw [e hK, e (hK.trans_le h)]
    exact add_le_add (mul_le_mul_of_nonneg_left (S.base.mreg.top_mono hK h) c1.le) (mul_le_mul_of_nonneg_left h hd.le)

/-- The split held at one value is the same setting. -/
theorem held {τ : ℝ} (hτ : τ ∈ Set.Icc W.tlo W.thi) : Steady (hold1 W τ) lbar k lam Kb e :=
  { S with
    base := hold1_base S.base hτ
    ok := ⟨S.ok.lam_nonneg, S.ok.lam_le, S.ok.open_or, S.ok.rows, S.ok.pr_pos, S.ok.pr_root, S.ok.pr_sum⟩ }

/-- **Every equilibrium of the setting is such a path (PROVED)**, when the split is the same at every date. -/
theorem path [W.PlainButBallot] {σ β : ℝ} (hσ : ∀ j, W.σ j = σ) (hβ : ∀ j, W.P.β j = β) (hc : c ≤ capTot W.P) (h : W.VoteEq c z a) {τ : ℝ} (hs : ∀ n, z n 2 = τ) :
    (∀ n, NodeLinks (W.full c) z a n) ∧ (∀ n, W.r c z n = retAt W lam τ (kN (W.full c) plain z n)) ∧ (∀ j n, W.y c z j n = W.ℓ j * payAt W lam τ (kN (W.full c) plain z n)) ∧
    Path σ β W.ℓ (retAt W lam τ) (payAt W lam τ) (fun t => kN (W.full c) plain z (at' t)) (fun j t => ain (W.house c) j (a j) (at' t)) fun j t => eat W c z a j t := by
  have b := S.base
  have hg := good_of_vote b S.ok S.rent_only S.lasts S.none S.start S.high S.room hc h
  have hl := links_of_good b S.ok hg
  have flat := plenty_flat b hg.plenty hg.K_pos hg.C_pos hg.floor hg.rent_only
  have hK := hg.K_pos
  have hY : ∀ n, yN (W.full c) plain z n = W.prod.top (kN (W.full c) plain z n) := fun n => S.full (hK n) (hg.plenty n)
  have hr : ∀ n, W.r c z n = retAt W lam τ (kN (W.full c) plain z n) := fun n => by
    have h1 := CoreOneWhenUnlike.all_ret (hl n)
    rw [(flat n).1, (flat n).2, hY, hs, S.levy] at h1
    refine mul_right_cancel₀ (hK n).ne' (h1.trans ?_)
    have := (hK n).ne'
    unfold retAt; field_simp; ring
  have hy : ∀ j n, W.y c z j n = W.ℓ j * payAt W lam τ (kN (W.full c) plain z n) := fun j n => by
    rw [VInf.PlainButBallot.y]
    show W.ℓ j * ((W.prod.ω - (1 - z n 2) * W.lam n) * yN (W.full c) plain z n) = _
    rw [hY, hs, S.levy]; rfl
  have hτ : τ ∈ Set.Icc W.tlo W.thi := hs (at' 0) ▸ (W.full c).wide (h.split_mem (at' 0))
  have T := S.tech hτ
  have hx : ∀ j t, ain (W.house c) j (a j) (at' (t + 1)) = a j (at' t) := fun j t => ain_succ j (a j) t
  refine ⟨hl, hr, hy, fun t => CoreReads.ain_sum b h.clear _, fun t => hK _, fun j t => ?_, fun j t => ?_, fun j t => h.pos j _, fun j t => ?_, fun j t g => ?_, S.works, b.ℓ_sum,
    fun j t0 g hg0 hw => ?_⟩
  · rcases t with _ | t
    · show 0 ≤ ain (W.house c) j (a j) (at' 0)
      rw [ain_zero]; exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
    · show 0 ≤ ain (W.house c) j (a j) (at' (t + 1))
      rw [hx]; exact (h.limits j _).1
  · show W.r c z (at' t) * ain (W.house c) j (a j) (at' t) + W.y c z j (at' t) - a j (at' t) = _
    rw [hr, hy, hx]
  · have := euler_ge b S.ok S.opened h j t
    rwa [hr, hσ, hβ] at this
  · have := euler_line b S.ok S.opened h (j := j) (t := t) (by rw [← hx]; exact g)
    rwa [hr, hσ, hβ] at this
  · have hp : ∀ t, 0 < W.ℓ j * payAt W lam τ (kN (W.full c) plain z (at' t)) := fun t => mul_pos (S.works j) (T.wage_pos (hK _))
    have h1 : ∀ N, ∃ g' > 0, ∀ t < N, g' ≤ W.ℓ j * payAt W lam τ (kN (W.full c) plain z (at' t)) := fun N => by
      induction N with
      | zero => exact ⟨1, one_pos, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
      | succ N ih =>
        obtain ⟨g', h2, h3⟩ := ih
        refine ⟨min g' (W.ℓ j * payAt W lam τ (kN (W.full c) plain z (at' N))), lt_min h2 (hp N), fun t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h4 | h4
        · exact (min_le_left _ _).trans (h3 t h4)
        · rw [h4]; exact min_le_right _ _
    obtain ⟨g', h2, h3⟩ := h1 t0
    have h5 : ∀ n, min g g' ≤ W.y c z j n := fun n => by
      rw [at_eq n, hy]
      rcases lt_or_ge n.1 t0 with h6 | h6
      · exact (min_le_right _ _).trans (h3 _ h6)
      · exact (min_le_left _ _).trans (hw _ h6)
    exact ⟨_, mul_pos (lt_min hg0 h2) (Real.rpow_pos_of_pos (by linarith [b.β_lt_one j] : 0 < 1 - W.P.β j) (1 / (W.σ j - 1))),
      fun t => even_floor b S.ok h (fun n => by rw [hr]; exact (T.ret_pos (hK n)).le) (lt_min hg0 h2) h5 (at' t)⟩

/-- What a date gives, at most, against the old rest at `K0` with the split `τ`, when the split is `τ'` and capital is `K` (PROVED). Output lies under its tangent. -/
theorem date_le {τ τ' K0 K x l : ℝ} (hτ' : τ' ∈ Set.Icc W.tlo W.thi) (hK0 : 0 < K0) (hK : 0 < K) (hx : 0 ≤ x) :
    l * (payAt W lam τ' K - payAt W lam τ K0) + x * K * (retAt W lam τ' K - retAt W lam τ K0)
      ≤ (l - x) * (payAt W lam τ' K - payAt W lam τ K0)
        + x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top K0 / K0) * (K - K0)) := by
  obtain ⟨c1, c2⟩ := S.covers hτ'
  have hα := S.base.mreg.α_pos
  have hω := S.base.mreg.ω_pos
  have hs : 0 < W.prod.α + W.prod.ω := by linarith
  have h1 := S.tangent (max (W.prod.D K0) (W.prod.D K)) K0 K hK0 hK (le_max_left _ _) (le_max_right _ _)
  rw [S.full hK0 (le_max_left _ _), S.full hK (le_max_right _ _)] at h1
  have h2 : W.prod.top K ≤ (W.prod.α * W.prod.top K0 / K0 * K + W.prod.ω * W.prod.top K0) / (W.prod.α + W.prod.ω) := by
    rw [le_div_iff₀ hs]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ W.prod.α + W.prod.ω - lam)
  have e1 : payAt W lam τ' K + K * (retAt W lam τ' K - retAt W lam τ K0) - payAt W lam τ K0
      = (W.prod.α + W.prod.ω - lam) * W.prod.top K - (W.prod.α - τ * lam) * (W.prod.top K0 / K0) * K - (W.prod.ω - (1 - τ) * lam) * W.prod.top K0 := by
    unfold payAt retAt; field_simp; ring
  have e2 : (W.prod.α + W.prod.ω - lam) * ((W.prod.α * W.prod.top K0 / K0 * K + W.prod.ω * W.prod.top K0) / (W.prod.α + W.prod.ω))
      - (W.prod.α - τ * lam) * (W.prod.top K0 / K0) * K - (W.prod.ω - (1 - τ) * lam) * W.prod.top K0
      = lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top K0 / K0) * (K - K0) := by
    field_simp; ring
  have h4 := mul_le_mul_of_nonneg_left (show payAt W lam τ' K + K * (retAt W lam τ' K - retAt W lam τ K0) - payAt W lam τ K0
    ≤ lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top K0 / K0) * (K - K0) by linarith) hx
  linarith

omit S in
/-- What the first date gives, exactly: capital has not moved yet (PROVED). -/
theorem first_date {τ τ' K0 x l : ℝ} (hK0 : 0 < K0) :
    l * (payAt W lam τ' K0 - payAt W lam τ K0) + x * K0 * (retAt W lam τ' K0 - retAt W lam τ K0) = -((τ - τ') * lam * W.prod.top K0 * (l - x)) := by
  unfold payAt retAt; field_simp; ring

end Steady

/-! ## The vote -/

/-- `j` is **worse off over its life** in the second outcome, by an amount that does not fade with the last date looked at. -/
def LifeLoss (W : VInf Unit I κ J) (c : ℝ) (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ) (W' : VInf Unit I κ J) (c' : ℝ) (z' : Plan (IHist Unit)) (a' : I → IHist Unit → ℝ) (j : I) : Prop :=
  ∃ η > 0, ∀ᶠ N in atTop, valN (W'.at c' z' (W'.y c' z')) 0 j (a' j) N + η ≤ valN (W.at c z (W.y c z)) 0 j (a j) N

/-- `j` **gains over its life** in the second outcome. This is the weak reading, as in the core's votes: some amount, at last dates as late as we like. -/
def LifeGain (W : VInf Unit I κ J) (c : ℝ) (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ) (W' : VInf Unit I κ J) (c' : ℝ) (z' : Plan (IHist Unit)) (a' : I → IHist Unit → ℝ) (j : I) : Prop :=
  ∃ η > 0, ∃ᶠ N in atTop, valN (W.at c z (W.y c z)) 0 j (a j) N + η ≤ valN (W'.at c' z' (W'.y c' z')) 0 j (a' j) N

theorem LifeLoss.no_gain {W' : VInf Unit I κ J} {c' : ℝ} {z' : Plan (IHist Unit)} {a' : I → IHist Unit → ℝ} {j : I} (h : LifeLoss W c z a W' c' z' a' j) :
    ¬ LifeGain W c z a W' c' z' a' j := by
  rintro ⟨η, h1, h2⟩
  obtain ⟨η', h3, h4⟩ := h
  obtain ⟨N, h5, h6⟩ := (h2.and_eventually h4).exists
  linarith

open CompleteLoopLongShareWorkers (still)

/-- The same people, technology, levy and first claims, under the voting rule `r` and with the ballot from `lo` to `hi`. `hold1 W τ` is one case, and `charter W r` is another. -/
def other (W : VInf Unit I κ J) (r : VotingRulesOnMenu.VotingRule I) (lo hi : ℝ) : VInf Unit I κ J :=
  { { W.toVData with rule := r, tlo := lo, thi := hi } with lam := W.lam, kap := W.kap, pr := W.pr }

instance (r : VotingRulesOnMenu.VotingRule I) (lo hi : ℝ) : (other W r lo hi).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The same economy under another ballot or rule.** The technology, the
primitives, labour, first claims and curvature of `W'` are those of `W`. The
ballot's limits, the voting rule and what differs by node may differ. Both
`other W r lo hi` and the charter sunset below are of this kind by construction,
with the same `toVData` parts that prices and shares use, and the same levy,
gate and chances where the construction says so. Results about an outcome in
such a setting are stated for an abstract `W'` with this hypothesis, not only
for `other W r lo hi`, and are not weakened: the prices `retAt`, `payAt` and
`resAt` and the two classes are identified exactly. For an abstract `W'` only
the five fields in the definition are pinned: the levy `lam` in the price
statements is the ambient parameter common to both sides, not a field of
`W'`, and the gate and chances are not pinned by `SameEconomy` itself; the
constructions `other` and `sunset` preserve them, and a `Steady` hypothesis
for `W'` is supplied separately where a result needs one. -/
def SameEconomy (W W' : VInf Unit I κ J) : Prop :=
  W'.prod = W.prod ∧ W'.P = W.P ∧ W'.ℓ = W.ℓ ∧ W'.x0 = W.x0 ∧ W'.σ = W.σ

theorem sameEconomy_other (r : VotingRulesOnMenu.VotingRule I) (lo hi : ℝ) :
    SameEconomy W (other W r lo hi) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem retAt_same {W' : VInf Unit I κ J} (hsame : SameEconomy W W') {τ K : ℝ} :
    retAt W' lam τ K = retAt W lam τ K := by
  unfold retAt; rw [hsame.1, hsame.2.1]

theorem payAt_same {W' : VInf Unit I κ J} (hsame : SameEconomy W W') {τ K : ℝ} :
    payAt W' lam τ K = payAt W lam τ K := by
  unfold payAt; rw [hsame.1]

theorem classes_same {W' : VInf Unit I κ J} (hsame : SameEconomy W W') {G : Finset I}
    (hC : CoreAboveStays.Classes W.toVData G) : CoreAboveStays.Classes W'.toVData G where
  works := by rw [hsame.2.2.1]; exact hC.works
  β := fun i j => by rw [hsame.2.1]; exact hC.β i j
  σ := fun i j => by rw [hsame.2.2.2.2]; exact hC.σ i j
  inside := fun i j hij => by rw [hsame.2.2.2.1, hsame.2.2.1]; exact hC.inside i j hij
  apart := fun i hi j hj => by
    rw [hsame.2.2.2.1, hsame.2.2.1]; exact hC.apart i hi j hj
  some_in := hC.some_in
  some_out := hC.some_out

/-- **A charter sunset clause (formalisation).** The same economy, the same
levy, gate and chances, and the same `toVData`, with the ballot pinned by the
charter to the single split `τ'` at nodes before date `T` and to the single
split `τ` from date `T` on, and the voting rule `r` at every node. The split
is **PAID** by the charter clause; it is not the voters' choice at `T`, and no
amendment or second vote on the rule is modelled. Voters still vote on the
split and on investment at every node, but the ballot leaves one split, so the
sunset sequence is forced by the ballot, not chosen. Whether voters at `T`
would keep such a clause, or rebase the rule, is **OPEN**. -/
def sunset (W : VInf Unit I κ J) (r : VotingRulesOnMenu.VotingRule I) (τ' τ : ℝ) (T : ℕ)
    (hτ' : τ' ∈ Set.Icc W.tlo W.thi) (hτ : τ ∈ Set.Icc W.tlo W.thi)
    (hq : 1 / 2 ≤ r.quota) (hc : ∀ j, Continuous fun x => r.weights x j) :
    VInf Unit I κ J :=
  { W with
    lo := fun n => if n.1 < T then τ' else τ
    hi := fun n => if n.1 < T then τ' else τ
    rl := fun _ => r
    keep :=
      { lq_pos := W.keep.lq_pos
        lq_le := W.keep.lq_le
        lab_low := W.keep.lab_low
        lab_sum := W.keep.lab_sum
        lab_shut := W.keep.lab_shut
        lo_ge := fun n => by
          show W.tlo ≤ (if n.1 < T then τ' else τ)
          by_cases hn : n.1 < T
          · rw [ite_eq_left hn]; exact hτ'.1
          · rw [ite_eq_right hn]; exact hτ.1
        lo_le := fun _ _ => le_rfl
        hi_le := fun n => by
          show (if n.1 < T then τ' else τ) ≤ W.thi
          by_cases hn : n.1 < T
          · rw [ite_eq_left hn]; exact hτ'.2
          · rw [ite_eq_right hn]; exact hτ.2
        quota := fun _ _ => hq
        cont := fun _ _ j => hc j } }

instance (r : VotingRulesOnMenu.VotingRule I) (τ' τ : ℝ) (T : ℕ)
    (hτ' : τ' ∈ Set.Icc W.tlo W.thi) (hτ : τ ∈ Set.Icc W.tlo W.thi)
    (hq : 1 / 2 ≤ r.quota) (hc : ∀ j, Continuous fun x => r.weights x j)
    [W.PlainButBallot] : (sunset W r τ' τ T hτ' hτ hq hc).PlainButBallot :=
  ⟨VInf.PlainButBallot.lq, VInf.PlainButBallot.lab, fun _ _ => rfl⟩

theorem sameEconomy_sunset (r : VotingRulesOnMenu.VotingRule I) (τ' τ : ℝ) (T : ℕ)
    (hτ' : τ' ∈ Set.Icc W.tlo W.thi) (hτ : τ ∈ Set.Icc W.tlo W.thi)
    (hq : 1 / 2 ≤ r.quota) (hc : ∀ j, Continuous fun x => r.weights x j) :
    SameEconomy W (sunset W r τ' τ T hτ' hτ hq hc) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The charter sunset setting is the same setting: only the ballot's limits
and the rule by node differ, and `Steady` names neither. -/
theorem Steady.sunset (S : Steady W lbar k lam Kb e) (r : VotingRulesOnMenu.VotingRule I)
    (τ' τ : ℝ) (T : ℕ) (hτ' : τ' ∈ Set.Icc W.tlo W.thi) (hτ : τ ∈ Set.Icc W.tlo W.thi)
    (hq : 1 / 2 ≤ r.quota) (hc : ∀ j, Continuous fun x => r.weights x j) :
    Steady (sunset W r τ' τ T hτ' hτ hq hc) lbar k lam Kb e := S

theorem Steady.charter (S : Steady W lbar k lam Kb e) {r : VotingRulesOnMenu.VotingRule I} (hq : 1 / 2 ≤ r.quota) (hc : ∀ j, Continuous fun x => r.weights x j) :
    Steady (CoreFirstCharter.charter W r) lbar k lam Kb e :=
  { S with base := (CoreAboveStays.under S.base S.ok hq hc).1, ok := (CoreAboveStays.under S.base S.ok hq hc).2 }

/-- **A path against the rest it leaves (PROVED).** The economy rests at the split `τ`. From the first date on the split is `τ'` for good, and everybody foresees the whole path. Take a household whose first date costs it something, and which gains at most `D` at
each later date. When `D` for ever is worth less than the first date, it loses over its life, in every equilibrium with the split `τ'` at every date, whatever the ballot and the voting rule that bring it there. -/
theorem rest_or_path [W.Plain] (S : Steady W lbar k lam Kb e) {τ τ' D : ℝ} (hτ' : τ' ∈ Set.Icc W.tlo W.thi)
    (h0 : W.VoteEq c (still W.P.K0 (capTot W.P) τ) fun j _ => W.x0 j * W.P.K0) (hc : c ≤ capTot W.P) {j : I} (hrest : W.P.β j * retAt W lam τ W.P.K0 = 1)
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {r : VotingRulesOnMenu.VotingRule I} {lo hi : ℝ} (S' : Steady (other W r lo hi) lbar k lam Kb e) (h : (other W r lo hi).VoteEq c' z a) (hs : ∀ n, z n 2 = τ') (hD : 0 ≤ D)
    (hd : ∀ t, let K := kN ((other W r lo hi).full c') plain z (at' (t + 1)); let x := xN ((other W r lo hi).full c') plain z a (at' (t + 1)) j
      (W.ℓ j - x) * (payAt W lam τ' K - payAt W lam τ W.P.K0) + x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K - W.P.K0)) ≤ D)
    (hgD : D * W.P.β j < (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j)) :
    LifeLoss W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) (other W r lo hi) c' z a j := by
  have hβ := S.base.reg.β_pos j
  have hK0 := S.base.reg.K0_pos
  have eR : retAt W lam τ W.P.K0 = 1 / W.P.β j := by rw [eq_div_iff hβ.ne']; linarith
  obtain ⟨-, r0, y0, -⟩ := S.path (fun i => S.σ i j) (fun i => S.β i j) hc h0 (fun _ => rfl)
  obtain ⟨-, r1, y1, P⟩ := S'.path (fun i => S.σ i j) (fun i => S.β i j) hc' h hs
  have kst : ∀ n, kN (W.full c) plain (still W.P.K0 (capTot W.P) τ) n = W.P.K0 := fun n => by unfold kN; split <;> rfl
  -- the meal at rest
  have m0 : ∀ n, cN (W.house c) (W.r c (still W.P.K0 (capTot W.P) τ)) (W.y c (still W.P.K0 (capTot W.P) τ)) j (fun _ => W.x0 j * W.P.K0) n
      = W.ℓ j * payAt W lam τ W.P.K0 + (1 / W.P.β j - 1) * (W.x0 j * W.P.K0) := fun n => by
    have hA : ain (W.house c) j (fun _ => W.x0 j * W.P.K0) n = W.x0 j * W.P.K0 := by unfold ain; split <;> rfl
    unfold cN
    rw [hA, r0, y0, kst, eR]; ring
  have hA0 : ain ((other W r lo hi).house c') j (a j) (at' 0) = W.x0 j * W.P.K0 := ain_zero j (a j)
  have hKz : kN ((other W r lo hi).full c') plain z (at' 0) = W.P.K0 := rfl
  have key := loses (σ := W.σ j) (g := (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j)) (D := D) (by linarith [S.base.σ_gt_one j]) (S.base.σ_gt_one j).ne'
    hβ (S.base.β_lt_one j) (l := W.ℓ j) (w0 := payAt W lam τ W.P.K0)
    (R := fun t => retAt W lam τ' (kN ((other W r lo hi).full c') plain z (at' t))) (w := fun t => payAt W lam τ' (kN ((other W r lo hi).full c') plain z (at' t)))
    (A := fun t => ain ((other W r lo hi).house c') j (a j) (at' t)) (fun t => P.nonneg j t)
    (c := W.ℓ j * payAt W lam τ W.P.K0 + (1 / W.P.β j - 1) * (W.x0 j * W.P.K0)) (by rw [← m0 (at' 0)]; exact h0.pos j _) (by rw [hA0])
    (fun t => by have := P.pos j t; rw [P.eat] at this; exact this)
    (by
      show W.ℓ j * (payAt W lam τ' (kN ((other W r lo hi).full c') plain z (at' 0)) - _) + ain ((other W r lo hi).house c') j (a j) (at' 0) * (retAt W lam τ' (kN ((other W r lo hi).full c') plain z (at' 0)) - _) ≤ _
      rw [hA0, hKz, ← eR]
      exact (Steady.first_date hK0).le)
    (fun t => by
      have g1 := hd t
      have hK := P.cap (t + 1)
      have g2 : ain ((other W r lo hi).house c') j (a j) (at' (t + 1)) = xN ((other W r lo hi).full c') plain z a (at' (t + 1)) j * kN ((other W r lo hi).full c') plain z (at' (t + 1)) :=
        (div_mul_cancel₀ _ hK.ne').symm
      show W.ℓ j * (payAt W lam τ' _ - _) + ain ((other W r lo hi).house c') j (a j) (at' (t + 1)) * (retAt W lam τ' _ - _) ≤ D
      rw [g2, ← eR]
      exact (S.date_le hτ' hK0 hK (div_nonneg (P.nonneg j (t + 1)) hK.le)).trans g1) hD hgD
  obtain ⟨η, u1, u2⟩ := key
  refine ⟨η, u1, u2.mono fun N hN => ?_⟩
  rw [CompleteLoopLongShareWorkers.val_line S'.ok (h.pos j), CompleteLoopLongShareWorkers.val_line S.ok (h0.pos j)]
  refine le_trans (le_of_eq ?_) (hN.trans (le_of_eq ?_))
  · refine congrArg (· + η) (sum_congr rfl fun t _ => ?_)
    exact congrArg (fun x => W.P.β j ^ t * crraUtility (W.σ j) x) (P.eat j t)
  · exact sum_congr rfl fun t _ => by rw [m0]

/-- **Below its part of the work (PROVED).** The economy rests with the levy more on claims than output's own shares would put it. The motion moves it toward work for good. Everybody foresees the true path of capital, wages and returns. A household that holds less than its
part of the work loses over its life, when the levy is small: `K1` is the new rest and `dw` what wages gain there. -/
theorem foresight_below [W.Plain] (S : Steady W lbar k lam Kb e) (hlam : 0 < lam) {G : Finset I} (hC : CoreAboveStays.Classes W.toVData G) {τ τ' K1 dw : ℝ} (hτ' : τ' ∈ Set.Icc W.tlo W.thi)
    (hττ : τ' < τ) (hθ : W.prod.α / (W.prod.α + W.prod.ω) ≤ τ)
    (h0 : W.VoteEq c (still W.P.K0 (capTot W.P) τ) fun j _ => W.x0 j * W.P.K0) (hc : c ≤ capTot W.P) {j : I} (hj : j ∉ G) (hrest : W.P.β j * retAt W lam τ W.P.K0 = 1)
    (hK1 : 0 < K1) (hrest1 : W.P.β j * retAt W lam τ' K1 = 1) (hdw0 : 0 ≤ dw) (hdw : payAt W lam τ' K1 - payAt W lam τ W.P.K0 ≤ dw)
    (hsmall : W.ℓ j * (dw + lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K1 - W.P.K0)) * W.P.β j
      < (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j))
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {r : VotingRulesOnMenu.VotingRule I} {lo hi : ℝ} (S' : Steady (other W r lo hi) lbar k lam Kb e) (h : (other W r lo hi).VoteEq c' z a) (hs : ∀ n, z n 2 = τ') :
    LifeLoss W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) (other W r lo hi) c' z a j := by
  have hβ := S.base.reg.β_pos j
  have hK0 := S.base.reg.K0_pos
  have T := S.tech hτ'
  obtain ⟨hl, -, -, P⟩ := S'.path (fun i => S.σ i j) (fun i => S.β i j) hc' h hs
  have hv := div_pos (S.top_pos hK0) hK0
  have h01 : W.P.K0 ≤ K1 := by
    by_contra hlt
    push Not at hlt
    have g1 := T.falls hK1 hlt
    have g2 : retAt W lam τ W.P.K0 < retAt W lam τ' W.P.K0 := by
      unfold retAt
      have := mul_pos (mul_pos (sub_pos.2 hττ) hlam) hv
      linarith
    have := mul_lt_mul_of_pos_left (g2.trans g1) hβ
    linarith
  have hA := CoreAboveStays.above_stays S'.base S'.ok h hl (G := G) ⟨hC.works, hC.β, hC.σ, hC.inside, hC.apart, hC.some_in, hC.some_out⟩
  have hcf : 0 ≤ lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) := mul_nonneg (mul_nonneg hlam.le (sub_nonneg.2 hθ)) hv.le
  have hs0 := mul_nonneg hcf (sub_nonneg.2 h01)
  refine rest_or_path S hτ' h0 hc hrest hc' S' h hs (D := W.ℓ j * (dw + lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K1 - W.P.K0)))
    (mul_nonneg (S.works j).le (add_nonneg hdw0 hs0)) (fun t => ?_) hsmall
  intro K x
  have hK : 0 < K := P.cap (t + 1)
  have hup : K ≤ K1 := never_above (by linarith [S.base.σ_gt_one j] : 0 < W.σ j) hβ T P hK1 hrest1 h01 (t + 1)
  have hx0 : 0 ≤ x := div_nonneg (P.nonneg j (t + 1)) hK.le
  have hx1 : x < W.ℓ j := (hA (at' (t + 1))).2 j hj
  have g1 := (sub_le_sub_right (T.wage_up hK hup) (payAt W lam τ W.P.K0)).trans hdw
  have g2 := mul_le_mul_of_nonneg_left g1 (sub_pos.2 hx1).le
  have g3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hup W.P.K0) hcf) hx0
  have g4 := mul_le_mul_of_nonneg_right hx1.le hs0
  have g5 := mul_nonneg hx0 hdw0
  linarith

/-- **Above its part of the work (PROVED).** The other way round. The levy is more on work than output's own shares would put it, and the motion moves it toward claims for good. A household that holds more than its part of the work loses over its life, when the levy is
small: `K1` is the new and lower rest, and `dw` what wages lose there. -/
theorem foresight_above [W.Plain] (S : Steady W lbar k lam Kb e) (hlam : 0 < lam) {G : Finset I} (hC : CoreAboveStays.Classes W.toVData G) {τ τ' K1 dw : ℝ} (hτ' : τ' ∈ Set.Icc W.tlo W.thi)
    (hττ : τ < τ') (hθ : τ ≤ W.prod.α / (W.prod.α + W.prod.ω))
    (h0 : W.VoteEq c (still W.P.K0 (capTot W.P) τ) fun j _ => W.x0 j * W.P.K0) (hc : c ≤ capTot W.P) {j : I} (hj : j ∈ G) (hrest : W.P.β j * retAt W lam τ W.P.K0 = 1)
    (hK1 : 0 < K1) (hrest1 : W.P.β j * retAt W lam τ' K1 = 1) (hdw0 : 0 ≤ dw) (hdw : payAt W lam τ W.P.K0 - payAt W lam τ' K1 ≤ dw)
    (hsmall : ((1 - W.ℓ j) * dw + lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K1)) * W.P.β j
      < (τ' - τ) * lam * W.prod.top W.P.K0 * (W.x0 j - W.ℓ j) * (1 - W.P.β j))
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {r : VotingRulesOnMenu.VotingRule I} {lo hi : ℝ} (S' : Steady (other W r lo hi) lbar k lam Kb e) (h : (other W r lo hi).VoteEq c' z a) (hs : ∀ n, z n 2 = τ') :
    LifeLoss W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) (other W r lo hi) c' z a j := by
  have hβ := S.base.reg.β_pos j
  have hK0 := S.base.reg.K0_pos
  have T := S.tech hτ'
  obtain ⟨hl, -, -, P⟩ := S'.path (fun i => S.σ i j) (fun i => S.β i j) hc' h hs
  have hv := div_pos (S.top_pos hK0) hK0
  have h01 : K1 ≤ W.P.K0 := by
    by_contra hlt
    push Not at hlt
    have g1 := T.falls hK0 hlt
    have g2 : retAt W lam τ' W.P.K0 < retAt W lam τ W.P.K0 := by
      unfold retAt
      have := mul_pos (mul_pos (sub_pos.2 hττ) hlam) hv
      linarith
    have := mul_lt_mul_of_pos_left (g1.trans g2) hβ
    linarith
  have hA := CoreAboveStays.above_stays S'.base S'.ok h hl (G := G) ⟨hC.works, hC.β, hC.σ, hC.inside, hC.apart, hC.some_in, hC.some_out⟩
  have hcf : 0 ≤ lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) := mul_nonneg (mul_nonneg hlam.le (sub_nonneg.2 hθ)) hv.le
  have hs0 := mul_nonneg hcf (sub_nonneg.2 h01)
  have hℓ1 : W.ℓ j ≤ 1 := by rw [← S.base.ℓ_sum]; exact single_le_sum (fun i _ => S.base.ℓ_nonneg i) (mem_univ j)
  refine rest_or_path S hτ' h0 hc hrest hc' S' h hs (D := (1 - W.ℓ j) * dw + lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K1))
    (add_nonneg (mul_nonneg (sub_nonneg.2 hℓ1) hdw0) hs0) (fun t => ?_) (hsmall.trans_le (le_of_eq (by ring)))
  intro K x
  have hK : 0 < K := P.cap (t + 1)
  have hlow : K1 ≤ K := never_below (by linarith [S.base.σ_gt_one j] : 0 < W.σ j) hβ T P hK1 hrest1 h01 (t + 1)
  have hx1 : W.ℓ j < x := (hA (at' (t + 1))).1 j hj
  have hx2 : x ≤ 1 := (div_le_one hK).2 ((single_le_sum (fun i _ => P.nonneg i (t + 1)) (mem_univ j)).trans (P.own (t + 1)).le)
  have hx0 : 0 ≤ x := (S.works j).le.trans hx1.le
  have g1 := (sub_le_sub_left (T.wage_up hK1 hlow) (payAt W lam τ W.P.K0)).trans hdw
  have g2 := mul_le_mul_of_nonneg_left g1 (sub_pos.2 hx1).le
  have g3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hlow W.P.K0) hcf) hx0
  have g4 := mul_le_mul_of_nonneg_right hx2 hs0
  have g5 := mul_le_mul_of_nonneg_right (sub_le_sub_right hx2 (W.ℓ j)) hdw0
  linarith

/-- **Above its part of the work, the same motion pays (PROVED).** The motion moves the levy toward work. A household that holds enough more than its part of the work gains over its life: it could keep its claims as they are, and eat at least its old meal at every
date and more at the first. `hw` says that wages end no lower, and `hx` how far above it must be. -/
theorem foresight_gains [W.Plain] (S : Steady W lbar k lam Kb e) (hlam : 0 < lam) {τ τ' K1 : ℝ} (hτ' : τ' ∈ Set.Icc W.tlo W.thi)
    (hττ : τ' < τ) (h0 : W.VoteEq c (still W.P.K0 (capTot W.P) τ) fun j _ => W.x0 j * W.P.K0) (hc : c ≤ capTot W.P) {j : I} (hj : W.ℓ j < W.x0 j)
    (hrest : W.P.β j * retAt W lam τ W.P.K0 = 1) (hK1 : 0 < K1) (h01 : W.P.K0 ≤ K1) (hrest1 : W.P.β j * retAt W lam τ' K1 = 1)
    (hw : payAt W lam τ W.P.K0 ≤ payAt W lam τ' K1)
    (hx : W.ℓ j * (W.prod.ω - (1 - τ') * lam) * W.prod.α ≤ W.x0 j * W.P.K0 * (W.prod.α - τ' * lam) / K1 * W.prod.ω)
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {r : VotingRulesOnMenu.VotingRule I} {lo hi : ℝ} (S' : Steady (other W r lo hi) lbar k lam Kb e) (h : (other W r lo hi).VoteEq c' z a) (hs : ∀ n, z n 2 = τ') :
    LifeGain W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) (other W r lo hi) c' z a j := by
  have hβ := S.base.reg.β_pos j
  have hK0 := S.base.reg.K0_pos
  have hσ := S.base.σ_gt_one j
  have T := S.tech hτ'
  have hα := S.base.mreg.α_pos
  have hω := S.base.mreg.ω_pos
  obtain ⟨c1, c2⟩ := S.covers hτ'
  have eR : retAt W lam τ W.P.K0 = 1 / W.P.β j := by rw [eq_div_iff hβ.ne']; linarith
  have eR1 : retAt W lam τ' K1 = 1 / W.P.β j := by rw [eq_div_iff hβ.ne']; linarith
  obtain ⟨-, r0, y0, -⟩ := S.path (fun i => S.σ i j) (fun i => S.β i j) hc h0 (fun _ => rfl)
  obtain ⟨-, r1, y1, P⟩ := S'.path (fun i => S.σ i j) (fun i => S.β i j) hc' h hs
  have kst : ∀ n, kN (W.full c) plain (still W.P.K0 (capTot W.P) τ) n = W.P.K0 := fun n => by unfold kN; split <;> rfl
  set m := W.ℓ j * payAt W lam τ W.P.K0 + (1 / W.P.β j - 1) * (W.x0 j * W.P.K0) with hm
  have m0 : ∀ n, cN (W.house c) (W.r c (still W.P.K0 (capTot W.P) τ)) (W.y c (still W.P.K0 (capTot W.P) τ)) j (fun _ => W.x0 j * W.P.K0) n = m := fun n => by
    have hA : ain (W.house c) j (fun _ => W.x0 j * W.P.K0) n = W.x0 j * W.P.K0 := by unfold ain; split <;> rfl
    unfold cN
    rw [hA, r0, y0, kst, eR]; ring
  have hm0 : 0 < m := by rw [← m0 (at' 0)]; exact h0.pos j _
  -- the plan that keeps its claims
  set b : IHist Unit → ℝ := fun _ => W.x0 j * W.P.K0 with hb
  set g : ℕ → ℝ := fun t => cN ((other W r lo hi).house c') ((other W r lo hi).r c' z) ((other W r lo hi).y c' z) j b (at' t) with hg
  have eg : ∀ t, g t = m + (W.ℓ j * (payAt W lam τ' (kN ((other W r lo hi).full c') plain z (at' t)) - payAt W lam τ W.P.K0)
      + W.x0 j * W.P.K0 * (retAt W lam τ' (kN ((other W r lo hi).full c') plain z (at' t)) - 1 / W.P.β j)) := fun t => by
    have hA : ain ((other W r lo hi).house c') j b (at' t) = W.x0 j * W.P.K0 := by unfold ain; split <;> rfl
    show (other W r lo hi).r c' z (at' t) * ain ((other W r lo hi).house c') j b (at' t) + (other W r lo hi).y c' z j (at' t) - W.x0 j * W.P.K0 = _
    rw [hA, r1, y1]
    show retAt W lam τ' _ * _ + W.ℓ j * payAt W lam τ' _ - _ = _
    rw [hm]; ring
  have hge : ∀ t, m ≤ g t := fun t => by
    rw [eg]
    set K := kN ((other W r lo hi).full c') plain z (at' t) with hKd
    have hK : 0 < K := P.cap t
    have hup : K ≤ K1 := never_above (by linarith : 0 < W.σ j) hβ T P hK1 hrest1 h01 t
    have g1 := S.tangent (max (W.prod.D K) (W.prod.D K1)) K K1 hK hK1 (le_max_left _ _) (le_max_right _ _)
    rw [S.full hK (le_max_left _ _), S.full hK1 (le_max_right _ _)] at g1
    set u := K1 / K with hu
    have hu1 : 1 ≤ u := (one_le_div hK).2 hup
    have g2 : (W.prod.α + W.prod.ω) * W.prod.top K1 ≤ (W.prod.α * u + W.prod.ω) * W.prod.top K := g1.trans (le_of_eq (by rw [hu]; field_simp))
    have e1 : W.x0 j * W.P.K0 * (retAt W lam τ' K - 1 / W.P.β j) = W.x0 j * W.P.K0 * (W.prod.α - τ' * lam) / K1 * (u * W.prod.top K - W.prod.top K1) := by
      rw [← eR1, hu]; unfold retAt; field_simp; ring
    have e2 : payAt W lam τ' K = payAt W lam τ' K1 - (W.prod.ω - (1 - τ') * lam) * (W.prod.top K1 - W.prod.top K) := by unfold payAt; ring
    set p := W.x0 j * W.P.K0 * (W.prod.α - τ' * lam) / K1 with hp
    set v := W.ℓ j * (W.prod.ω - (1 - τ') * lam) with hv
    have hv0 : 0 < v := mul_pos (S.works j) c2
    have hp0 : 0 < p := by rw [hp]; exact div_pos (mul_pos (mul_pos ((S.works j).trans hj) hK0) c1) hK1
    have hY := S.base.mreg.top_mono hK hup
    have hY0 := S.top_pos hK
    have key : v * (W.prod.top K1 - W.prod.top K) ≤ p * (u * W.prod.top K - W.prod.top K1) := by
      refine le_of_mul_le_mul_left ?_ hα
      have k1 := mul_le_mul_of_nonneg_right hx (sub_nonneg.2 hY)
      have k2 := mul_le_mul_of_nonneg_left g2 hp0.le
      linarith
    have k3 := mul_le_mul_of_nonneg_left hw (S.works j).le
    rw [e1, e2, mul_sub, mul_sub, ← mul_assoc]
    linarith
  have hfirst : m < g 0 := by
    have hKz : kN ((other W r lo hi).full c') plain z (at' 0) = W.P.K0 := rfl
    rw [eg, hKz, ← eR, Steady.first_date hK0]
    have := mul_pos (mul_pos (mul_pos (sub_pos.2 hττ) hlam) (S.top_pos hK0)) (sub_pos.2 hj)
    linarith
  have hpos : ∀ n, 0 < cN ((other W r lo hi).house c') ((other W r lo hi).r c' z) ((other W r lo hi).y c' z) j b n := fun n => by
    rw [at_eq n]; exact hm0.trans_le (hge _)
  have hlim : Limits ((other W r lo hi).house c') j b := fun n =>
    ⟨mul_nonneg ((S.works j).trans hj).le hK0.le, fun hz => absurd ((S.opened n).symm.trans hz) one_ne_zero⟩
  have hu0 : 0 < crraUtility (W.σ j) (g 0) - crraUtility (W.σ j) m := by
    obtain ⟨k1, k2⟩ := crra_supergradient_general (by linarith : 0 < W.σ j) hσ.ne' (hm0.trans hfirst)
    have := k2 m hm0
    have := mul_pos k1 (sub_pos.2 hfirst)
    linarith
  set η := crraUtility (W.σ j) (g 0) - crraUtility (W.σ j) m with hη
  refine ⟨η / 2, by linarith, Eventually.frequently ?_⟩
  filter_upwards [h.best j b hlim hpos (η / 2) (by linarith), eventually_gt_atTop 0] with N hN hN0
  have k1 : valN (W.at c (still W.P.K0 (capTot W.P) τ) (W.y c (still W.P.K0 (capTot W.P) τ))) 0 j (fun _ => W.x0 j * W.P.K0) N + η
      ≤ valN ((other W r lo hi).at c' z ((other W r lo hi).y c' z)) 0 j b N := by
    rw [CompleteLoopLongShareWorkers.val_line S'.ok hpos, CompleteLoopLongShareWorkers.val_line S.ok (h0.pos j), ← le_sub_iff_add_le', ← sum_sub_distrib]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun t _ => ?_) (mem_range.2 hN0))
    · rw [m0, pow_zero, one_mul, pow_zero, one_mul]; rfl
    · rw [m0]
      show 0 ≤ W.P.β j ^ t * crraUtility (W.σ j) (g t) - W.P.β j ^ t * crraUtility (W.σ j) m
      rw [← mul_sub]
      exact mul_nonneg (pow_pos hβ t).le (sub_nonneg.2 (CompleteLoopTreeRange.crra_mono (by linarith) hσ.ne' hm0 (hge t)))
  have k2 : valN ((other W r lo hi).at c' z ((other W r lo hi).y c' z)) 0 j b N ≤ valN ((other W r lo hi).at c' z ((other W r lo hi).y c' z)) 0 j (a j) N + η / 2 := hN
  linarith

/-- **There is an outcome (PROVED)** in the setting, whatever the ballot and the voting rule. -/
theorem path_exists [W.PlainButBallot] (S : Steady W lbar k lam Kb e) : ∃ (c : ℝ) (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ), c ≤ capTot W.P ∧ W.VoteEq c z a := by
  have : Nonempty I := by
    by_contra hn
    have := not_nonempty_iff.1 hn
    have := S.base.ℓ_sum
    simp at this
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, h3, h4, h5, h6, h7⟩ := vote_equilibrium_no_last_date S.base S.ok fun j => Or.inl (S.works j)
  exact ⟨cT, z, a, floor_low S.base S.ok S.start S.high S.room h1 (fun n => (h4 n).1)
    (fun n => (CompleteLoopWitness.links_of_vote S.base S.ok.lam_nonneg S.ok.lam_le h3 h1 h2 h4 (fun n => (h5 n).1) h6 h7 n).1) h6, h3⟩

/-- Every outcome of the setting keeps the accounts. -/
theorem Steady.links [W.PlainButBallot] (S : Steady W lbar k lam Kb e) (hc : c ≤ capTot W.P) (h : W.VoteEq c z a) (n : IHist Unit) : NodeLinks (W.full c) z a n :=
  links_of_good S.base S.ok (good_of_vote S.base S.ok S.rent_only S.lasts S.none S.start S.high S.room hc h) n

/-- **Every equilibrium of the setting, read date by date (PROVED)**, when the split may change with the date: at date `t` the split is `τseq t`. This is `Steady.path` without holding the split at one value. The return and the pay at each date are `retAt` and `payAt` at that date's split and that date's capital, claims are never negative, capital is positive, and what is eaten is the budget at those prices. No claim is made that a given sequence `τseq` occurs. -/
theorem Steady.seq_path [W.PlainButBallot] (S : Steady W lbar k lam Kb e) (hc : c ≤ capTot W.P) (h : W.VoteEq c z a) {τseq : ℕ → ℝ} (hs : ∀ t, z (at' t) 2 = τseq t) :
    (∀ n, NodeLinks (W.full c) z a n) ∧ (∀ t, W.r c z (at' t) = retAt W lam (τseq t) (kN (W.full c) plain z (at' t))) ∧
    (∀ j t, W.y c z j (at' t) = W.ℓ j * payAt W lam (τseq t) (kN (W.full c) plain z (at' t))) ∧
    (∀ t, 0 < kN (W.full c) plain z (at' t)) ∧ (∀ j t, 0 ≤ ain (W.house c) j (a j) (at' t)) ∧
    (∀ j t, eat W c z a j t = retAt W lam (τseq t) (kN (W.full c) plain z (at' t)) * ain (W.house c) j (a j) (at' t)
      + W.ℓ j * payAt W lam (τseq t) (kN (W.full c) plain z (at' t)) - ain (W.house c) j (a j) (at' (t + 1))) ∧
    (∀ j t, 0 < eat W c z a j t) := by
  have b := S.base
  have hg := good_of_vote b S.ok S.rent_only S.lasts S.none S.start S.high S.room hc h
  have hl := links_of_good b S.ok hg
  have flat := plenty_flat b hg.plenty hg.K_pos hg.C_pos hg.floor hg.rent_only
  have hK := hg.K_pos
  have hY : ∀ n, yN (W.full c) plain z n = W.prod.top (kN (W.full c) plain z n) := fun n => S.full (hK n) (hg.plenty n)
  have hr : ∀ t, W.r c z (at' t) = retAt W lam (τseq t) (kN (W.full c) plain z (at' t)) := fun t => by
    have h1 := CoreOneWhenUnlike.all_ret (hl (at' t))
    rw [(flat (at' t)).1, (flat (at' t)).2, hY, hs t, S.levy] at h1
    refine mul_right_cancel₀ (hK _).ne' (h1.trans ?_)
    have := (hK (at' t)).ne'
    unfold retAt; field_simp; ring
  have hy : ∀ j t, W.y c z j (at' t) = W.ℓ j * payAt W lam (τseq t) (kN (W.full c) plain z (at' t)) := fun j t => by
    rw [VInf.PlainButBallot.y]
    show W.ℓ j * ((W.prod.ω - (1 - z (at' t) 2) * W.lam (at' t)) * yN (W.full c) plain z (at' t)) = _
    rw [hY, hs t, S.levy]; rfl
  have hx : ∀ j t, ain (W.house c) j (a j) (at' (t + 1)) = a j (at' t) := fun j t => ain_succ j (a j) t
  refine ⟨hl, hr, hy, fun t => hK _, fun j t => ?_, fun j t => ?_, fun j t => h.pos j _⟩
  · rcases t with _ | t
    · show 0 ≤ ain (W.house c) j (a j) (at' 0)
      rw [ain_zero]; exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
    · show 0 ≤ ain (W.house c) j (a j) (at' (t + 1))
      rw [hx]; exact (h.limits j _).1
  · show W.r c z (at' t) * ain (W.house c) j (a j) (at' t) + W.y c z j (at' t) - a j (at' t) = _
    rw [hr, hy, hx]

/-- What all together have at capital `K`, whichever way the levy is split: the return on all capital and the pay for all the work together do not depend on the split. The levy taken has no named receiver in this account; it is simply not in either part. -/
noncomputable def resAt (W : VInf Unit I κ J) (lam K : ℝ) : ℝ := (W.prod.α + W.prod.ω - lam) * W.prod.top K + (1 - W.P.δ) * K

theorem resAt_same {W' : VInf Unit I κ J} (hsame : SameEconomy W W') {K : ℝ} :
    resAt W' lam K = resAt W lam K := by
  unfold resAt; rw [hsame.1, hsame.2.1]

namespace Steady

variable (S : Steady W lbar k lam Kb e)
include S

/-- The return on all capital and the pay for all the work add to `resAt`, at any split (PROVED). -/
theorem resAt_eq {τ K : ℝ} (hK : 0 < K) : retAt W lam τ K * K + payAt W lam τ K = resAt W lam K := by
  have _hS := S.base
  unfold retAt payAt resAt; field_simp; ring

/-- The return on all capital, written out (PROVED). -/
theorem retAt_mul {τ K : ℝ} (hK : 0 < K) : retAt W lam τ K * K = (W.prod.α - τ * lam) * W.prod.top K + (1 - W.P.δ) * K := by
  have _hS := S.base
  unfold retAt; field_simp

/-- More capital, more in all (PROVED). -/
theorem resAt_mono {τ K K' : ℝ} (hτ : τ ∈ Set.Icc W.tlo W.thi) (hK : 0 < K) (h : K ≤ K') : resAt W lam K ≤ resAt W lam K' := by
  obtain ⟨c1, c2⟩ := S.covers hτ
  unfold resAt
  have h1 := mul_le_mul_of_nonneg_left (S.base.mreg.top_mono hK h) (by linarith : 0 ≤ W.prod.α + W.prod.ω - lam)
  have h2 := mul_le_mul_of_nonneg_left h (by linarith [S.base.δ_lt_one] : 0 ≤ 1 - W.P.δ)
  linarith

/-- The return does not rise with capital, at a fixed split (PROVED). -/
theorem retAt_le_of_le {τ K K' : ℝ} (hτ : τ ∈ Set.Icc W.tlo W.thi) (hK : 0 < K) (h : K ≤ K') : retAt W lam τ K' ≤ retAt W lam τ K := by
  rcases h.eq_or_lt with h1 | h1
  · rw [← h1]
  · exact ((S.tech hτ).falls hK h1).le

/-- The pay for all the work does not fall with capital, at a fixed split (PROVED). -/
theorem payAt_mono {τ K K' : ℝ} (hτ : τ ∈ Set.Icc W.tlo W.thi) (hK : 0 < K) (h : K ≤ K') : payAt W lam τ K ≤ payAt W lam τ K' :=
  (S.tech hτ).wage_up hK h

/-- The return does not rise when the split rises, at fixed capital (PROVED):
more of the levy on claims leaves less return on all capital, the wage jump of
`payAt_jump` paid by capital income. -/
theorem retAt_le_of_τ_le {τ0 τ1 K : ℝ} (hτ : τ0 ≤ τ1) (hK : 0 < K) :
    retAt W lam τ1 K ≤ retAt W lam τ0 K := by
  have h1 := mul_le_mul_of_nonneg_right hτ S.levy_in.1
  have h2 := mul_le_mul_of_nonneg_right (show W.prod.α - τ1 * lam ≤ W.prod.α - τ0 * lam by linarith)
    (div_pos (S.top_pos hK) hK).le
  unfold retAt; linarith

/-- The pay for all the work does not fall when the split rises, at fixed
capital (PROVED). -/
theorem payAt_le_of_τ_le {τ0 τ1 K : ℝ} (hτ : τ0 ≤ τ1) (hK : 0 < K) :
    payAt W lam τ0 K ≤ payAt W lam τ1 K := by
  have h1 := mul_le_mul_of_nonneg_right hτ S.levy_in.1
  have h2 := mul_le_mul_of_nonneg_right
    (show W.prod.ω - (1 - τ0) * lam ≤ W.prod.ω - (1 - τ1) * lam by linarith) (S.top_pos hK).le
  unfold payAt; linarith

/-- **Every equilibrium of the setting, read date by date in full (PROVED)**, when the split may change with the date: it is a `SeqPath`, with the Euler conditions, who owns the capital, and the consumption floor, and compute is never short. This extends `Steady.seq_path`, which had the prices and the budgets but not the Euler conditions, ownership or the floor. No claim is made that a given sequence `τseq` occurs in this setting; the sunset sequence occurs in the charter sunset setting by `sunsetOutcome_exists`. The bound `K t ≤ Kb` along a changing split is exported from `good_of_vote` as `kN_le_of_vote`. -/
theorem seq_path_full [W.PlainButBallot] {σ β : ℝ} (hσ : ∀ j, W.σ j = σ) (hβ : ∀ j, W.P.β j = β) (hc : c ≤ capTot W.P) (h : W.VoteEq c z a) {τseq : ℕ → ℝ} (hs : ∀ t, z (at' t) 2 = τseq t) :
    (∀ n, NodeLinks (W.full c) z a n) ∧ (∀ t, W.r c z (at' t) = retAt W lam (τseq t) (kN (W.full c) plain z (at' t))) ∧
    (∀ j t, W.y c z j (at' t) = W.ℓ j * payAt W lam (τseq t) (kN (W.full c) plain z (at' t))) ∧
    SeqPath σ β W.ℓ (fun t => retAt W lam (τseq t) (kN (W.full c) plain z (at' t))) (fun t => payAt W lam (τseq t) (kN (W.full c) plain z (at' t)))
      (fun t => kN (W.full c) plain z (at' t)) (fun j t => ain (W.house c) j (a j) (at' t)) (fun j t => eat W c z a j t) ∧
    (∀ t, W.prod.D (kN (W.full c) plain z (at' t)) ≤ cap (W.full c) z (at' t)) := by
  have b := S.base
  have hg := good_of_vote b S.ok S.rent_only S.lasts S.none S.start S.high S.room hc h
  have hl := links_of_good b S.ok hg
  have flat := plenty_flat b hg.plenty hg.K_pos hg.C_pos hg.floor hg.rent_only
  have hK := hg.K_pos
  have hY : ∀ n, yN (W.full c) plain z n = W.prod.top (kN (W.full c) plain z n) := fun n => S.full (hK n) (hg.plenty n)
  have hr : ∀ t, W.r c z (at' t) = retAt W lam (τseq t) (kN (W.full c) plain z (at' t)) := fun t => by
    have h1 := CoreOneWhenUnlike.all_ret (hl (at' t))
    rw [(flat (at' t)).1, (flat (at' t)).2, hY, hs t, S.levy] at h1
    refine mul_right_cancel₀ (hK _).ne' (h1.trans ?_)
    have := (hK (at' t)).ne'
    unfold retAt; field_simp; ring
  have hy : ∀ j t, W.y c z j (at' t) = W.ℓ j * payAt W lam (τseq t) (kN (W.full c) plain z (at' t)) := fun j t => by
    rw [VInf.PlainButBallot.y]
    show W.ℓ j * ((W.prod.ω - (1 - z (at' t) 2) * W.lam (at' t)) * yN (W.full c) plain z (at' t)) = _
    rw [hY, hs t, S.levy]; rfl
  have hτseq : ∀ t, τseq t ∈ Set.Icc W.tlo W.thi := fun t => hs t ▸ (W.full c).wide (h.split_mem (at' t))
  have hx : ∀ j t, ain (W.house c) j (a j) (at' (t + 1)) = a j (at' t) := fun j t => ain_succ j (a j) t
  refine ⟨hl, hr, hy, ⟨fun t => CoreReads.ain_sum b h.clear _, fun t => hK _, fun j t => ?_, fun j t => ?_, fun j t => h.pos j _, fun j t => ?_, fun j t g => ?_, S.works, b.ℓ_sum,
    fun j t0 g hg0 hw => ?_⟩, fun t => hg.plenty _⟩
  · rcases t with _ | t
    · show 0 ≤ ain (W.house c) j (a j) (at' 0)
      rw [ain_zero]; exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
    · show 0 ≤ ain (W.house c) j (a j) (at' (t + 1))
      rw [hx]; exact (h.limits j _).1
  · show eat W c z a j t = retAt W lam (τseq t) (kN (W.full c) plain z (at' t)) * ain (W.house c) j (a j) (at' t)
      + W.ℓ j * payAt W lam (τseq t) (kN (W.full c) plain z (at' t)) - ain (W.house c) j (a j) (at' (t + 1))
    show W.r c z (at' t) * ain (W.house c) j (a j) (at' t) + W.y c z j (at' t) - a j (at' t) = _
    rw [hr, hy, hx]
  · have := euler_ge b S.ok S.opened h j t
    rwa [hr, hσ, hβ] at this
  · have := euler_line b S.ok S.opened h (j := j) (t := t) (by rw [← hx]; exact g)
    rwa [hr, hσ, hβ] at this
  · have hp : ∀ t, 0 < W.ℓ j * payAt W lam (τseq t) (kN (W.full c) plain z (at' t)) :=
      fun t => mul_pos (S.works j) ((S.tech (hτseq t)).wage_pos (hK _))
    have h1 : ∀ N, ∃ g' > 0, ∀ t < N, g' ≤ W.ℓ j * payAt W lam (τseq t) (kN (W.full c) plain z (at' t)) := fun N => by
      induction N with
      | zero => exact ⟨1, one_pos, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
      | succ N ih =>
        obtain ⟨g', h2, h3⟩ := ih
        refine ⟨min g' (W.ℓ j * payAt W lam (τseq N) (kN (W.full c) plain z (at' N))), lt_min h2 (hp N), fun t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h4 | h4
        · exact (min_le_left _ _).trans (h3 t h4)
        · rw [h4]; exact min_le_right _ _
    obtain ⟨g', h2, h3⟩ := h1 t0
    have h5 : ∀ n, min g g' ≤ W.y c z j n := fun n => by
      rw [at_eq n, hy]
      rcases lt_or_ge n.1 t0 with h6 | h6
      · exact (min_le_right _ _).trans (h3 _ h6)
      · exact (min_le_left _ _).trans (hw _ h6)
    exact ⟨_, mul_pos (lt_min hg0 h2) (Real.rpow_pos_of_pos (by linarith [b.β_lt_one j] : 0 < 1 - W.P.β j) (1 / (W.σ j - 1))),
      fun t => even_floor b S.ok h (fun n => by
        rw [at_eq n, hr]
        exact ((S.tech (hτseq n.1)).ret_pos (hK _)).le) (lt_min hg0 h2) h5 (at' t)⟩

end Steady

/-- **There is an outcome, read date by date (PROVED, witness).** Some outcome exists, and at the split sequence it itself chooses it is a `SeqPath`. This is the non-vacuity witness for `SeqPath`. It does not say that a named sequence occurs in this setting; a sunset sequence occurs in the charter sunset setting by `sunsetOutcome_exists`, and a second vote forcing it remains **OPEN**. -/
theorem seq_path_exists [W.PlainButBallot] (S : Steady W lbar k lam Kb e) :
    ∃ (c : ℝ) (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ) (τseq : ℕ → ℝ) (σ β : ℝ), c ≤ capTot W.P ∧ W.VoteEq c z a ∧ (∀ t, z (at' t) 2 = τseq t) ∧
      SeqPath σ β W.ℓ
        (fun t => retAt W lam (τseq t) (kN (W.full c) plain z (at' t))) (fun t => payAt W lam (τseq t) (kN (W.full c) plain z (at' t)))
        (fun t => kN (W.full c) plain z (at' t)) (fun j t => ain (W.house c) j (a j) (at' t)) (fun j t => eat W c z a j t) := by
  obtain ⟨c, z, a, hc, h⟩ := path_exists S
  have hne : Nonempty I := by
    by_contra hn
    have := not_nonempty_iff.1 hn
    have := S.base.ℓ_sum
    simp at this
  obtain ⟨j0⟩ := hne
  exact ⟨c, z, a, fun t => z (at' t) 2, W.σ j0, W.P.β j0, hc, h, fun t => rfl,
    (S.seq_path_full (fun j => S.σ j j0) (fun j => S.β j j0) hc h (fun t => rfl)).2.2.2.1⟩

/-- **Capital never falls below the lower of the two rests (PROVED)**, in every outcome whose split at each date is one of the two splits `τ` and `τ'`, whoever owns what. The resources `resAt` do not depend on the split, and below either rest saving pays more than patience at either split. Reuses `seq_never_below` and `Steady.seq_path_full`. -/
theorem seq_barrier_below [W.PlainButBallot] (S : Steady W lbar k lam Kb e) {σ β τ τ' K0 K1 : ℝ} {τseq : ℕ → ℝ}
    (hσ : ∀ j, W.σ j = σ) (hβ : ∀ j, W.P.β j = β) (hβpos : 0 < β)
    (hτ : τ ∈ Set.Icc W.tlo W.thi) (hτ' : τ' ∈ Set.Icc W.tlo W.thi) (hK0 : 0 < K0) (hK1 : 0 < K1)
    (hrest0 : β * retAt W lam τ K0 = 1) (hrest1 : β * retAt W lam τ' K1 = 1)
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {W' : VInf Unit I κ J} [W'.PlainButBallot] (hsame : SameEconomy W W') (S' : Steady W' lbar k lam Kb e)
    (h : W'.VoteEq c' z a) (hs : ∀ t, z (at' t) 2 = τseq t) (hseq : ∀ t, τseq t = τ ∨ τseq t = τ')
    (hstart : min K0 K1 ≤ W.P.K0) (t : ℕ) :
    min K0 K1 ≤ kN (W'.full c') plain z (at' t) := by
  obtain ⟨-, -, -, P, -⟩ := S'.seq_path_full (fun j => by rw [hsame.2.2.2.2]; exact hσ j)
    (fun j => by rw [hsame.2.1]; exact hβ j) hc' h hs
  have hret : ∀ τ K, retAt W' lam τ K = retAt W lam τ K := fun τ K => retAt_same hsame
  have hpay : ∀ τ K, payAt W' lam τ K = payAt W lam τ K := fun τ K => payAt_same hsame
  simp only [hret, hpay, hsame.2.2.1] at P
  obtain ⟨j0⟩ := P.one
  have hσpos : 0 < σ := by rw [← hσ j0]; linarith [S.base.σ_gt_one j0]
  set K : ℕ → ℝ := fun t => kN (W'.full c') plain z (at' t) with hKd
  have hRes : ∀ t, retAt W lam (τseq t) (K t) * K t + payAt W lam (τseq t) (K t) = resAt W lam (K t) :=
    fun t => S.resAt_eq (P.cap t)
  refine seq_never_below hσpos hβpos P (lt_min hK0 hK1) hstart (G := resAt W lam (min K0 K1)) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun ε hε hεK => ?_) t
  · show retAt W lam (τseq t) (K t) * K t + payAt W lam (τseq t) (K t) ≤ resAt W lam (min K0 K1)
    rw [hRes]; exact S.resAt_mono hτ (P.cap t) ht
  · show resAt W lam (min K0 K1) ≤ retAt W lam (τseq t) (K t) * K t + payAt W lam (τseq t) (K t)
    rw [hRes]; exact S.resAt_mono hτ (lt_min hK0 hK1) ht
  · show 1 ≤ β * retAt W lam (τseq t) (K t)
    rcases hseq t with rfl | rfl
    · have := mul_le_mul_of_nonneg_left (S.retAt_le_of_le hτ (P.cap t) (ht.trans (min_le_left _ _))) hβpos.le
      linarith
    · have := mul_le_mul_of_nonneg_left (S.retAt_le_of_le hτ' (P.cap t) (ht.trans (min_le_right _ _))) hβpos.le
      linarith
  · refine ⟨min (β * retAt W lam τ (min K0 K1 - ε)) (β * retAt W lam τ' (min K0 K1 - ε)), ?_, fun t ht => ?_⟩
    · have g1 : 1 < β * retAt W lam τ (min K0 K1 - ε) := by
        have := mul_lt_mul_of_pos_left ((S.tech hτ).falls (K := min K0 K1 - ε) (K' := K0) (by linarith) (by have := min_le_left K0 K1; linarith)) hβpos
        linarith
      have g2 : 1 < β * retAt W lam τ' (min K0 K1 - ε) := by
        have := mul_lt_mul_of_pos_left ((S.tech hτ').falls (K := min K0 K1 - ε) (K' := K1) (by linarith) (by have := min_le_right K0 K1; linarith)) hβpos
        linarith
      exact lt_min g1 g2
    · show min (β * retAt W lam τ (min K0 K1 - ε)) (β * retAt W lam τ' (min K0 K1 - ε)) ≤ β * retAt W lam (τseq t) (K t)
      rcases hseq t with rfl | rfl
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (S.retAt_le_of_le hτ (P.cap t) ht) hβpos.le)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (S.retAt_le_of_le hτ' (P.cap t) ht) hβpos.le)

/-- **Capital never passes the higher of the two rests, given the step bound (PROVED conditional; PARTIAL without it)**, in every outcome whose split at each date is one of `τ` and `τ'`. The named hypothesis `hstep` is the one step a rising split can break: when capital rises above the higher rest, the rise in the pay for all the work is at most the rise in all resources. `hwage` says the pay for all the work eventually does not fall when capital rises above the barrier. Reuses `seq_never_above` and `Steady.seq_path_full`. -/
theorem seq_barrier_above_of_step [W.PlainButBallot] (S : Steady W lbar k lam Kb e) {σ β τ τ' K0 K1 : ℝ} {τseq : ℕ → ℝ}
    (hσ : ∀ j, W.σ j = σ) (hβ : ∀ j, W.P.β j = β) (hβpos : 0 < β)
    (hτ : τ ∈ Set.Icc W.tlo W.thi) (hτ' : τ' ∈ Set.Icc W.tlo W.thi) (hK0 : 0 < K0) (hK1 : 0 < K1)
    (hrest0 : β * retAt W lam τ K0 = 1) (hrest1 : β * retAt W lam τ' K1 = 1)
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {W' : VInf Unit I κ J} [W'.PlainButBallot] (hsame : SameEconomy W W') (S' : Steady W' lbar k lam Kb e)
    (h : W'.VoteEq c' z a) (hs : ∀ t, z (at' t) 2 = τseq t) (hseq : ∀ t, τseq t = τ ∨ τseq t = τ')
    (hstart : W.P.K0 ≤ max K0 K1)
    (hstep : ∀ t, kN (W'.full c') plain z (at' t) ≤ kN (W'.full c') plain z (at' (t + 1)) →
      max K0 K1 < kN (W'.full c') plain z (at' (t + 1)) →
      max (payAt W lam (τseq (t + 1)) (kN (W'.full c') plain z (at' (t + 1))) - payAt W lam (τseq t) (kN (W'.full c') plain z (at' t))) 0
        ≤ resAt W lam (kN (W'.full c') plain z (at' (t + 1))) - resAt W lam (kN (W'.full c') plain z (at' t)))
    (hwage : ∃ T0 : ℕ, ∀ t, T0 ≤ t → kN (W'.full c') plain z (at' t) ≤ kN (W'.full c') plain z (at' (t + 1)) →
      max K0 K1 < kN (W'.full c') plain z (at' (t + 1)) →
      payAt W lam (τseq t) (kN (W'.full c') plain z (at' t)) ≤ payAt W lam (τseq (t + 1)) (kN (W'.full c') plain z (at' (t + 1)))) (t : ℕ) :
    kN (W'.full c') plain z (at' t) ≤ max K0 K1 := by
  obtain ⟨-, -, -, P, -⟩ := S'.seq_path_full (fun j => by rw [hsame.2.2.2.2]; exact hσ j)
    (fun j => by rw [hsame.2.1]; exact hβ j) hc' h hs
  have hret : ∀ τ K, retAt W' lam τ K = retAt W lam τ K := fun τ K => retAt_same hsame
  have hpay : ∀ τ K, payAt W' lam τ K = payAt W lam τ K := fun τ K => payAt_same hsame
  simp only [hret, hpay, hsame.2.2.1] at P
  obtain ⟨j0⟩ := P.one
  have hσpos : 0 < σ := by rw [← hσ j0]; linarith [S.base.σ_gt_one j0]
  set K : ℕ → ℝ := fun t => kN (W'.full c') plain z (at' t) with hKd
  have hRes : ∀ t, retAt W lam (τseq t) (K t) * K t + payAt W lam (τseq t) (K t) = resAt W lam (K t) :=
    fun t => S.resAt_eq (P.cap t)
  obtain ⟨T0, hwage⟩ := hwage
  refine seq_never_above hσpos hβpos P (hK0.trans_le (le_max_left _ _)) hstart (fun t => ?_) (fun K2 hK2 => ?_) ⟨min (payAt W lam τ (max K0 K1)) (payAt W lam τ' (max K0 K1)), ?_, fun t ht => ?_⟩
    (fun t h1 h2 => ?_) ⟨T0, fun t ht h1 h2 => ?_⟩ t
  · show 0 < retAt W lam (τseq t) (K t)
    rcases hseq t with rfl | rfl
    · exact (S.tech hτ).ret_pos (P.cap t)
    · exact (S.tech hτ').ret_pos (P.cap t)
  · refine ⟨max (β * retAt W lam τ K2) (β * retAt W lam τ' K2), ?_, ?_, fun t ht => ?_⟩
    · have := mul_pos hβpos ((S.tech hτ).ret_pos (hK0.trans_le ((le_max_left K0 K1).trans hK2.le)))
      exact this.trans_le (le_max_left _ _)
    · have g1 : β * retAt W lam τ K2 < 1 := by
        have := mul_lt_mul_of_pos_left ((S.tech hτ).falls hK0 ((le_max_left K0 K1).trans_lt hK2)) hβpos
        linarith
      have g2 : β * retAt W lam τ' K2 < 1 := by
        have := mul_lt_mul_of_pos_left ((S.tech hτ').falls hK1 ((le_max_right K0 K1).trans_lt hK2)) hβpos
        linarith
      exact max_lt g1 g2
    · show β * retAt W lam (τseq t) (K t) ≤ max (β * retAt W lam τ K2) (β * retAt W lam τ' K2)
      rcases hseq t with rfl | rfl
      · exact (mul_le_mul_of_nonneg_left (S.retAt_le_of_le hτ (hK0.trans_le ((le_max_left K0 K1).trans hK2.le)) ht) hβpos.le).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonneg_left (S.retAt_le_of_le hτ' (hK0.trans_le ((le_max_left K0 K1).trans hK2.le)) ht) hβpos.le).trans (le_max_right _ _)
  · exact lt_min ((S.tech hτ).wage_pos (hK0.trans_le (le_max_left _ _))) ((S.tech hτ').wage_pos (hK0.trans_le (le_max_left _ _)))
  · show min (payAt W lam τ (max K0 K1)) (payAt W lam τ' (max K0 K1)) ≤ payAt W lam (τseq t) (K t)
    rcases hseq t with rfl | rfl
    · exact (min_le_left _ _).trans (S.payAt_mono hτ (hK0.trans_le (le_max_left _ _)) ht.le)
    · exact (min_le_right _ _).trans (S.payAt_mono hτ' (hK0.trans_le (le_max_left _ _)) ht.le)
  · show max (payAt W lam (τseq (t + 1)) (K (t + 1)) - payAt W lam (τseq t) (K t)) 0
      ≤ (retAt W lam (τseq (t + 1)) (K (t + 1)) * K (t + 1) + payAt W lam (τseq (t + 1)) (K (t + 1)))
        - (retAt W lam (τseq t) (K t) * K t + payAt W lam (τseq t) (K t))
    rw [hRes, hRes]
    exact hstep t h1 h2
  · show payAt W lam (τseq t) (K t) ≤ payAt W lam (τseq (t + 1)) (K (t + 1))
    exact hwage t ht h1 h2

/-- **Capital never passes the higher of the two rests when the split never rises (PROVED)**, in every outcome whose split at each date is one of `τ` and `τ'` and never rises, given only the eventual wage step `hwage`. The step bound of `seq_barrier_above_of_step` is proved here: if the pay for all the work falls there is nothing to show, and if it rises the return on all capital has risen too, because a split that does not rise does not cut capital's part. This is the claims direction. -/
theorem seq_barrier_above [W.PlainButBallot] (S : Steady W lbar k lam Kb e) {σ β τ τ' K0 K1 : ℝ} {τseq : ℕ → ℝ}
    (hσ : ∀ j, W.σ j = σ) (hβ : ∀ j, W.P.β j = β) (hβpos : 0 < β)
    (hτ : τ ∈ Set.Icc W.tlo W.thi) (hτ' : τ' ∈ Set.Icc W.tlo W.thi) (hK0 : 0 < K0) (hK1 : 0 < K1)
    (hrest0 : β * retAt W lam τ K0 = 1) (hrest1 : β * retAt W lam τ' K1 = 1)
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {W' : VInf Unit I κ J} [W'.PlainButBallot] (hsame : SameEconomy W W') (S' : Steady W' lbar k lam Kb e)
    (h : W'.VoteEq c' z a) (hs : ∀ t, z (at' t) 2 = τseq t) (hseq : ∀ t, τseq t = τ ∨ τseq t = τ')
    (hτseq : ∀ t, τseq t ∈ Set.Icc W.tlo W.thi) (hanti : ∀ t, τseq (t + 1) ≤ τseq t)
    (hstart : W.P.K0 ≤ max K0 K1)
    (hwage : ∃ T0 : ℕ, ∀ t, T0 ≤ t → kN (W'.full c') plain z (at' t) ≤ kN (W'.full c') plain z (at' (t + 1)) →
      max K0 K1 < kN (W'.full c') plain z (at' (t + 1)) →
      payAt W lam (τseq t) (kN (W'.full c') plain z (at' t)) ≤ payAt W lam (τseq (t + 1)) (kN (W'.full c') plain z (at' (t + 1)))) (t : ℕ) :
    kN (W'.full c') plain z (at' t) ≤ max K0 K1 := by
  obtain ⟨-, -, -, P, -⟩ := S'.seq_path_full (fun j => by rw [hsame.2.2.2.2]; exact hσ j)
    (fun j => by rw [hsame.2.1]; exact hβ j) hc' h hs
  have hret : ∀ τ K, retAt W' lam τ K = retAt W lam τ K := fun τ K => retAt_same hsame
  have hpay : ∀ τ K, payAt W' lam τ K = payAt W lam τ K := fun τ K => payAt_same hsame
  simp only [hret, hpay, hsame.2.2.1] at P
  refine seq_barrier_above_of_step S hσ hβ hβpos hτ hτ' hK0 hK1 hrest0 hrest1 hc' hsame S' h hs hseq hstart (fun t h1 h2 => ?_) hwage t
  set K : ℕ → ℝ := fun t => kN (W'.full c') plain z (at' t) with hKd
  have hRes : ∀ t, retAt W lam (τseq t) (K t) * K t + payAt W lam (τseq t) (K t) = resAt W lam (K t) :=
    fun t => S.resAt_eq (P.cap t)
  by_cases hΔ : 0 ≤ payAt W lam (τseq (t + 1)) (K (t + 1)) - payAt W lam (τseq t) (K t)
  · rw [max_eq_left hΔ]
    have hRK : retAt W lam (τseq t) (K t) * K t ≤ retAt W lam (τseq (t + 1)) (K (t + 1)) * K (t + 1) := by
      rw [S.retAt_mul (P.cap t), S.retAt_mul (P.cap (t + 1))]
      obtain ⟨c1, -⟩ := S.covers (hτseq t)
      have hlam := S.levy_in.1
      have htop := S.base.mreg.top_mono (P.cap t) h1
      have g1 := mul_le_mul_of_nonneg_left htop c1.le
      have g2 : (W.prod.α - τseq t * lam) * W.prod.top (K (t + 1)) ≤ (W.prod.α - τseq (t + 1) * lam) * W.prod.top (K (t + 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (S.top_pos (P.cap (t + 1))).le
        have := mul_le_mul_of_nonneg_right (hanti t) hlam
        linarith
      have g3 := mul_le_mul_of_nonneg_left h1 (by linarith [S.base.δ_lt_one] : 0 ≤ 1 - W.P.δ)
      linarith
    have e1 := hRes t
    have e2 := hRes (t + 1)
    linarith
  · rw [max_eq_right (le_of_not_ge hΔ)]
    have := S.resAt_mono hτ (P.cap t) h1
    linarith

/-- **A split sequence against the rest it leaves (PROVED, conditional; PARTIAL as a game).** The economy rests at the split `τ`. From the first date on the split is `τseq t` at date `t`, and everybody foresees the whole path. This is `rest_or_path` with the split allowed to change with the date. The later-date bound `hd` and the smallness `hgD` are hypotheses: no bound for a changing split is proved here, and no outcome with a given sequence is shown to exist in this setting (the charter sunset sequence exists in its own setting by `sunsetOutcome_exists`). This is the one-bound form and is not used by the two-date results, where the bound changes at `T` and `loses_two_date` is used directly; the proved bounds for a sunset sequence are in `foresight_below_two_date` and `foresight_above_two_date`. Reuses `loses`, `Steady.first_date`, `Steady.date_le`, `Steady.path` for the rest and `Steady.seq_path` for the sequence. -/
theorem rest_or_seq [W.Plain] (S : Steady W lbar k lam Kb e) {τ D : ℝ} {τseq : ℕ → ℝ} (hτseq : ∀ t, τseq t ∈ Set.Icc W.tlo W.thi)
    (h0 : W.VoteEq c (still W.P.K0 (capTot W.P) τ) fun j _ => W.x0 j * W.P.K0) (hc : c ≤ capTot W.P) {j : I} (hrest : W.P.β j * retAt W lam τ W.P.K0 = 1)
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {r : VotingRulesOnMenu.VotingRule I} {lo hi : ℝ} (S' : Steady (other W r lo hi) lbar k lam Kb e) (h : (other W r lo hi).VoteEq c' z a)
    (hs : ∀ t, z (at' t) 2 = τseq t) (hD : 0 ≤ D)
    (hd : ∀ t, let K := kN ((other W r lo hi).full c') plain z (at' (t + 1)); let x := xN ((other W r lo hi).full c') plain z a (at' (t + 1)) j
      (W.ℓ j - x) * (payAt W lam (τseq (t + 1)) K - payAt W lam τ W.P.K0) + x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K - W.P.K0)) ≤ D)
    (hgD : D * W.P.β j < (τ - τseq 0) * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j)) :
    LifeLoss W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) (other W r lo hi) c' z a j := by
  have hβ := S.base.reg.β_pos j
  have hK0 := S.base.reg.K0_pos
  have eR : retAt W lam τ W.P.K0 = 1 / W.P.β j := by rw [eq_div_iff hβ.ne']; linarith
  obtain ⟨-, r0, y0, -⟩ := S.path (fun i => S.σ i j) (fun i => S.β i j) hc h0 (fun _ => rfl)
  obtain ⟨-, -, -, hcap, hnonneg, heat, hpos⟩ := S'.seq_path hc' h hs
  have kst : ∀ n, kN (W.full c) plain (still W.P.K0 (capTot W.P) τ) n = W.P.K0 := fun n => by unfold kN; split <;> rfl
  have m0 : ∀ n, cN (W.house c) (W.r c (still W.P.K0 (capTot W.P) τ)) (W.y c (still W.P.K0 (capTot W.P) τ)) j (fun _ => W.x0 j * W.P.K0) n
      = W.ℓ j * payAt W lam τ W.P.K0 + (1 / W.P.β j - 1) * (W.x0 j * W.P.K0) := fun n => by
    have hA : ain (W.house c) j (fun _ => W.x0 j * W.P.K0) n = W.x0 j * W.P.K0 := by unfold ain; split <;> rfl
    unfold cN
    rw [hA, r0, y0, kst, eR]; ring
  have hA0 : ain ((other W r lo hi).house c') j (a j) (at' 0) = W.x0 j * W.P.K0 := ain_zero j (a j)
  have hKz : kN ((other W r lo hi).full c') plain z (at' 0) = W.P.K0 := rfl
  have key := loses (σ := W.σ j) (g := (τ - τseq 0) * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j)) (D := D) (by linarith [S.base.σ_gt_one j]) (S.base.σ_gt_one j).ne'
    hβ (S.base.β_lt_one j) (l := W.ℓ j) (w0 := payAt W lam τ W.P.K0)
    (R := fun t => retAt W lam (τseq t) (kN ((other W r lo hi).full c') plain z (at' t))) (w := fun t => payAt W lam (τseq t) (kN ((other W r lo hi).full c') plain z (at' t)))
    (A := fun t => ain ((other W r lo hi).house c') j (a j) (at' t)) (fun t => hnonneg j t)
    (c := W.ℓ j * payAt W lam τ W.P.K0 + (1 / W.P.β j - 1) * (W.x0 j * W.P.K0)) (by rw [← m0 (at' 0)]; exact h0.pos j _) (by rw [hA0])
    (fun t => by have := hpos j t; rw [heat] at this; exact this)
    (by
      show W.ℓ j * (payAt W lam (τseq 0) (kN ((other W r lo hi).full c') plain z (at' 0)) - _) + ain ((other W r lo hi).house c') j (a j) (at' 0) * (retAt W lam (τseq 0) (kN ((other W r lo hi).full c') plain z (at' 0)) - _) ≤ _
      rw [hA0, hKz, ← eR]
      exact (Steady.first_date hK0).le)
    (fun t => by
      have g1 := hd t
      have hK := hcap (t + 1)
      have g2 : ain ((other W r lo hi).house c') j (a j) (at' (t + 1)) = xN ((other W r lo hi).full c') plain z a (at' (t + 1)) j * kN ((other W r lo hi).full c') plain z (at' (t + 1)) :=
        (div_mul_cancel₀ _ hK.ne').symm
      show W.ℓ j * (payAt W lam (τseq (t + 1)) _ - _) + ain ((other W r lo hi).house c') j (a j) (at' (t + 1)) * (retAt W lam (τseq (t + 1)) _ - _) ≤ D
      rw [g2, ← eR]
      exact (S.date_le (hτseq (t + 1)) hK0 hK (div_nonneg (hnonneg j (t + 1)) hK.le)).trans g1) hD hgD
  obtain ⟨η, u1, u2⟩ := key
  refine ⟨η, u1, u2.mono fun N hN => ?_⟩
  rw [CompleteLoopLongShareWorkers.val_line S'.ok (h.pos j), CompleteLoopLongShareWorkers.val_line S.ok (h0.pos j)]
  refine le_trans (le_of_eq ?_) (hN.trans (le_of_eq ?_))
  · refine congrArg (· + η) (sum_congr rfl fun t _ => ?_)
    exact congrArg (fun x => W.P.β j ^ t * crraUtility (W.σ j) x) (heat j t)
  · exact sum_congr rfl fun t _ => by rw [m0]

/-- **Two dates, far enough apart (PROVED, conditional; PARTIAL as a game).** The economy rests at the split `τ`. The split is `τ'` at dates before `T` and the rest split `τ` from `T` on, with `0 < T` so the first date is under `τ'`. Before `T` each later date gains at most `D` at the prices of the rest (`hd_pre`); from `T` on it gains at most `D + D2` (`hd_post`), where `D2` may be of first order in the levy. When `D` for ever and the discounted extra part are together worth less than the first date, the household loses over its life against the rest, in every outcome with that split sequence, whatever ballot and voting rule bring it there. Here `hd_pre` and `hd_post` are hypotheses; they are proved for a sunset sequence in `foresight_below_two_date` (conditional on the step bound `hstep`) and `foresight_above_two_date`, from the barriers between the two rests and the share bound. Existence of such an outcome is supplied for the charter sunset setting by `sunsetOutcome_exists`, with no splice of two segments. Still **OPEN**: a ballot forcing the second vote, the second vote on the rule and its rebasing at `T`; small `T`; and any gain conclusion. Decisiveness in the two towns is in `heads_two_date` and `claims_two_date`. The capital and claims at `T` are the outcome's own, identified once in the bounds through `kN` and `xN`, not counted twice. The levy taken at each date has no named receiver in this account. -/
theorem rest_or_two_date [W.PlainButBallot] (S : Steady W lbar k lam Kb e) {τ τ' D D2 : ℝ} {T : ℕ} (hT : 0 < T)
    (hτ : τ ∈ Set.Icc W.tlo W.thi) (hτ' : τ' ∈ Set.Icc W.tlo W.thi)
    (h0 : W.VoteEq c (still W.P.K0 (capTot W.P) τ) fun j _ => W.x0 j * W.P.K0) (hc : c ≤ capTot W.P) {j : I} (hrest : W.P.β j * retAt W lam τ W.P.K0 = 1)
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {W' : VInf Unit I κ J} [W'.PlainButBallot] (hsame : SameEconomy W W') (S' : Steady W' lbar k lam Kb e) (h : W'.VoteEq c' z a)
    (hs : ∀ t, z (at' t) 2 = if t < T then τ' else τ) (hD : 0 ≤ D) (hD2 : 0 ≤ D2)
    (hd_pre : ∀ t, t + 1 < T → let K := kN (W'.full c') plain z (at' (t + 1)); let x := xN (W'.full c') plain z a (at' (t + 1)) j
      (W.ℓ j - x) * (payAt W lam τ' K - payAt W lam τ W.P.K0) + x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K - W.P.K0)) ≤ D)
    (hd_post : ∀ t, T ≤ t + 1 → let K := kN (W'.full c') plain z (at' (t + 1)); let x := xN (W'.full c') plain z a (at' (t + 1)) j
      (W.ℓ j - x) * (payAt W lam τ K - payAt W lam τ W.P.K0) + x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K - W.P.K0)) ≤ D + D2)
    (hgD : D * W.P.β j + D2 * W.P.β j ^ T < (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j)) :
    LifeLoss W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) W' c' z a j := by
  have hβ := S.base.reg.β_pos j
  have hK0 := S.base.reg.K0_pos
  have eR : retAt W lam τ W.P.K0 = 1 / W.P.β j := by rw [eq_div_iff hβ.ne']; linarith
  obtain ⟨-, r0, y0, -⟩ := S.path (fun i => S.σ i j) (fun i => S.β i j) hc h0 (fun _ => rfl)
  obtain ⟨-, -, -, hcap, hnonneg, heat, hpos⟩ := S'.seq_path hc' h hs
  have hret : ∀ τ K, retAt W' lam τ K = retAt W lam τ K := fun τ K => retAt_same hsame
  have hpay : ∀ τ K, payAt W' lam τ K = payAt W lam τ K := fun τ K => payAt_same hsame
  simp only [hret, hpay, hsame.2.2.1] at heat
  have kst : ∀ n, kN (W.full c) plain (still W.P.K0 (capTot W.P) τ) n = W.P.K0 := fun n => by unfold kN; split <;> rfl
  have m0 : ∀ n, cN (W.house c) (W.r c (still W.P.K0 (capTot W.P) τ)) (W.y c (still W.P.K0 (capTot W.P) τ)) j (fun _ => W.x0 j * W.P.K0) n
      = W.ℓ j * payAt W lam τ W.P.K0 + (1 / W.P.β j - 1) * (W.x0 j * W.P.K0) := fun n => by
    have hA : ain (W.house c) j (fun _ => W.x0 j * W.P.K0) n = W.x0 j * W.P.K0 := by unfold ain; split <;> rfl
    unfold cN
    rw [hA, r0, y0, kst, eR]; ring
  have hA0 : ain (W'.house c') j (a j) (at' 0) = W.x0 j * W.P.K0 := by
    rw [ain_zero, hsame.2.2.2.1, hsame.2.1]
  have hKz : kN (W'.full c') plain z (at' 0) = W.P.K0 := by
    show W'.P.K0 = W.P.K0; rw [hsame.2.1]
  have hseq0 : (if 0 < T then τ' else τ) = τ' := ite_eq_left hT
  have key := loses_two_date (T := T) (σ := W.σ j) (g := (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j)) (D := D) (D2 := D2)
    (by linarith [S.base.σ_gt_one j]) (S.base.σ_gt_one j).ne' hβ (S.base.β_lt_one j) (l := W.ℓ j) (w0 := payAt W lam τ W.P.K0)
    (R := fun t => retAt W lam (if t < T then τ' else τ) (kN (W'.full c') plain z (at' t)))
    (w := fun t => payAt W lam (if t < T then τ' else τ) (kN (W'.full c') plain z (at' t)))
    (A := fun t => ain (W'.house c') j (a j) (at' t)) (fun t => hnonneg j t)
    (c := W.ℓ j * payAt W lam τ W.P.K0 + (1 / W.P.β j - 1) * (W.x0 j * W.P.K0)) (by rw [← m0 (at' 0)]; exact h0.pos j _) (by rw [hA0])
    (fun t => by have := hpos j t; rw [heat] at this; exact this)
    (by
      show W.ℓ j * (payAt W lam (if 0 < T then τ' else τ) (kN (W'.full c') plain z (at' 0)) - _) + ain (W'.house c') j (a j) (at' 0) * (retAt W lam (if 0 < T then τ' else τ) (kN (W'.full c') plain z (at' 0)) - _) ≤ _
      rw [hseq0, hA0, hKz, ← eR]
      exact (Steady.first_date hK0).le)
    (fun t => by
      have hK := hcap (t + 1)
      have g2 : ain (W'.house c') j (a j) (at' (t + 1)) = xN (W'.full c') plain z a (at' (t + 1)) j * kN (W'.full c') plain z (at' (t + 1)) :=
        (div_mul_cancel₀ _ hK.ne').symm
      by_cases ht : T ≤ t + 1
      · have g1 := hd_post t ht
        have hseq : (if t + 1 < T then τ' else τ) = τ := ite_eq_right (by omega)
        show W.ℓ j * (payAt W lam (if t + 1 < T then τ' else τ) _ - _) + ain (W'.house c') j (a j) (at' (t + 1)) * (retAt W lam (if t + 1 < T then τ' else τ) _ - _) ≤ D + (if T ≤ t + 1 then D2 else 0)
        rw [hseq, ite_eq_left ht, g2, ← eR]
        exact (S.date_le hτ hK0 hK (div_nonneg (hnonneg j (t + 1)) hK.le)).trans g1
      · have g1 := hd_pre t (by omega)
        have hseq : (if t + 1 < T then τ' else τ) = τ' := ite_eq_left (by omega)
        show W.ℓ j * (payAt W lam (if t + 1 < T then τ' else τ) _ - _) + ain (W'.house c') j (a j) (at' (t + 1)) * (retAt W lam (if t + 1 < T then τ' else τ) _ - _) ≤ D + (if T ≤ t + 1 then D2 else 0)
        rw [hseq, ite_eq_right ht, add_zero, g2, ← eR]
        exact (S.date_le hτ' hK0 hK (div_nonneg (hnonneg j (t + 1)) hK.le)).trans g1) hD hD2 hgD
  obtain ⟨η, u1, u2⟩ := key
  refine ⟨η, u1, u2.mono fun N hN => ?_⟩
  rw [CompleteLoopLongShareWorkers.val_line S'.ok (h.pos j), CompleteLoopLongShareWorkers.val_line S.ok (h0.pos j)]
  refine le_trans (le_of_eq ?_) (hN.trans (le_of_eq ?_))
  · refine congrArg (· + η) (sum_congr rfl fun t _ => ?_)
    exact congrArg (fun x => W.P.β j ^ t * crraUtility (W.σ j) x) (heat j t)
  · exact sum_congr rfl fun t _ => by rw [m0]

/-- **A far enough second date exists (PROVED, conditional; PARTIAL as a game).** If the permanent bound `D` leaves a strict margin against the first date, then there is a `T0 ≥ 1` such that at every `T ≥ T0` the discounted extra part `D2` after the undo fits in the margin, and `rest_or_two_date` applies to every outcome with that split sequence satisfying the two bounds. The bounds are proved for a sunset sequence in the two direction theorems, and existence is the charter sunset clause `sunsetOutcome_exists`; the second vote on the rule, amendment, small `T`, a sharp `T0`, and any gain conclusion remain **OPEN** as in `rest_or_two_date`. Not every `T` is claimed. -/
theorem rest_or_two_date_eventually [W.Plain] (S : Steady W lbar k lam Kb e) {τ τ' D D2 : ℝ}
    (hτ : τ ∈ Set.Icc W.tlo W.thi) (hτ' : τ' ∈ Set.Icc W.tlo W.thi)
    (h0 : W.VoteEq c (still W.P.K0 (capTot W.P) τ) fun j _ => W.x0 j * W.P.K0) (hc : c ≤ capTot W.P) {j : I} (hrest : W.P.β j * retAt W lam τ W.P.K0 = 1)
    (hD : 0 ≤ D) (hD2 : 0 ≤ D2)
    (hmargin : D * W.P.β j < (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j)) :
    ∃ T0 ≥ 1, ∀ T ≥ T0, ∀ {c' : ℝ}, c' ≤ capTot W.P → ∀ {r : VotingRulesOnMenu.VotingRule I} {lo hi : ℝ},
      Steady (other W r lo hi) lbar k lam Kb e → ∀ (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ), (other W r lo hi).VoteEq c' z a →
      (∀ t, z (at' t) 2 = if t < T then τ' else τ) →
      (∀ t, t + 1 < T → let K := kN ((other W r lo hi).full c') plain z (at' (t + 1)); let x := xN ((other W r lo hi).full c') plain z a (at' (t + 1)) j
        (W.ℓ j - x) * (payAt W lam τ' K - payAt W lam τ W.P.K0) + x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K - W.P.K0)) ≤ D) →
      (∀ t, T ≤ t + 1 → let K := kN ((other W r lo hi).full c') plain z (at' (t + 1)); let x := xN ((other W r lo hi).full c') plain z a (at' (t + 1)) j
        (W.ℓ j - x) * (payAt W lam τ K - payAt W lam τ W.P.K0) + x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K - W.P.K0)) ≤ D + D2) →
      LifeLoss W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) (other W r lo hi) c' z a j := by
  have hβ := S.base.reg.β_pos j
  have hlim : Tendsto (fun T : ℕ => D2 * W.P.β j ^ T) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le (S.base.β_lt_one j)).const_mul D2
  have hmargin2 : 0 < (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j) - D * W.P.β j := by linarith
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hlim.eventually_lt_const hmargin2)
  refine ⟨max T0 1, le_max_right _ _, fun T hT c' hc' r lo hi S' z a h hs hd_pre hd_post => ?_⟩
  have hsmall := hT0 T ((le_max_left _ _).trans hT)
  refine rest_or_two_date S (by omega) hτ hτ' h0 hc hrest hc' (sameEconomy_other r lo hi) S' h hs hD hD2 hd_pre hd_post ?_
  linarith

/-- **Below its part of the work, with a sunset (PROVED conditional on the step bound `hstep`; PARTIAL as a game).** As `foresight_below`, but the split is `τ'` at dates before `T` and the rest split `τ` from `T` on, given by the explicit sunset sequence `hs`. No second vote is claimed: `hs` is a hypothesis on the outcome here, and existence is supplied by the charter sunset clause in `foresight_below_window` and `heads_charter_two_date`, with no `hstep` or `hwage` hypothesis there. The bounds here are proved, not assumed: capital stays between the two rests (`seq_barrier_below` below, `seq_barrier_above_of_step` above, the latter conditional on the named step bound `hstep`; the eventual wage step `hwage` it also needs is proved inside, not assumed), and the share stays below the work part (`CoreAboveStays.above_stays`). Before `T` each later date gains at most the same `D` as the permanent motion, at the envelope of `Steady.date_le`, which is an upper bound on the gain at the prices of the rest, not the gain itself. From `T` on it gains at most `D + D2`, where `D2` is uniform: it does not depend on `T` or on the outcome, only on the town numbers through `hpost`. When `D` for ever and the discounted `D2` are together worth less than the first date, the household loses over its life. The levy taken at each date has no named receiver in this account. -/
theorem foresight_below_two_date [W.PlainButBallot] (S : Steady W lbar k lam Kb e) (hlam : 0 < lam) {G : Finset I} (hC : CoreAboveStays.Classes W.toVData G)
    {τ τ' K1 dw D2 : ℝ} {T : ℕ} (hT : 0 < T) (hτ : τ ∈ Set.Icc W.tlo W.thi) (hτ' : τ' ∈ Set.Icc W.tlo W.thi)
    (hττ : τ' < τ) (hθ : W.prod.α / (W.prod.α + W.prod.ω) ≤ τ)
    (h0 : W.VoteEq c (still W.P.K0 (capTot W.P) τ) fun j _ => W.x0 j * W.P.K0) (hc : c ≤ capTot W.P) {j : I} (hj : j ∉ G) (hrest : W.P.β j * retAt W lam τ W.P.K0 = 1)
    (hK1 : 0 < K1) (hrest1 : W.P.β j * retAt W lam τ' K1 = 1) (hdw0 : 0 ≤ dw) (hdw : payAt W lam τ' K1 - payAt W lam τ W.P.K0 ≤ dw)
    (hpost : W.ℓ j * (payAt W lam τ K1 - payAt W lam τ W.P.K0) ≤ W.ℓ j * dw + D2) (hD2 : 0 ≤ D2)
    (hgD : (W.ℓ j * (dw + lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K1 - W.P.K0))) * W.P.β j
      + D2 * W.P.β j ^ T < (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j))
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {W' : VInf Unit I κ J} [W'.PlainButBallot] (hsame : SameEconomy W W') (S' : Steady W' lbar k lam Kb e) (h : W'.VoteEq c' z a)
    (hs : ∀ t, z (at' t) 2 = if t < T then τ' else τ)
    (hstep : ∀ t, kN (W'.full c') plain z (at' t) ≤ kN (W'.full c') plain z (at' (t + 1)) →
      K1 < kN (W'.full c') plain z (at' (t + 1)) →
      max (payAt W lam (if t + 1 < T then τ' else τ) (kN (W'.full c') plain z (at' (t + 1)))
        - payAt W lam (if t < T then τ' else τ) (kN (W'.full c') plain z (at' t))) 0
        ≤ resAt W lam (kN (W'.full c') plain z (at' (t + 1))) - resAt W lam (kN (W'.full c') plain z (at' t))) :
    LifeLoss W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) W' c' z a j := by
  have hβ := S.base.reg.β_pos j
  have hK0 := S.base.reg.K0_pos
  have T' := S.tech hτ'
  have hv := div_pos (S.top_pos hK0) hK0
  have h01 : W.P.K0 ≤ K1 := by
    by_contra hlt
    push Not at hlt
    have g1 := T'.falls hK1 hlt
    have g2 : retAt W lam τ W.P.K0 < retAt W lam τ' W.P.K0 := by
      unfold retAt
      have := mul_pos (mul_pos (sub_pos.2 hττ) hlam) hv
      linarith
    have := mul_lt_mul_of_pos_left (g2.trans g1) hβ
    linarith
  obtain ⟨hl, -, -, P, -⟩ := S'.seq_path_full (fun i => by rw [hsame.2.2.2.2]; exact S.σ i j)
    (fun i => by rw [hsame.2.1]; exact S.β i j) hc' h hs
  have hret : ∀ τ K, retAt W' lam τ K = retAt W lam τ K := fun τ K => retAt_same hsame
  have hpay : ∀ τ K, payAt W' lam τ K = payAt W lam τ K := fun τ K => payAt_same hsame
  simp only [hret, hpay, hsame.2.2.1] at P
  have hA := CoreAboveStays.above_stays S'.base S'.ok h hl (G := G) (classes_same hsame hC)
  have hseq : ∀ t, (if t < T then τ' else τ) = τ ∨ (if t < T then τ' else τ) = τ' := fun t => by
    by_cases ht : t < T <;> simp [ht]
  have hlow : ∀ t, W.P.K0 ≤ kN (W'.full c') plain z (at' t) := fun t => by
    have := seq_barrier_below S (fun i => S.σ i j) (fun i => S.β i j) hβ hτ hτ' hK0 hK1 hrest hrest1 hc' hsame S' h hs hseq (min_le_left _ _) t
    rwa [min_eq_left h01] at this
  have hwage : ∃ T0 : ℕ, ∀ t, T0 ≤ t → kN (W'.full c') plain z (at' t) ≤ kN (W'.full c') plain z (at' (t + 1)) →
      max W.P.K0 K1 < kN (W'.full c') plain z (at' (t + 1)) →
      payAt W lam (if t < T then τ' else τ) (kN (W'.full c') plain z (at' t))
        ≤ payAt W lam (if t + 1 < T then τ' else τ) (kN (W'.full c') plain z (at' (t + 1))) := by
    refine ⟨0, fun t _ h1 _ => ?_⟩
    have hmono : (if t < T then τ' else τ) ≤ (if t + 1 < T then τ' else τ) := by
      by_cases ht : t + 1 < T
      · rw [ite_eq_left (by omega), ite_eq_left ht]
      · rw [ite_eq_right ht]
        by_cases ht2 : t < T
        · rw [ite_eq_left ht2]; exact hττ.le
        · rw [ite_eq_right ht2]
    have hτt : (if t < T then τ' else τ) ∈ Set.Icc W.tlo W.thi := by by_cases ht : t < T <;> simp [ht, hτ, hτ']
    have g1 := S.payAt_mono hτt (P.cap t) h1
    have g2 : payAt W lam (if t < T then τ' else τ) (kN (W'.full c') plain z (at' (t + 1)))
        ≤ payAt W lam (if t + 1 < T then τ' else τ) (kN (W'.full c') plain z (at' (t + 1))) := by
      unfold payAt
      refine mul_le_mul_of_nonneg_right ?_ (S.top_pos (P.cap (t + 1))).le
      have := mul_le_mul_of_nonneg_right hmono hlam.le
      linarith
    exact g1.trans g2
  have hup : ∀ t, kN (W'.full c') plain z (at' t) ≤ K1 := fun t => by
    have := seq_barrier_above_of_step S (fun i => S.σ i j) (fun i => S.β i j) hβ hτ hτ' hK0 hK1 hrest hrest1 hc' hsame S' h hs hseq (le_max_left _ _)
      (fun t h1 h2 => hstep t h1 (by rwa [max_eq_right h01] at h2)) hwage t
    rwa [max_eq_right h01] at this
  have hcf : 0 ≤ lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) := mul_nonneg (mul_nonneg hlam.le (sub_nonneg.2 hθ)) hv.le
  have hs0 := mul_nonneg hcf (sub_nonneg.2 h01)
  refine rest_or_two_date S hT hτ hτ' h0 hc hrest hc' hsame S' h hs
    (D := W.ℓ j * (dw + lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K1 - W.P.K0))) (D2 := D2)
    (mul_nonneg (S.works j).le (add_nonneg hdw0 hs0)) hD2 (fun t _ => ?_) (fun t _ => ?_) hgD
  · intro K x
    have hK : 0 < K := P.cap (t + 1)
    have hupK : K ≤ K1 := hup (t + 1)
    have hx0 : 0 ≤ x := div_nonneg (P.nonneg j (t + 1)) hK.le
    have hx1 : x < W.ℓ j := by have hv := (hA (at' (t + 1))).2 j hj; rwa [hsame.2.2.1] at hv
    have g1 := (sub_le_sub_right (T'.wage_up hK hupK) (payAt W lam τ W.P.K0)).trans hdw
    have g2 := mul_le_mul_of_nonneg_left g1 (sub_pos.2 hx1).le
    have g3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hupK W.P.K0) hcf) hx0
    have g4 := mul_le_mul_of_nonneg_right hx1.le hs0
    have g5 := mul_nonneg hx0 hdw0
    linarith
  · intro K x
    have hK : 0 < K := P.cap (t + 1)
    have hupK : K ≤ K1 := hup (t + 1)
    have hlowK : W.P.K0 ≤ K := hlow (t + 1)
    have hx0 : 0 ≤ x := div_nonneg (P.nonneg j (t + 1)) hK.le
    have hx1 : x < W.ℓ j := by have hv := (hA (at' (t + 1))).2 j hj; rwa [hsame.2.2.1] at hv
    have g1 : payAt W lam τ K - payAt W lam τ W.P.K0 ≤ payAt W lam τ K1 - payAt W lam τ W.P.K0 :=
      sub_le_sub_right (S.payAt_mono hτ hK hupK) _
    have g2 := mul_le_mul_of_nonneg_left g1 (sub_pos.2 hx1).le
    have g3 : x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K - W.P.K0))
        ≤ W.ℓ j * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K1 - W.P.K0)) := by
      refine mul_le_mul hx1.le (mul_le_mul_of_nonneg_left (sub_le_sub_right hupK W.P.K0) hcf) (mul_nonneg hcf (sub_nonneg.2 hlowK)) (S.works j).le
    have g4 : (W.ℓ j - x) * (payAt W lam τ K1 - payAt W lam τ W.P.K0) ≤ W.ℓ j * (payAt W lam τ K1 - payAt W lam τ W.P.K0) := by
      refine mul_le_mul_of_nonneg_right (by linarith) ?_
      have := S.payAt_mono hτ hK0 h01
      linarith
    linarith

/-- **Above its part of the work, with a sunset (PROVED; PARTIAL as a game).** As `foresight_above`, but the split is `τ'` at dates before `T` and the rest split `τ` from `T` on, given by the explicit sunset sequence `hs`. No second vote is claimed: `hs` is a hypothesis on the outcome here, and existence is supplied by the charter sunset clause in `claims_charter_two_date`. Here the split never rises, so both barriers are proved with no step hypothesis (`seq_barrier_below`, `seq_barrier_above`; the eventual wage step `hwage` the latter needs is proved inside from `T` on, not assumed), and the share stays above the work part (`CoreAboveStays.above_stays`). Before `T` each later date gains at most the same `D` as the permanent motion, at the envelope of `Steady.date_le`, not the gain itself. From `T` on at most `D + D2`, with `D2` uniform in `T` and in the outcome through `hpost`. The levy taken at each date has no named receiver in this account. -/
theorem foresight_above_two_date [W.PlainButBallot] (S : Steady W lbar k lam Kb e) (hlam : 0 < lam) {G : Finset I} (hC : CoreAboveStays.Classes W.toVData G)
    {τ τ' K1 dw D2 : ℝ} {T : ℕ} (hT : 0 < T) (hτ : τ ∈ Set.Icc W.tlo W.thi) (hτ' : τ' ∈ Set.Icc W.tlo W.thi)
    (hττ : τ < τ') (hθ : τ ≤ W.prod.α / (W.prod.α + W.prod.ω))
    (h0 : W.VoteEq c (still W.P.K0 (capTot W.P) τ) fun j _ => W.x0 j * W.P.K0) (hc : c ≤ capTot W.P) {j : I} (hj : j ∈ G) (hrest : W.P.β j * retAt W lam τ W.P.K0 = 1)
    (hK1 : 0 < K1) (hrest1 : W.P.β j * retAt W lam τ' K1 = 1) (hdw0 : 0 ≤ dw) (hdw : payAt W lam τ W.P.K0 - payAt W lam τ' K1 ≤ dw)
    (hpost : (1 - W.ℓ j) * (payAt W lam τ W.P.K0 - payAt W lam τ K1) ≤ (1 - W.ℓ j) * dw + D2) (hD2 : 0 ≤ D2)
    (hgD : ((1 - W.ℓ j) * dw + lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K1)) * W.P.β j
      + D2 * W.P.β j ^ T < (τ' - τ) * lam * W.prod.top W.P.K0 * (W.x0 j - W.ℓ j) * (1 - W.P.β j))
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {W' : VInf Unit I κ J} [W'.PlainButBallot] (hsame : SameEconomy W W') (S' : Steady W' lbar k lam Kb e) (h : W'.VoteEq c' z a)
    (hs : ∀ t, z (at' t) 2 = if t < T then τ' else τ) :
    LifeLoss W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) W' c' z a j := by
  have hβ := S.base.reg.β_pos j
  have hK0 := S.base.reg.K0_pos
  have T' := S.tech hτ'
  have hv := div_pos (S.top_pos hK0) hK0
  have h01 : K1 ≤ W.P.K0 := by
    by_contra hlt
    push Not at hlt
    have g1 := T'.falls hK0 hlt
    have g2 : retAt W lam τ' W.P.K0 < retAt W lam τ W.P.K0 := by
      unfold retAt
      have := mul_pos (mul_pos (sub_pos.2 hττ) hlam) hv
      linarith
    have := mul_lt_mul_of_pos_left (g1.trans g2) hβ
    linarith
  obtain ⟨hl, -, -, P, -⟩ := S'.seq_path_full (fun i => by rw [hsame.2.2.2.2]; exact S.σ i j)
    (fun i => by rw [hsame.2.1]; exact S.β i j) hc' h hs
  have hret : ∀ τ K, retAt W' lam τ K = retAt W lam τ K := fun τ K => retAt_same hsame
  have hpay : ∀ τ K, payAt W' lam τ K = payAt W lam τ K := fun τ K => payAt_same hsame
  simp only [hret, hpay, hsame.2.2.1] at P
  have hA := CoreAboveStays.above_stays S'.base S'.ok h hl (G := G) (classes_same hsame hC)
  have hseq : ∀ t, (if t < T then τ' else τ) = τ ∨ (if t < T then τ' else τ) = τ' := fun t => by
    by_cases ht : t < T <;> simp [ht]
  have hlow : ∀ t, K1 ≤ kN (W'.full c') plain z (at' t) := fun t => by
    have := seq_barrier_below S (fun i => S.σ i j) (fun i => S.β i j) hβ hτ hτ' hK0 hK1 hrest hrest1 hc' hsame S' h hs hseq (min_le_left _ _) t
    rwa [min_eq_right h01] at this
  have hwage : ∃ T0 : ℕ, ∀ t, T0 ≤ t → kN (W'.full c') plain z (at' t) ≤ kN (W'.full c') plain z (at' (t + 1)) →
      max W.P.K0 K1 < kN (W'.full c') plain z (at' (t + 1)) →
      payAt W lam (if t < T then τ' else τ) (kN (W'.full c') plain z (at' t))
        ≤ payAt W lam (if t + 1 < T then τ' else τ) (kN (W'.full c') plain z (at' (t + 1))) := by
    refine ⟨T, fun t ht h1 _ => ?_⟩
    rw [ite_eq_right (by omega : ¬ t < T), ite_eq_right (by omega : ¬ t + 1 < T)]
    exact S.payAt_mono hτ (P.cap t) h1
  have hup : ∀ t, kN (W'.full c') plain z (at' t) ≤ W.P.K0 := fun t => by
    have hanti : ∀ t, (if t + 1 < T then τ' else τ) ≤ (if t < T then τ' else τ) := fun t => by
      by_cases ht : t < T
      · rw [ite_eq_left ht]
        by_cases ht2 : t + 1 < T
        · rw [ite_eq_left ht2]
        · rw [ite_eq_right ht2]; exact hττ.le
      · rw [ite_eq_right ht, ite_eq_right (by omega : ¬ t + 1 < T)]
    have hτseq : ∀ t, (if t < T then τ' else τ) ∈ Set.Icc W.tlo W.thi := fun t => by
      by_cases ht : t < T <;> simp [ht, hτ, hτ']
    have := seq_barrier_above S (fun i => S.σ i j) (fun i => S.β i j) hβ hτ hτ' hK0 hK1 hrest hrest1 hc' hsame S' h hs hseq hτseq hanti (le_max_left _ _) hwage t
    rwa [max_eq_left h01] at this
  have hcf : 0 ≤ lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) := mul_nonneg (mul_nonneg hlam.le (sub_nonneg.2 hθ)) hv.le
  have hs0 := mul_nonneg hcf (sub_nonneg.2 h01)
  have hℓ1 : W.ℓ j ≤ 1 := by rw [← S.base.ℓ_sum]; exact single_le_sum (fun i _ => S.base.ℓ_nonneg i) (mem_univ j)
  refine rest_or_two_date S hT hτ hτ' h0 hc hrest hc' hsame S' h hs
    (D := (1 - W.ℓ j) * dw + lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K1)) (D2 := D2)
    (add_nonneg (mul_nonneg (sub_nonneg.2 hℓ1) hdw0) hs0) hD2 (fun t _ => ?_) (fun t _ => ?_) (by linarith [hgD])
  · intro K x
    have hK : 0 < K := P.cap (t + 1)
    have hlowK : K1 ≤ K := hlow (t + 1)
    have hx1 : W.ℓ j < x := by have hv := (hA (at' (t + 1))).1 j hj; rwa [hsame.2.2.1] at hv
    have hx2 : x ≤ 1 := (div_le_one hK).2 ((single_le_sum (fun i _ => P.nonneg i (t + 1)) (mem_univ j)).trans (P.own (t + 1)).le)
    have hx0 : 0 ≤ x := (S.works j).le.trans hx1.le
    have g1 := (sub_le_sub_left (T'.wage_up hK1 hlowK) (payAt W lam τ W.P.K0)).trans hdw
    have g2 := mul_le_mul_of_nonneg_left g1 (sub_pos.2 hx1).le
    have g3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hlowK W.P.K0) hcf) hx0
    have g4 := mul_le_mul_of_nonneg_right hx2 hs0
    have g5 := mul_le_mul_of_nonneg_right (sub_le_sub_right hx2 (W.ℓ j)) hdw0
    linarith
  · intro K x
    have hK : 0 < K := P.cap (t + 1)
    have hlowK : K1 ≤ K := hlow (t + 1)
    have hupK : K ≤ W.P.K0 := hup (t + 1)
    have hx1 : W.ℓ j < x := by have hv := (hA (at' (t + 1))).1 j hj; rwa [hsame.2.2.1] at hv
    have hx2 : x ≤ 1 := (div_le_one hK).2 ((single_le_sum (fun i _ => P.nonneg i (t + 1)) (mem_univ j)).trans (P.own (t + 1)).le)
    have hx0 : 0 ≤ x := (S.works j).le.trans hx1.le
    have g1 : payAt W lam τ W.P.K0 - payAt W lam τ K ≤ payAt W lam τ W.P.K0 - payAt W lam τ K1 :=
      sub_le_sub_left (S.payAt_mono hτ hK1 hlowK) _
    have g2 : (x - W.ℓ j) * (payAt W lam τ W.P.K0 - payAt W lam τ K) ≤ (1 - W.ℓ j) * (payAt W lam τ W.P.K0 - payAt W lam τ K1) := by
      refine mul_le_mul (by linarith) g1 ?_ (by linarith)
      have := S.payAt_mono hτ hK hupK
      linarith
    have g3 : x * (lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K))
        ≤ lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K1) := by
      have h1 : lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K)
          ≤ lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K1) :=
        mul_le_mul_of_nonneg_left (by linarith) hcf
      calc x * (lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K))
          ≤ 1 * (lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K1)) :=
            mul_le_mul hx2 h1 (mul_nonneg hcf (by linarith)) zero_le_one
        _ = _ := one_mul _
    rw [show (W.ℓ j - x) * (payAt W lam τ K - payAt W lam τ W.P.K0)
        + x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K - W.P.K0))
      = (x - W.ℓ j) * (payAt W lam τ W.P.K0 - payAt W lam τ K)
        + x * (lam * (W.prod.α / (W.prod.α + W.prod.ω) - τ) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K)) by ring]
    linarith

/-- **Two dates, with the bound changing before the second date (PROVED,
conditional; PARTIAL as a game).** As `rest_or_two_date`, but the later-date
bound changes at a threshold `U ≤ T` rather than at `T` itself: before `U` each
later date gains at most `D` at the prices of the rest, valued at the prices of
the rest and not the gain itself (`hd_pre`), and from `U` on at most `D + D2`
(`hd_post`, at whichever split is in force then). The extra part is discounted
by `β ^ U`. This is the form the window barrier needs: capital is within `δ`
of the higher rest only far enough before `T`, and the crude bound after that
is paid by discounting from `U = T - 2 * W`. Existence of the outcome is the
charter sunset clause below; the second vote on the rule, small `T`, a sharp
threshold and any gain conclusion remain **OPEN**. The capital and claims at
`T` are the outcome's own, identified once through `kN` and `xN`, not counted
twice. The levy taken at each date has no named receiver in this account: the
receiver is **NOWHERE** here. -/
theorem rest_or_two_date_window [W.PlainButBallot] (S : Steady W lbar k lam Kb e) {τ τ' D D2 : ℝ}
    {T U : ℕ} (hT : 0 < T) (hUT : U ≤ T)
    (hτ : τ ∈ Set.Icc W.tlo W.thi) (hτ' : τ' ∈ Set.Icc W.tlo W.thi)
    (h0 : W.VoteEq c (still W.P.K0 (capTot W.P) τ) fun j _ => W.x0 j * W.P.K0) (hc : c ≤ capTot W.P) {j : I} (hrest : W.P.β j * retAt W lam τ W.P.K0 = 1)
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {W' : VInf Unit I κ J} [W'.PlainButBallot] (hsame : SameEconomy W W') (S' : Steady W' lbar k lam Kb e) (h : W'.VoteEq c' z a)
    (hs : ∀ t, z (at' t) 2 = if t < T then τ' else τ) (hD : 0 ≤ D) (hD2 : 0 ≤ D2)
    (hd_pre : ∀ t, t + 1 < U → let K := kN (W'.full c') plain z (at' (t + 1)); let x := xN (W'.full c') plain z a (at' (t + 1)) j
      (W.ℓ j - x) * (payAt W lam τ' K - payAt W lam τ W.P.K0) + x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K - W.P.K0)) ≤ D)
    (hd_post : ∀ t, U ≤ t + 1 → let K := kN (W'.full c') plain z (at' (t + 1)); let x := xN (W'.full c') plain z a (at' (t + 1)) j
      (W.ℓ j - x) * (payAt W lam (if t + 1 < T then τ' else τ) K - payAt W lam τ W.P.K0) + x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K - W.P.K0)) ≤ D + D2)
    (hgD : D * W.P.β j + D2 * W.P.β j ^ U < (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j)) :
    LifeLoss W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) W' c' z a j := by
  have hβ := S.base.reg.β_pos j
  have hK0 := S.base.reg.K0_pos
  have eR : retAt W lam τ W.P.K0 = 1 / W.P.β j := by rw [eq_div_iff hβ.ne']; linarith
  obtain ⟨-, r0, y0, -⟩ := S.path (fun i => S.σ i j) (fun i => S.β i j) hc h0 (fun _ => rfl)
  obtain ⟨-, -, -, hcap, hnonneg, heat, hpos⟩ := S'.seq_path hc' h hs
  have hret : ∀ τ K, retAt W' lam τ K = retAt W lam τ K := fun τ K => retAt_same hsame
  have hpay : ∀ τ K, payAt W' lam τ K = payAt W lam τ K := fun τ K => payAt_same hsame
  simp only [hret, hpay, hsame.2.2.1] at heat
  have kst : ∀ n, kN (W.full c) plain (still W.P.K0 (capTot W.P) τ) n = W.P.K0 := fun n => by unfold kN; split <;> rfl
  have m0 : ∀ n, cN (W.house c) (W.r c (still W.P.K0 (capTot W.P) τ)) (W.y c (still W.P.K0 (capTot W.P) τ)) j (fun _ => W.x0 j * W.P.K0) n
      = W.ℓ j * payAt W lam τ W.P.K0 + (1 / W.P.β j - 1) * (W.x0 j * W.P.K0) := fun n => by
    have hA : ain (W.house c) j (fun _ => W.x0 j * W.P.K0) n = W.x0 j * W.P.K0 := by unfold ain; split <;> rfl
    unfold cN
    rw [hA, r0, y0, kst, eR]; ring
  have hA0 : ain (W'.house c') j (a j) (at' 0) = W.x0 j * W.P.K0 := by
    rw [ain_zero, hsame.2.2.2.1, hsame.2.1]
  have hKz : kN (W'.full c') plain z (at' 0) = W.P.K0 := by
    show W'.P.K0 = W.P.K0; rw [hsame.2.1]
  have hseq0 : (if 0 < T then τ' else τ) = τ' := ite_eq_left hT
  have key := loses_two_date (T := U) (σ := W.σ j) (g := (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j)) (D := D) (D2 := D2)
    (by linarith [S.base.σ_gt_one j]) (S.base.σ_gt_one j).ne' hβ (S.base.β_lt_one j) (l := W.ℓ j) (w0 := payAt W lam τ W.P.K0)
    (R := fun t => retAt W lam (if t < T then τ' else τ) (kN (W'.full c') plain z (at' t)))
    (w := fun t => payAt W lam (if t < T then τ' else τ) (kN (W'.full c') plain z (at' t)))
    (A := fun t => ain (W'.house c') j (a j) (at' t)) (fun t => hnonneg j t)
    (c := W.ℓ j * payAt W lam τ W.P.K0 + (1 / W.P.β j - 1) * (W.x0 j * W.P.K0)) (by rw [← m0 (at' 0)]; exact h0.pos j _) (by rw [hA0])
    (fun t => by have := hpos j t; rw [heat] at this; exact this)
    (by
      show W.ℓ j * (payAt W lam (if 0 < T then τ' else τ) (kN (W'.full c') plain z (at' 0)) - _) + ain (W'.house c') j (a j) (at' 0) * (retAt W lam (if 0 < T then τ' else τ) (kN (W'.full c') plain z (at' 0)) - _) ≤ _
      rw [hseq0, hA0, hKz, ← eR]
      exact (Steady.first_date hK0).le)
    (fun t => by
      have hK := hcap (t + 1)
      have g2 : ain (W'.house c') j (a j) (at' (t + 1)) = xN (W'.full c') plain z a (at' (t + 1)) j * kN (W'.full c') plain z (at' (t + 1)) :=
        (div_mul_cancel₀ _ hK.ne').symm
      have hτseq : (if t + 1 < T then τ' else τ) ∈ Set.Icc W.tlo W.thi := by
        by_cases ht : t + 1 < T <;> simp [ht, hτ, hτ']
      by_cases ht : U ≤ t + 1
      · have g1 := hd_post t ht
        show W.ℓ j * (payAt W lam (if t + 1 < T then τ' else τ) _ - _) + ain (W'.house c') j (a j) (at' (t + 1)) * (retAt W lam (if t + 1 < T then τ' else τ) _ - _) ≤ D + (if U ≤ t + 1 then D2 else 0)
        rw [ite_eq_left ht, g2, ← eR]
        exact (S.date_le hτseq hK0 hK (div_nonneg (hnonneg j (t + 1)) hK.le)).trans g1
      · have g1 := hd_pre t (by omega)
        have hseq : (if t + 1 < T then τ' else τ) = τ' := ite_eq_left (by omega)
        show W.ℓ j * (payAt W lam (if t + 1 < T then τ' else τ) _ - _) + ain (W'.house c') j (a j) (at' (t + 1)) * (retAt W lam (if t + 1 < T then τ' else τ) _ - _) ≤ D + (if U ≤ t + 1 then D2 else 0)
        rw [hseq, ite_eq_right ht, add_zero, g2, ← eR]
        exact (S.date_le hτ' hK0 hK (div_nonneg (hnonneg j (t + 1)) hK.le)).trans g1) hD hD2 hgD
  obtain ⟨η, u1, u2⟩ := key
  refine ⟨η, u1, u2.mono fun N hN => ?_⟩
  rw [CompleteLoopLongShareWorkers.val_line S'.ok (h.pos j), CompleteLoopLongShareWorkers.val_line S.ok (h0.pos j)]
  refine le_trans (le_of_eq ?_) (hN.trans (le_of_eq ?_))
  · refine congrArg (· + η) (sum_congr rfl fun t _ => ?_)
    exact congrArg (fun x => W.P.β j ^ t * crraUtility (W.σ j) x) (heat j t)
  · exact sum_congr rfl fun t _ => by rw [m0]

/-- **Capital within `δ` of the higher rest, far enough before the sunset
(PROVED, with no step bound `hstep` and no wage step `hwage` assumed).** The
split is `τ'` before `T` and the rest split `τ` from `T` on, with `τ' ≤ τ`:
the heads direction, where the split rises at `T`. At every date `s` with
`s + 2 * Wd ≤ T`, capital is at most `K1 + δ`, where `K1` is the rest at `τ'`.
The step bound before `T` is proved, since the split does not rise there
(`step_of_not_rise`); the wage step `hwage` at steps `u < T`, including
`u = T - 1` into `T`, is proved from the pay rising in the split (the split
does not fall) and in capital. Only the sunset `hstep` slack is never needed. The uniform floor is `even_floor` at the wage income
`lmin * payAt W lam τ' K0`, with capital never below the lower rest `K0`
(`seq_barrier_below`); the uniform bound on all that is eaten is `resAt W lam
Kb`, with capital never above `Kb` (`kN_le_of_vote`, exported from
`good_of_vote`). `δ` and the window `Wd` are given here, subject to `hW`; where they are chosen, in `foresight_below_window`, it is from pre-outcome data only:
`q = β * retAt W lam τ' (K1 + δ)`, the floor and `resAt W lam Kb` do not depend
on `T` or on the outcome. No claim is made at dates after `T - 2 * Wd`, and
exact `K ≤ K1` is not claimed. -/
theorem seq_barrier_above_window [W.PlainButBallot] (S : Steady W lbar k lam Kb e)
    {σ β τ τ' K0 K1 δ lmin : ℝ} {T Wd s : ℕ}
    (hσ : ∀ j, W.σ j = σ) (hβ : ∀ j, W.P.β j = β) (hβpos : 0 < β)
    (hτ : τ ∈ Set.Icc W.tlo W.thi) (hτ' : τ' ∈ Set.Icc W.tlo W.thi) (hττ : τ' ≤ τ)
    (hK0 : 0 < K0) (hK1 : 0 < K1) (h01 : K0 ≤ K1) (hδ : 0 < δ)
    (hrest0 : β * retAt W lam τ K0 = 1) (hrest1 : β * retAt W lam τ' K1 = 1)
    (hstart : W.P.K0 ≤ K1) (hlmin : 0 < lmin) (hlmin_le : ∀ j, lmin ≤ W.ℓ j)
    (hW : ((β * retAt W lam τ' (K1 + δ)) ^ (1 / σ)) ^ Wd * resAt W lam Kb
      < lmin * payAt W lam τ' K0 * (1 - β) ^ (1 / (σ - 1)))
    {c' : ℝ} (hc' : c' ≤ capTot W.P) {W' : VInf Unit I κ J} [W'.PlainButBallot]
    (hsame : SameEconomy W W') (S' : Steady W' lbar k lam Kb e) (h : W'.VoteEq c' z a)
    (hs : ∀ t, z (at' t) 2 = if t < T then τ' else τ) (hsW : s + 2 * Wd ≤ T) :
    kN (W'.full c') plain z (at' s) ≤ K1 + δ := by
  obtain ⟨hl, hr, hy, P, -⟩ := S'.seq_path_full (fun i => by rw [hsame.2.2.2.2]; exact hσ i)
    (fun i => by rw [hsame.2.1]; exact hβ i) hc' h hs
  have hret : ∀ τ K, retAt W' lam τ K = retAt W lam τ K := fun τ K => retAt_same hsame
  have hpay : ∀ τ K, payAt W' lam τ K = payAt W lam τ K := fun τ K => payAt_same hsame
  simp only [hret, hpay, hsame.2.2.1] at P
  obtain ⟨j0⟩ := P.one
  have hσpos : 0 < σ := by rw [← hσ j0]; linarith [S.base.σ_gt_one j0]
  set K : ℕ → ℝ := fun t => kN (W'.full c') plain z (at' t) with hKd
  set τseq : ℕ → ℝ := fun t => if t < T then τ' else τ with hτseqd
  have hτseq : ∀ t, τseq t ∈ Set.Icc W.tlo W.thi := fun t => by
    by_cases ht : t < T <;> simp [hτseqd, ht, hτ, hτ']
  have hτseq_le : ∀ t, τ' ≤ τseq t ∧ τseq t ≤ τ := fun t => by
    by_cases ht : t < T <;> simp [hτseqd, ht, hττ]
  have hseq : ∀ t, τseq t = τ ∨ τseq t = τ' := fun t => by
    by_cases ht : t < T <;> simp [hτseqd, ht]
  have hlow : ∀ t, K0 ≤ K t := fun t => by
    have hv := seq_barrier_below S hσ hβ hβpos hτ hτ' hK0 hK1 hrest0 hrest1 hc' hsame S' h hs hseq
      (min_le_left _ _) t
    rwa [min_eq_left h01] at hv
  have hKb : ∀ t, K t ≤ Kb := fun t =>
    kN_le_of_vote S'.base S'.ok S'.rent_only S'.lasts S'.none S'.start S'.high S'.room hc' h (at' t)
  have hq0 : 0 < β * retAt W lam τ' (K1 + δ) :=
    mul_pos hβpos ((S.tech hτ').ret_pos (by linarith))
  have hq1 : β * retAt W lam τ' (K1 + δ) < 1 := by
    have hv := mul_lt_mul_of_pos_left ((S.tech hτ').falls hK1 (by linarith : K1 < K1 + δ)) hβpos
    linarith
  have hfl : 0 < lmin * payAt W lam τ' K0 * (1 - β) ^ (1 / (σ - 1)) := by
    have hβ1 : β < 1 := by rw [← hβ j0]; exact S.base.β_lt_one j0
    exact mul_pos (mul_pos hlmin ((S.tech hτ').wage_pos hK0))
      (Real.rpow_pos_of_pos (by linarith) _)
  refine seq_above_window hσpos P hδ.le hK1.le hq0 hq1 hfl ?_ hsW (fun u => ?_) (fun u huT huK => ?_)
    (fun u hu h1 _ => ?_) (fun u hu h1 _ => ?_) (fun j u => ?_) (fun u _ => ?_) hW
  · show K 0 ≤ K1 + δ
    have e0 : K 0 = W.P.K0 := by show W'.P.K0 = W.P.K0; rw [hsame.2.1]
    rw [e0]; linarith
  · show 0 ≤ retAt W lam (τseq u) (K u)
    exact ((S.tech (hτseq u)).ret_pos (P.cap u)).le
  · show β * retAt W lam (τseq u) (K u) ≤ β * retAt W lam τ' (K1 + δ)
    refine mul_le_mul_of_nonneg_left ?_ hβpos.le
    exact (S.retAt_le_of_τ_le (hτseq_le u).1 (P.cap u)).trans
      (S.retAt_le_of_le hτ' (by linarith) huK)
  · show max (payAt W lam (τseq (u + 1)) (K (u + 1)) - payAt W lam (τseq u) (K u)) 0
      ≤ (retAt W lam (τseq (u + 1)) (K (u + 1)) * K (u + 1) + payAt W lam (τseq (u + 1)) (K (u + 1)))
        - (retAt W lam (τseq u) (K u) * K u + payAt W lam (τseq u) (K u))
    have e1 : τseq u = τ' := ite_eq_left (by omega)
    have e2 : τseq (u + 1) = τ' := ite_eq_left hu
    rw [e1, e2, S.resAt_eq (P.cap u), S.resAt_eq (P.cap (u + 1))]
    exact step_of_not_rise S hτ' (P.cap u) (P.cap (u + 1)) h1 le_rfl
  · show payAt W lam (τseq u) (K u) ≤ payAt W lam (τseq (u + 1)) (K (u + 1))
    have hmono : τseq u ≤ τseq (u + 1) := by
      by_cases h1 : u + 1 < T
      · rw [show τseq u = τ' from ite_eq_left (by omega), show τseq (u + 1) = τ' from ite_eq_left h1]
      · rw [show τseq (u + 1) = τ from ite_eq_right h1]
        exact (hτseq_le u).2
    exact (S.payAt_le_of_τ_le hmono (P.cap u)).trans (S.payAt_mono (hτseq (u + 1)) (P.cap u) h1)
  · -- the uniform floor, from `even_floor`
    have hβj : W'.P.β j = β := by rw [hsame.2.1]; exact hβ j
    have hσj : W'.σ j = σ := by rw [hsame.2.2.2.2]; exact hσ j
    have hr0 : ∀ n, 0 ≤ W'.r c' z n := fun n => by
      rw [at_eq n, hr]
      show 0 ≤ retAt W' lam (τseq n.1) (K n.1)
      rw [hret]
      exact ((S.tech (hτseq n.1)).ret_pos (P.cap n.1)).le
    have hw : ∀ n, lmin * payAt W lam τ' K0 ≤ W'.y c' z j n := fun n => by
      rw [at_eq n, hy]
      show lmin * payAt W lam τ' K0 ≤ W'.ℓ j * payAt W' lam (τseq n.1) (K n.1)
      rw [hpay, hsame.2.2.1]
      have v1 : payAt W lam τ' K0 ≤ payAt W lam (τseq n.1) (K n.1) :=
        (S.payAt_le_of_τ_le (hτseq_le n.1).1 hK0).trans
          (S.payAt_mono (hτseq n.1) hK0 (hlow n.1))
      exact mul_le_mul (hlmin_le j) v1 ((S.tech hτ').wage_pos hK0).le (S.works j).le
    have hv := even_floor S'.base S'.ok h hr0 (mul_pos hlmin ((S.tech hτ').wage_pos hK0)) hw (at' u)
    rw [hβj, hσj] at hv
    exact hv
  · show ∑ j, eat W' c' z a j u ≤ resAt W lam Kb
    have e1 := P.all_eat u
    have e2 : retAt W lam (τseq u) (K u) * K u + payAt W lam (τseq u) (K u) = resAt W lam (K u) :=
      S.resAt_eq (P.cap u)
    have e3 : resAt W lam (K u) ≤ resAt W lam Kb := S.resAt_mono hτ (P.cap u) (hKb u)
    linarith [P.cap (u + 1)]

/-- **Below its part of the work, with a charter sunset far enough away
(PROVED, with no step bound `hstep` assumed; PARTIAL as a game).** As
`foresight_below`, but the split is `τ'` before `T` and the rest split `τ` from
`T` on, in any outcome in a setting `W'` with the same economy, plain but for
its ballot: in particular the charter sunset setting, whose outcome exists
below. Capital is within `δ` of the higher rest `K1` at dates before
`T - 2 * Wd` (`seq_barrier_above_window`, no `hstep`, the wage step `hwage`
proved inside), so before that threshold each later date gains at most
`D + extra(δ)` at the envelope of `Steady.date_le`, valued at the prices of
the rest and not the gain itself, where `extra(δ)` is explicit and linear in
`δ` through the tangent bound on output. From `T - 2 * Wd` on the crude uniform
bound `Dcrude` applies, with capital at most `Kb` (`kN_le_of_vote`), paid by
discounting from `T - 2 * Wd`. `δ` is chosen small from the strict margin of
the permanent motion, then `Wd`, then `T0 ≥ 2 * Wd + 1`, none sharp; small `T`
is not claimed. The second vote on the rule, amendment of the charter clause
and any gain conclusion remain **OPEN**. The levy taken at each date has no
named receiver in this account: the receiver is **NOWHERE** here. -/
theorem foresight_below_window [W.PlainButBallot] (S : Steady W lbar k lam Kb e) (hlam : 0 < lam)
    {G : Finset I} (hC : CoreAboveStays.Classes W.toVData G)
    {τ τ' K1 dw : ℝ}
    (hτ : τ ∈ Set.Icc W.tlo W.thi) (hτ' : τ' ∈ Set.Icc W.tlo W.thi)
    (hττ : τ' < τ) (hθ : W.prod.α / (W.prod.α + W.prod.ω) ≤ τ)
    (h0 : W.VoteEq c (still W.P.K0 (capTot W.P) τ) fun j _ => W.x0 j * W.P.K0) (hc : c ≤ capTot W.P)
    {j : I} (hj : j ∉ G) (hrest : W.P.β j * retAt W lam τ W.P.K0 = 1)
    (hK1 : 0 < K1) (hrest1 : W.P.β j * retAt W lam τ' K1 = 1) (hdw0 : 0 ≤ dw)
    (hdw : payAt W lam τ' K1 - payAt W lam τ W.P.K0 ≤ dw)
    (hmargin : (W.ℓ j * (dw + lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K1 - W.P.K0))) * W.P.β j
      < (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j)) :
    ∃ δ > 0, ∃ Wd T0 : ℕ, 2 * Wd + 1 ≤ T0 ∧ ∀ T ≥ T0, ∀ {W' : VInf Unit I κ J} [W'.PlainButBallot],
      SameEconomy W W' → ∀ {c' : ℝ}, c' ≤ capTot W.P → Steady W' lbar k lam Kb e →
      ∀ (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ), W'.VoteEq c' z a →
      (∀ t, z (at' t) 2 = if t < T then τ' else τ) →
      LifeLoss W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) W' c' z a j := by
  have hβ := S.base.reg.β_pos j
  have hβ1 := S.base.β_lt_one j
  have hK0 := S.base.reg.K0_pos
  have T' := S.tech hτ'
  have hv := div_pos (S.top_pos hK0) hK0
  have h01 : W.P.K0 ≤ K1 := by
    by_contra hlt
    push Not at hlt
    have g1 := T'.falls hK1 hlt
    have g2 : retAt W lam τ W.P.K0 < retAt W lam τ' W.P.K0 := by
      unfold retAt
      have := mul_pos (mul_pos (sub_pos.2 hττ) hlam) hv
      linarith
    have := mul_lt_mul_of_pos_left (g2.trans g1) hβ
    linarith
  set cf : ℝ := lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) with hcfd
  have hcf : 0 ≤ cf := mul_nonneg (mul_nonneg hlam.le (sub_nonneg.2 hθ)) hv.le
  set D : ℝ := W.ℓ j * (dw + cf * (K1 - W.P.K0)) with hDd
  have hD : 0 ≤ D := mul_nonneg (S.works j).le (add_nonneg hdw0 (mul_nonneg hcf (sub_nonneg.2 h01)))
  set cpay : ℝ := (W.prod.ω - (1 - τ') * lam) * (W.prod.top K1 / K1) with hcpayd
  have hcpay : 0 ≤ cpay :=
    mul_nonneg (S.covers hτ').2.le (div_pos (S.top_pos hK1) hK1).le
  set ce : ℝ := W.ℓ j * (cpay + cf) with hced
  have hce : 0 ≤ ce := mul_nonneg (S.works j).le (add_nonneg hcpay hcf)
  -- choose `δ` small from the strict margin
  have hlimδ : Tendsto (fun δ : ℝ => (D + ce * δ) * W.P.β j) (𝓝 0) (𝓝 (D * W.P.β j)) := by
    have h1 : Tendsto (fun δ : ℝ => D + ce * δ) (𝓝 0) (𝓝 D) := by
      simpa using tendsto_const_nhds.add (tendsto_id.const_mul ce)
    simpa using h1.mul tendsto_const_nhds
  have hevδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (D + ce * δ) * W.P.β j
      < (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j) :=
    (hlimδ.eventually (gt_mem_nhds hmargin)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδsmall, hδpos⟩ := (hevδ.and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := hδpos
  -- the uniform floor data and the window
  obtain ⟨lmin, hlmin, hlmin_le⟩ := exists_pos_le_all univ W.ℓ S.works
  have hlmin_le' : ∀ i, lmin ≤ W.ℓ i := fun i => hlmin_le i (mem_univ i)
  set σ := W.σ j with hσd
  set β := W.P.β j with hβd
  have hσpos : 0 < σ := by linarith [S.base.σ_gt_one j]
  have hq0 : 0 < β * retAt W lam τ' (K1 + δ) :=
    mul_pos hβ ((S.tech hτ').ret_pos (by linarith))
  have hq1 : β * retAt W lam τ' (K1 + δ) < 1 := by
    have hv2 := mul_lt_mul_of_pos_left ((S.tech hτ').falls hK1 (by linarith : K1 < K1 + δ)) hβ
    linarith
  set θ : ℝ := (β * retAt W lam τ' (K1 + δ)) ^ (1 / σ) with hθd
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hq0 _
  have hθ1 : θ < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
  have hfl : 0 < lmin * payAt W lam τ' W.P.K0 * (1 - β) ^ (1 / (σ - 1)) :=
    mul_pos (mul_pos hlmin ((S.tech hτ').wage_pos hK0))
      (Real.rpow_pos_of_pos (by linarith) _)
  have hlimW : Tendsto (fun Wd : ℕ => θ ^ Wd * resAt W lam Kb) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).mul_const (resAt W lam Kb)
  obtain ⟨Wd, hWd⟩ := (hlimW.eventually_lt_const hfl).exists
  -- the crude bound after the threshold, and `T0`
  have hKbpos : 0 < Kb := hK0.trans_le S.start
  set Dcrude : ℝ := W.ℓ j * (payAt W lam τ Kb + cf * Kb) with hDcruded
  have hDcrude : 0 ≤ Dcrude :=
    mul_nonneg (S.works j).le (add_nonneg ((S.tech hτ).wage_pos hKbpos).le
      (mul_nonneg hcf hKbpos.le))
  have hmargin2 : 0 < (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j)
      - (D + ce * δ) * W.P.β j := by linarith
  have hlimT : Tendsto (fun T : ℕ => Dcrude * W.P.β j ^ T) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).const_mul Dcrude
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (hlimT.eventually_lt_const hmargin2)
  refine ⟨δ, hδ, Wd, max (2 * Wd + 1) (T1 + 2 * Wd), le_max_left _ _, fun T hT W' _ hsame c' hc' S' z a h hs => ?_⟩
  have hTpos : 0 < T := by omega
  obtain ⟨hl, -, -, P, -⟩ := S'.seq_path_full (fun i => by rw [hsame.2.2.2.2]; exact S.σ i j)
    (fun i => by rw [hsame.2.1]; exact S.β i j) hc' h hs
  have hret : ∀ τ K, retAt W' lam τ K = retAt W lam τ K := fun τ K => retAt_same hsame
  have hpay : ∀ τ K, payAt W' lam τ K = payAt W lam τ K := fun τ K => payAt_same hsame
  simp only [hret, hpay, hsame.2.2.1] at P
  have hA := CoreAboveStays.above_stays S'.base S'.ok h hl (G := G) (classes_same hsame hC)
  set K : ℕ → ℝ := fun t => kN (W'.full c') plain z (at' t) with hKd
  have hseq : ∀ t, (if t < T then τ' else τ) = τ ∨ (if t < T then τ' else τ) = τ' := fun t => by
    by_cases ht : t < T <;> simp [ht]
  have hlow : ∀ t, W.P.K0 ≤ K t := fun t => by
    have hv2 := seq_barrier_below S (fun i => S.σ i j) (fun i => S.β i j) hβ hτ hτ' hK0 hK1 hrest
      hrest1 hc' hsame S' h hs hseq (min_le_left _ _) t
    rwa [min_eq_left h01] at hv2
  have hKb : ∀ t, K t ≤ Kb := fun t =>
    kN_le_of_vote S'.base S'.ok S'.rent_only S'.lasts S'.none S'.start S'.high S'.room hc' h (at' t)
  have hup : ∀ s, s + 2 * Wd ≤ T → K s ≤ K1 + δ := fun s hsW =>
    seq_barrier_above_window S (fun i => S.σ i j) (fun i => S.β i j) hβ hτ hτ' hττ.le hK0 hK1 h01 hδ
      hrest hrest1 h01 hlmin hlmin_le' hWd hc' hsame S' h hs hsW
  have hD' : 0 ≤ D + ce * δ := add_nonneg hD (mul_nonneg hce hδ.le)
  have hgD : (D + ce * δ) * W.P.β j + Dcrude * W.P.β j ^ (T - 2 * Wd)
      < (τ - τ') * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j) := by
    have h1 : Dcrude * W.P.β j ^ (T - 2 * Wd) ≤ Dcrude * W.P.β j ^ T1 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hβ.le hβ1.le (by omega)) hDcrude
    have h2 := hT1 T1 le_rfl
    linarith
  refine rest_or_two_date_window S hTpos (by omega) hτ hτ' h0 hc hrest hc' hsame S' h hs hD' hDcrude
    (fun t ht => ?_) (fun t ht => ?_) hgD
  · -- before the threshold: capital within `δ` of `K1`
    intro Kx x
    have hK : 0 < Kx := P.cap (t + 1)
    have hupK : Kx ≤ K1 + δ := hup (t + 1) (by omega)
    have hlowK : W.P.K0 ≤ Kx := hlow (t + 1)
    have hx0 : 0 ≤ x := div_nonneg (P.nonneg j (t + 1)) hK.le
    have hx1 : x < W.ℓ j := by
      have hv2 := (hA (at' (t + 1))).2 j hj
      rwa [hsame.2.2.1] at hv2
    have htop : W.prod.top Kx ≤ W.prod.top K1 + W.prod.top K1 / K1 * δ := by
      by_cases hcase : Kx ≤ K1
      · have v1 := S.base.mreg.top_mono hK hcase
        have v2 : 0 ≤ W.prod.top K1 / K1 * δ :=
          mul_nonneg (div_pos (S.top_pos hK1) hK1).le hδ.le
        linarith
      · have v1 := S.ratio_falls hK1 (lt_of_not_ge hcase)
        have v2 : W.prod.top Kx < W.prod.top K1 / K1 * Kx := by
          rwa [div_lt_iff₀ hK] at v1
        have v3 : W.prod.top K1 / K1 * Kx ≤ W.prod.top K1 / K1 * (K1 + δ) :=
          mul_le_mul_of_nonneg_left hupK (div_pos (S.top_pos hK1) hK1).le
        have v4 : W.prod.top K1 / K1 * (K1 + δ) = W.prod.top K1 + W.prod.top K1 / K1 * δ := by
          field_simp; ring
        linarith
    have hpaydiff : payAt W lam τ' Kx - payAt W lam τ W.P.K0 ≤ dw + cpay * δ := by
      have v1 : payAt W lam τ' Kx - payAt W lam τ' K1 ≤ cpay * δ := by
        show (W.prod.ω - (1 - τ') * lam) * W.prod.top Kx
            - (W.prod.ω - (1 - τ') * lam) * W.prod.top K1 ≤ cpay * δ
        have v2 := mul_le_mul_of_nonneg_left htop (S.covers hτ').2.le
        have v3 : cpay * δ = (W.prod.ω - (1 - τ') * lam) * (W.prod.top K1 / K1 * δ) := by
          rw [hcpayd]; ring
        rw [v3]
        linarith [mul_le_mul_of_nonneg_left (show W.prod.top Kx - W.prod.top K1
          ≤ W.prod.top K1 / K1 * δ by linarith) (S.covers hτ').2.le]
      linarith
    have g1 := mul_le_mul_of_nonneg_left hpaydiff (sub_pos.2 hx1).le
    have g2 : (W.ℓ j - x) * (dw + cpay * δ) ≤ W.ℓ j * (dw + cpay * δ) :=
      mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hdw0 (mul_nonneg hcpay hδ.le))
    have g3 : x * (cf * (Kx - W.P.K0)) ≤ W.ℓ j * (cf * (K1 + δ - W.P.K0)) := by
      refine mul_le_mul hx1.le ?_ ?_ (S.works j).le
      · exact mul_le_mul_of_nonneg_left (by linarith) hcf
      · exact mul_nonneg hcf (by linarith)
    have e1 : D + ce * δ = W.ℓ j * (dw + cpay * δ) + W.ℓ j * (cf * (K1 + δ - W.P.K0)) := by
      rw [hDd, hced]; ring
    rw [e1]
    have e2 : x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (Kx - W.P.K0))
        = x * (cf * (Kx - W.P.K0)) := by rw [hcfd]; ring
    rw [e2]
    linarith
  · -- from the threshold on: the crude uniform bound
    intro Kx x
    have hK : 0 < Kx := P.cap (t + 1)
    have hKbK : Kx ≤ Kb := hKb (t + 1)
    have hx0 : 0 ≤ x := div_nonneg (P.nonneg j (t + 1)) hK.le
    have hx1 : x < W.ℓ j := by
      have hv2 := (hA (at' (t + 1))).2 j hj
      rwa [hsame.2.2.1] at hv2
    have hτseq : (if t + 1 < T then τ' else τ) ≤ τ := by
      by_cases ht2 : t + 1 < T <;> simp [ht2, hττ.le]
    have g1 : payAt W lam (if t + 1 < T then τ' else τ) Kx - payAt W lam τ W.P.K0
        ≤ payAt W lam τ Kb :=
      le_trans (sub_le_self _ ((S.tech hτ).wage_pos hK0).le)
        ((S.payAt_le_of_τ_le hτseq hK).trans (S.payAt_mono hτ hK hKbK))
    have g2 : (W.ℓ j - x) * (payAt W lam (if t + 1 < T then τ' else τ) Kx - payAt W lam τ W.P.K0)
        ≤ W.ℓ j * payAt W lam τ Kb := by
      refine le_trans (mul_le_mul_of_nonneg_left g1 (sub_pos.2 hx1).le) ?_
      exact mul_le_mul_of_nonneg_right (by linarith) ((S.tech hτ).wage_pos hKbpos).le
    have g3 : x * (cf * (Kx - W.P.K0)) ≤ W.ℓ j * (cf * Kb) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hx0) ?_
      · exact mul_le_mul_of_nonneg_left (by linarith) hcf
      · exact mul_le_mul_of_nonneg_right hx1.le (mul_nonneg hcf hKbpos.le)
    have e2 : x * (lam * (τ - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (Kx - W.P.K0))
        = x * (cf * (Kx - W.P.K0)) := by rw [hcfd]; ring
    rw [e2]
    have e1 : Dcrude = W.ℓ j * payAt W lam τ Kb + W.ℓ j * (cf * Kb) := by
      rw [hDcruded]; ring
    linarith


/-- **No outcome is worse than itself (NEGATIVE).** -/
theorem LifeLoss_self_NEGATIVE {j : I} : ¬ LifeLoss W c z a W c z a j := by
  rintro ⟨η, hη, hev⟩
  obtain ⟨N, hN⟩ := hev.exists
  linarith

/-- **The second date cannot be the first, at the rest outcome (NEGATIVE, witness only).** Dropping `T ≥ 1` to `T = 0` makes the split the rest split at every date, and at the rest outcome itself nobody loses over their life against itself: this is `LifeLoss_self_NEGATIVE` at that outcome, nothing more. It does not show what happens in other outcomes at `T = 0`, and it is not a proof that small `T` fails in general; it only shows the far enough second date cannot be replaced by every `T` including `0` at the rest outcome. -/
theorem two_date_zero_NEGATIVE {τ : ℝ} {j : I} :
    ¬ LifeLoss W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) W c (still W.P.K0 (capTot W.P) τ) (fun j _ => W.x0 j * W.P.K0) j :=
  LifeLoss_self_NEGATIVE

/-- **The first date has the other sign above the work part (NEGATIVE, first date only).** With the levy moved toward work, `τ' < τ`, a household holding more than its part of the work gains at the first date at the prices of the rest, by `Steady.first_date` exactly. So the first-date cost in `rest_or_seq` and `rest_or_two_date` needs the claims part below the work part in that direction. No life gain is claimed. -/
theorem first_date_gain_NEGATIVE (S : Steady W lbar k lam Kb e) (hlam : 0 < lam) {τ τ' l x : ℝ} (hττ : τ' < τ) (hx : l < x) :
    0 < l * (payAt W lam τ' W.P.K0 - payAt W lam τ W.P.K0) + x * W.P.K0 * (retAt W lam τ' W.P.K0 - retAt W lam τ W.P.K0) := by
  have hK0 := S.base.reg.K0_pos
  rw [Steady.first_date hK0]
  have h1 : 0 < (τ - τ') * lam * W.prod.top W.P.K0 * (x - l) :=
    mul_pos (mul_pos (mul_pos (sub_pos.2 hττ) hlam) (S.top_pos hK0)) (sub_pos.2 hx)
  linarith

/-! ## The step bound at a rising split, and what a sunset outcome would need -/

/-- **The wage jump when the split rises (PROVED, exact).** At fixed capital, moving the split from `τ0` to `τ1` raises the pay for all the work by `(τ1 - τ0) * lam * top K`, and lowers the return on all capital by the same amount, since `resAt` does not depend on the split (`Steady.resAt_eq`). The jump is **PAID** by capital income at the same capital; no other receiver is named, and the levy taken itself has receiver **NOWHERE** in this account. -/
theorem payAt_jump {τ0 τ1 K : ℝ} :
    payAt W lam τ1 K - payAt W lam τ0 K = (τ1 - τ0) * lam * W.prod.top K := by
  unfold payAt; ring

/-- **The step bound is exactly a slack inequality (PROVED).** For capital rising from `Ka` to `Kb` while the split moves from `τ0` to `τ1`, the step bound `hstep` of `seq_barrier_above_of_step` at that one step holds if and only if the wage jump `(τ1 - τ0) * lam * top Kb` is at most the slack: the rise in the return on all capital at the old split. The jump is **PAID** by that slack or it is paid **NOWHERE**; nothing else in the accounts can pay it, because `resAt` does not depend on the split. This does not prove the upper barrier in the heads direction: it names the one inequality that barrier still needs at the sunset step. -/
theorem step_iff_slack (S : Steady W lbar k lam Kb e) {τ0 τ1 Ka Kb : ℝ}
    (hτ0 : τ0 ∈ Set.Icc W.tlo W.thi) (hKa : 0 < Ka) (hKb : 0 < Kb) (hK : Ka ≤ Kb) :
    max (payAt W lam τ1 Kb - payAt W lam τ0 Ka) 0 ≤ resAt W lam Kb - resAt W lam Ka
      ↔ (τ1 - τ0) * lam * W.prod.top Kb ≤ retAt W lam τ0 Kb * Kb - retAt W lam τ0 Ka * Ka := by
  have e_a := S.resAt_eq (τ := τ0) hKa
  have e_b := S.resAt_eq (τ := τ0) hKb
  have hj := payAt_jump (W := W) (lam := lam) (τ0 := τ0) (τ1 := τ1) (K := Kb)
  have hres : 0 ≤ resAt W lam Kb - resAt W lam Ka :=
    sub_nonneg.2 (S.resAt_mono hτ0 hKa hK)
  constructor
  · intro h
    have h1 := (le_max_left _ _).trans h
    linarith
  · intro h
    exact max_le (by linarith) hres

/-- **The step bound at a split that does not rise (PROVED).** This is the step proved inside `seq_barrier_above`, named on its own: if `τ1 ≤ τ0` the wage jump is not positive and the slack is not negative, so `step_iff_slack` gives the bound. The claims direction needs no `hstep` hypothesis for this reason. -/
theorem step_of_not_rise (S : Steady W lbar k lam Kb e) {τ0 τ1 Ka Kb : ℝ}
    (hτ0 : τ0 ∈ Set.Icc W.tlo W.thi) (hKa : 0 < Ka) (hKb : 0 < Kb) (hK : Ka ≤ Kb)
    (hτ : τ1 ≤ τ0) :
    max (payAt W lam τ1 Kb - payAt W lam τ0 Ka) 0 ≤ resAt W lam Kb - resAt W lam Ka := by
  refine (step_iff_slack S hτ0 hKa hKb hK).2 ?_
  obtain ⟨c1, -⟩ := S.covers hτ0
  have hlam := S.levy_in.1
  have hjump : (τ1 - τ0) * lam * W.prod.top Kb ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hτ) hlam)
      (S.top_pos hKb).le
  have hslack : 0 ≤ retAt W lam τ0 Kb * Kb - retAt W lam τ0 Ka * Ka := by
    rw [S.retAt_mul hKa, S.retAt_mul hKb]
    have g1 := mul_le_mul_of_nonneg_left (S.base.mreg.top_mono hKa hK) c1.le
    have g2 := mul_le_mul_of_nonneg_left hK (by linarith [S.base.δ_lt_one] : 0 ≤ 1 - W.P.δ)
    linarith
  linarith

/-- **The step bound fails at a rising split with flat capital (NEGATIVE, exact failing step).** If the split rises, `τ0 < τ1`, the levy is positive and capital does not move, the pay for all the work rises by `(τ1 - τ0) * lam * top K > 0` while all resources `resAt` do not rise at all, so the step bound `hstep` is false at that step as an inequality. This is not a counterexample to the upper barrier itself, and no outcome with flat capital above the higher rest is constructed: it shows `hstep` cannot be proved from the accounts alone at a rising step. It is not barrier sharpness. The window barrier `seq_barrier_above_window` never needs the sunset `hstep` slack (its `hwage` at `u = T - 1` is proved inside), so the heads barrier without `hstep` or `hwage` as hypotheses is proved there. -/
theorem step_fails_at_rise_NEGATIVE (S : Steady W lbar k lam Kb e) (hlam : 0 < lam)
    {τ0 τ1 K : ℝ} (hτ : τ0 < τ1) (hK : 0 < K) :
    ¬ max (payAt W lam τ1 K - payAt W lam τ0 K) 0 ≤ resAt W lam K - resAt W lam K := by
  have hj := payAt_jump (W := W) (lam := lam) (τ0 := τ0) (τ1 := τ1) (K := K)
  have hpos : 0 < (τ1 - τ0) * lam * W.prod.top K :=
    mul_pos (mul_pos (sub_pos.2 hτ) hlam) (S.top_pos hK)
  intro h
  have h1 := (le_max_left _ _).trans h
  linarith

/-- **For a sunset sequence, the step bound at every rising step is one
inequality at the sunset step (PROVED).** Along any positive capital sequence
`Ka` that does not fall at the steps considered, with the split `τ'` before
`T` and `τ` from `T` on, the step bound at every rising step, with no barrier
condition, is equivalent to the single slack inequality at the sunset step
`t + 1 = T`: the wage jump `(τ - τ') * lam * top (Ka T)` paid by the rise in
the return on all capital at the old split `τ'`. Every other step does not
rise and is `step_of_not_rise`. This left side is stronger than the barrier
hypothesis `hstep` in `foresight_below_two_date` and `heads_two_date`, which
is asked only at steps rising above the higher rest, so the equivalence is
not exactness for `hstep` as stated there. The wage jump is **PAID** by the
slack in aggregate capital income, and the levy taken at each date has no
named receiver in this account: the receiver is **NOWHERE** here.
`step_fails_at_rise_NEGATIVE` shows the accounts alone do not make the
payment at flat capital; it is not a counterexample to the barrier. The
window barrier `seq_barrier_above_window` never needs the sunset `hstep`
slack (its `hwage` at `u = T - 1` is proved inside), so the heads barrier
and town headline no longer need `hstep` or `hwage` as
hypotheses. -/
theorem sunset_step_iff (S : Steady W lbar k lam Kb e) {τ τ' : ℝ} {T : ℕ} {Ka : ℕ → ℝ}
    (hτ : τ ∈ Set.Icc W.tlo W.thi) (hτ' : τ' ∈ Set.Icc W.tlo W.thi)
    (hKa : ∀ t, 0 < Ka t) :
    (∀ t, Ka t ≤ Ka (t + 1) →
      max (payAt W lam (if t + 1 < T then τ' else τ) (Ka (t + 1))
        - payAt W lam (if t < T then τ' else τ) (Ka t)) 0
        ≤ resAt W lam (Ka (t + 1)) - resAt W lam (Ka t))
    ↔ ∀ t, t + 1 = T → Ka t ≤ Ka (t + 1) →
      (τ - τ') * lam * W.prod.top (Ka (t + 1))
        ≤ retAt W lam τ' (Ka (t + 1)) * Ka (t + 1) - retAt W lam τ' (Ka t) * Ka t := by
  constructor
  · intro h t ht hK
    have h1 := h t hK
    rw [ite_eq_right (by omega : ¬ t + 1 < T), ite_eq_left (by omega : t < T)] at h1
    exact (step_iff_slack S hτ' (hKa t) (hKa (t + 1)) hK).1 h1
  · intro h t hK
    by_cases h1 : t + 1 < T
    · rw [ite_eq_left h1, ite_eq_left (by omega : t < T)]
      exact step_of_not_rise S hτ' (hKa t) (hKa (t + 1)) hK le_rfl
    · by_cases h2 : t < T
      · have ht : t + 1 = T := by omega
        rw [ite_eq_right h1, ite_eq_left h2]
        exact (step_iff_slack S hτ' (hKa t) (hKa (t + 1)) hK).2 (h t ht hK)
      · rw [ite_eq_right h1, ite_eq_right h2]
        exact step_of_not_rise S hτ (hKa t) (hKa (t + 1)) hK le_rfl

/-- **A charter sunset outcome (formalisation).** Some outcome of the charter
sunset setting `sunset W r τ' τ T`, whose ballot is pinned by the charter to
`τ'` before `T` and to `τ` from `T` on, with its split sequence as named. The
split is **PAID** by the charter clause and is **NOWHERE** the voters' choice
at `T`; whether voters would keep the clause, amend it, or rebase the rule
remains **OPEN**, so this is **PARTIAL** as a game. The capital and claims at
`T` are this one outcome's own, identified once through `kN` and `xN`, with
no splice and no terminal double count. -/
def SunsetOutcome (W : VInf Unit I κ J) (r : VotingRulesOnMenu.VotingRule I)
    (τ' τ : ℝ) (T : ℕ) (hτ' : τ' ∈ Set.Icc W.tlo W.thi) (hτ : τ ∈ Set.Icc W.tlo W.thi)
    (hq : 1 / 2 ≤ r.quota) (hc : ∀ j, Continuous fun x => r.weights x j) : Prop :=
  ∃ (c' : ℝ) (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ),
    c' ≤ capTot W.P ∧ (sunset W r τ' τ T hτ' hτ hq hc).VoteEq c' z a
      ∧ ∀ t, z (at' t) 2 = if t < T then τ' else τ

/-- **A charter sunset outcome exists (PROVED; PARTIAL as a game).** In the
charter sunset setting an outcome exists by `path_exists`, which rests on
`vote_equilibrium_no_last_date`, `floor_low` and `links_of_vote`, and its
split is the sunset sequence because the ballot at each node is the single
split the charter names, read off `split_mem`, not assumed. The split is
**PAID** by the charter clause and is **NOWHERE** the voters' choice at `T`:
no second vote on the rule, no amendment and no rebasing is claimed, and
those remain **OPEN**. The capital and claims at `T` are the outcome's own,
identified once, not spliced from two outcomes and not counted twice. The
levy taken at each date has no named receiver in this account: the receiver
is **NOWHERE** here. -/
theorem sunsetOutcome_exists [W.PlainButBallot] (S : Steady W lbar k lam Kb e)
    {r : VotingRulesOnMenu.VotingRule I} {τ' τ : ℝ} {T : ℕ}
    (hτ' : τ' ∈ Set.Icc W.tlo W.thi) (hτ : τ ∈ Set.Icc W.tlo W.thi)
    (hq : 1 / 2 ≤ r.quota) (hc : ∀ j, Continuous fun x => r.weights x j) :
    SunsetOutcome W r τ' τ T hτ' hτ hq hc := by
  obtain ⟨c', z, a, hc', h⟩ := path_exists (S.sunset r τ' τ T hτ' hτ hq hc)
  refine ⟨c', z, a, hc', h, fun t => ?_⟩
  have hmem := h.split_mem (at' t)
  obtain ⟨h1, h2⟩ := hmem
  have e1 : (sunset W r τ' τ T hτ' hτ hq hc).lo (at' t) = if t < T then τ' else τ := rfl
  have e2 : (sunset W r τ' τ T hτ' hτ hq hc).hi (at' t) = if t < T then τ' else τ := rfl
  rw [e1] at h1
  rw [e2] at h2
  linarith

/-- **A pinned ballot pins the split (PROVED).** In the setting with ballot from `τ0` to `τ0`, every outcome has split `τ0` at every date. -/
theorem pinned_split {r : VotingRulesOnMenu.VotingRule I} {τ0 c' : ℝ}
    {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}
    (h : (other W r τ0 τ0).VoteEq c' z a) (t : ℕ) : z (at' t) 2 = τ0 := by
  have hmem : z (at' t) 2 ∈ Set.Icc (other W r τ0 τ0).tlo (other W r τ0 τ0).thi :=
    ((other W r τ0 τ0).full c').wide (n := at' t) (h.split_mem (at' t))
  obtain ⟨h1, h2⟩ := hmem
  have e1 : (other W r τ0 τ0).tlo = τ0 := rfl
  have e2 : (other W r τ0 τ0).thi = τ0 := rfl
  rw [e1] at h1
  rw [e2] at h2
  linarith

/-- **No sunset sequence in a constant pinned ballot (NEGATIVE, exact
one-drop).** If `τ' ≠ τ` and `0 < T`, no outcome in the setting whose ballot
is pinned at `τ'` at every node has the sunset sequence: the split at `T`
would have to be both. This drops exactly the node-varying ballot of the
charter clause, keeping the same economy, rule and sequence, and shows a
constant pinned ballot cannot force a sunset. A wide ballot containing both
splits does not by itself prove the voters choose them in that order, and a
second vote rebasing the ballot or the rule at `T` remains **OPEN**. -/
theorem sunsetOutcome_pinned_NEGATIVE {r : VotingRulesOnMenu.VotingRule I}
    {τ' τ c' : ℝ} {T : ℕ} {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}
    (hττ : τ' ≠ τ) (_hT : 0 < T)
    (h : (other W r τ' τ').VoteEq c' z a)
    (hs : ∀ t, z (at' t) 2 = if t < T then τ' else τ) : False := by
  have h1 := pinned_split h T
  have h2 := hs T
  rw [ite_eq_right (by omega : ¬ T < T)] at h2
  exact hττ (h1.symm.trans h2)

/-- **A sunset sequence in one fixed ballot needs both splits on it (PROVED,
necessary condition only).** If an outcome in the setting with ballot from
`lo` to `hi` has the sunset sequence with `0 < T`, then both `τ'` and `τ`
lie on that ballot. This is only a necessary condition: it does not prove
the voters choose the sunset order in a wide ballot. The charter clause
above forces the order by a node-varying singleton ballot instead, at the
price that the split is the charter's, not the voters' choice; a second vote
on the rule and amendment remain **OPEN**. -/
theorem sunsetOutcome_ballot {r : VotingRulesOnMenu.VotingRule I}
    {lo hi τ' τ c' : ℝ} {T : ℕ} {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}
    (hT : 0 < T) (h : (other W r lo hi).VoteEq c' z a)
    (hs : ∀ t, z (at' t) 2 = if t < T then τ' else τ) :
    τ' ∈ Set.Icc lo hi ∧ τ ∈ Set.Icc lo hi := by
  have hmem : ∀ t, z (at' t) 2 ∈ Set.Icc lo hi := fun t => by
    have hm : z (at' t) 2 ∈ Set.Icc (other W r lo hi).tlo (other W r lo hi).thi :=
      ((other W r lo hi).full c').wide (n := at' t) (h.split_mem (at' t))
    have e1 : (other W r lo hi).tlo = lo := rfl
    have e2 : (other W r lo hi).thi = hi := rfl
    rwa [e1, e2] at hm
  constructor
  · have h0 := hmem 0
    rw [hs 0, ite_eq_left hT] at h0
    exact h0
  · have hT' := hmem T
    rw [hs T, ite_eq_right (by omega : ¬ T < T)] at hT'
    exact hT'

/- The earlier `RebasedAt` definition, two unrelated outcomes on the two
sides of `T` with no identification of capital or claims at `T` and no voter
choice connecting them, was hollow and is deleted, superseded for existence
by the charter sunset clause `sunset` and `sunsetOutcome_exists`, a single
outcome whose capital and claims at `T` are identified once. Rebasing by a
second vote at `T`, amendment of the clause, and voters choosing the sunset
remain **OPEN**; no theorem about them is claimed here. -/

end Economy

/-! ## Two towns with a small levy -/

section Towns

open CompleteLoopLongShareWorkers CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopVoteMarket CoreFirstCharter CompleteLoopOneOutcome CompleteLoopOutcomes CoreLockCost

/-- The town of `CoreBothKeep`, with any levy `lam`. -/
noncomputable def smallW (r : VotingRulesOnMenu.VotingRule (Fin 3)) (K q lam : ℝ) : VInf Unit (Fin 3) (Fin 1) (Fin 1) := { townW r K q with lam := fun _ => lam }

instance (r : VotingRulesOnMenu.VotingRule (Fin 3)) (K q lam : ℝ) : (smallW r K q lam).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A level of capital that nobody can pass. -/
theorem town_top (K : ℝ) : ∃ Kb, 0 < Kb ∧ K ≤ Kb ∧ outY (townP 1 1) Kb ≤ 2 / 25 * Kb := by
  have h0 := townP_regular one_pos one_pos
  obtain ⟨Kb, h1, h2⟩ := (((fixedL_top h0 (by norm_num [townP, threeP, scarceP, ordP])).inf.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 2 / 25))).and
    (eventually_ge_atTop (max K 1))).exists
  have h3 : 0 < Kb := one_pos.trans_le ((le_max_right _ _).trans h2)
  exact ⟨Kb, h3, (le_max_left _ _).trans h2, (div_le_iff₀ h3).1 h1⟩

theorem small_steady {r : VotingRulesOnMenu.VotingRule (Fin 3)} {K lam Kb : ℝ} (hr : 1 / 2 ≤ r.quota) (hc : ∀ j, Continuous fun x => r.weights x j)
    (hK : 0 < K) (hKb : K ≤ Kb) (htop : outY (townP 1 1) Kb ≤ 2 / 25 * Kb) (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) :
    Steady (smallW r K (computeAt (townP 1 1) Kb) lam) (1 / 50) 0 lam Kb (62 / 95) := by
  have hq : 0 < computeAt (townP 1 1) Kb := computeAt_pos (townP_regular one_pos one_pos) (hK.trans_le hKb)
  set q := computeAt (townP 1 1) Kb with hqd
  have hP := townP_regular hK hq
  have hag : (townP K q).α + (townP K q).γ < 1 := by norm_num [townP, threeP, scarceP, ordP]
  have hθ : 1 - CompleteLoopJoins.theta (townP K q) = 62 / 95 := by unfold CompleteLoopJoins.theta; norm_num [townP, threeP, scarceP, ordP]
  exact
    { base := townW_base hK hq hr hc
      ok :=
        { lam_nonneg := fun _ => h0.le
          lam_le := fun _ => by show lam ≤ 1 / 50; linarith
          open_or := fun _ => Or.inr rfl
          rows := fun n => by rw [row_eq]; simp [smallW, townW]
          pr_pos := fun _ => one_pos
          pr_root := fun _ => rfl
          pr_sum := fun _ => by show ∑ _s : Unit, (1 : ℝ) = 1; simp }
      opened := fun _ => rfl
      levy := fun _ => rfl
      lasts := rfl
      rent_only := rfl
      none := fun C => CompleteLoopGroupExit.nothing_without_capital hP C
      start := hKb
      high := by
        have e : (townP K q).δ = 2 / 25 := by norm_num [townP, threeP, scarceP, ordP]
        show outY (townP 1 1) Kb ≤ (townP K q).δ * Kb
        rw [e]; exact htop
      room := by
        show computeAt (townP 1 1) Kb ≤ ∑ _j : Fin 1, q
        simp [hqd]
      works := fun j => by show 0 < (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j; fin_cases j <;> norm_num
      β := fun _ _ => rfl
      σ := fun _ _ => rfl
      top := fixedL_top hP hag
      tangent := tangent_fixedL hP hag
      e_pos := by norm_num
      falls := by rw [← hθ]; exact fixedL_falls hP hag }

theorem small_classes (r : VotingRulesOnMenu.VotingRule (Fin 3)) (K q lam : ℝ) : CoreAboveStays.Classes (smallW r K q lam).toVData {0} where
  works := fun j => by show 0 < (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j; fin_cases j <;> norm_num
  β := fun _ _ => rfl
  σ := fun _ _ => rfl
  inside := fun i j h => by
    show (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) i * (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j = (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j * (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) i
    fin_cases i <;> fin_cases j <;> simp_all
  apart := fun i hi j hj => by
    show (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j * (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) i < (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) i * (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  some_in := ⟨0, by simp⟩
  some_out := ⟨1, by simp⟩

/-- **The two rests of the town, close together when the levy is small.** `K` is the rest with the levy on claims, and `K'` the rest with the levy on work. -/
theorem small_levels {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) : ∃ K K' : ℝ, 0 < K ∧ 0 < K' ∧ outY (townP 1 1) K = 73 / 600 / (33 / 100 - lam) * K ∧ outY (townP 1 1) K' = 73 / 198 * K' ∧
    K' ≤ (1 + lam / (33 / 100 - lam)) ^ 2 * K ∧ outY (townP 1 1) K' ≤ (1 + 33 / 62 * (lam / (33 / 100 - lam))) * outY (townP 1 1) K ∧
    62 / 100 * outY (townP 1 1) K ≤ (62 / 100 - lam) * outY (townP 1 1) K' := by
  have hd : 0 < 33 / 100 - lam := by linarith
  have hd1 : 33 / 100 - lam ≠ 0 := hd.ne'
  have hd2 : 33 - 100 * lam ≠ 0 := by intro h; linarith
  have hd3 : 33 - lam * 100 ≠ 0 := by intro h; linarith
  have hv : 0 < 73 / 600 / (33 / 100 - lam) := by positivity
  have hv' : (0 : ℝ) < 73 / 198 := by norm_num
  have hs : 0 < lam / (33 / 100 - lam) := by positivity
  obtain ⟨K, q, u1, u2, u3, u4⟩ := town_level hv
  obtain ⟨K', q', w1, w2, w3, w4⟩ := town_level hv'
  have H := town_level_rest u1 u3 u4
  have H' := town_level_rest w1 w3 w4
  have e : ∀ {v K}, RestAt (CompleteLoopJoins.Atil (townP 1 1)) (33 / 100 / (1 - 1 / 20)) v K (v * K) → outY (townP 1 1) K = v * K := fun {v K} H => by
    have e0 : CompleteLoopJoins.theta (townP 1 1) = 33 / 100 / (1 - 1 / 20) := by unfold CompleteLoopJoins.theta; norm_num [townP, threeP, scarceP, ordP]
    rw [CompleteLoopJoins.outY_power (townP_regular one_pos one_pos) H.capital, e0]; exact H.makes.symm
  obtain ⟨r1, r2⟩ := rests_apart (h := 1 + lam / (33 / 100 - lam)) (by norm_num) hv hv' H H' (by field_simp; ring)
  refine ⟨K, K', u1, w1, e H, e H', ?_, ?_, ?_⟩
  · rw [r1]
    refine mul_le_mul_of_nonneg_right ?_ u1.le
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · rw [e H, e H', r2]
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos hv u1).le
    rw [show (33 / 100 / (1 - 1 / 20) / (1 - 33 / 100 / (1 - 1 / 20)) : ℝ) = 33 / 62 by norm_num]
    exact rpow_one_add_le_one_add_mul_self (by linarith) (by norm_num) (by norm_num)
  · have := rest_shifts_all (α := 33 / 100) (γ := 1 / 20) (ω := 62 / 100) (ρ := 0) (l := 1) (by norm_num) (by norm_num) (by norm_num) h0 (by linarith) hv' hv H' H (by field_simp; ring) one_pos
    unfold restMeal at this
    rw [e H, e H']
    linarith

/-- The town that votes by heads, against every path with the whole levy on work from the first date on, whatever ballot and voting rule bring it there. -/
theorem heads_path {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) : ∃ K q Kb : ℝ, 0 < K ∧ 0 < q ∧
    let W := smallW (headsRule (Fin 3)) K q lam
    let z := still K q 1
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    Steady W (1 / 50) 0 lam Kb (62 / 95) ∧ capTot W.P = q ∧ W.VoteEq q z a ∧
      ∀ r lo hi, Steady (other W r lo hi) (1 / 50) 0 lam Kb (62 / 95) → ∀ c' ≤ q, ∀ z' a', (other W r lo hi).VoteEq c' z' a' → (∀ n, z' n 2 = 0) → (∀ j, j ≠ 0 → LifeLoss W q z a (other W r lo hi) c' z' a' j) ∧ LifeGain W q z a (other W r lo hi) c' z' a' 0 ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota (@Finset.filter _ (fun j => LifeGain W q z a (other W r lo hi) c' z' a' j) (Classical.decPred _) univ) := by
  classical
  obtain ⟨K, K', u1, w1, u2, w2, l1, l2, l3⟩ := small_levels h0 h1
  obtain ⟨Kb, -, b1, b2⟩ := town_top K
  have S := small_steady (r := headsRule (Fin 3)) le_rfl (fun _ => continuous_const) u1 b1 b2 h0 h1
  have hq : 0 < computeAt (townP 1 1) Kb := computeAt_pos (townP_regular one_pos one_pos) (u1.trans_le b1)
  refine ⟨K, computeAt (townP 1 1) Kb, Kb, u1, hq, ?_⟩
  set q := computeAt (townP 1 1) Kb with hqd
  intro W z a
  have hcq : capTot W.P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : W.prod.α = 33 / 100 := by show scarceP.α = _; norm_num [scarceP, ordP]
  have eω : W.prod.ω = 62 / 100 := by show 1 - scarceP.α - scarceP.γ = _; norm_num [scarceP, ordP]
  have eδ : W.P.δ = 2 / 25 := by show scarceP.δ = _; norm_num [scarceP, ordP]
  have eβ : ∀ j, W.P.β j = 24 / 25 := fun _ => rfl
  have t0 : W.prod.top K = 73 / 600 / (33 / 100 - lam) * K := u2
  have t1 : W.prod.top K' = 73 / 198 * K' := w2
  have hd : 0 < 33 / 100 - lam := by linarith
  have hd1 : 33 / 100 - lam ≠ 0 := hd.ne'
  have hd2 : 33 - 100 * lam ≠ 0 := by intro h; linarith
  have hd3 : 33 - lam * 100 ≠ 0 := by intro h; linarith
  have hr0 : ∀ j, W.P.β j * retAt W lam 1 W.P.K0 = 1 := fun j => by
    show 24 / 25 * ((W.prod.α - 1 * lam) * (W.prod.top K / K) + (1 - W.P.δ)) = 1
    rw [t0, eα, eδ, mul_div_assoc, div_self u1.ne']; field_simp; ring
  have hr1 : ∀ j, W.P.β j * retAt W lam 0 K' = 1 := fun j => by
    show 24 / 25 * ((W.prod.α - 0 * lam) * (W.prod.top K' / K') + (1 - W.P.δ)) = 1
    rw [t1, eα, eδ, mul_div_assoc, div_self w1.ne']; norm_num
  have h := division_lasts_at (W := W) (c := q) S.base S.ok S.opened (l := lam) S.levy S.lasts (S.base.mreg.D_mono u1 b1 |>.trans S.room) hcq.ge (τ := 1) ⟨zero_le_one, le_rfl⟩ heads_unmoved fun j => by
    rw [show W.prod.Y (capTot W.P) W.P.K0 = W.prod.top K from S.full u1 ((S.base.mreg.D_mono u1 b1).trans S.room), mul_div_assoc]; exact hr0 j
  have hv := h.1
  have h00 : (0 : ℝ) ∈ Set.Icc W.tlo W.thi := ⟨le_rfl, zero_le_one⟩
  rw [hcq] at hv
  refine ⟨S, hcq, hv, fun r lo hi S' c' hc' z' a' h' hs => ?_⟩
  have lose : ∀ j, j ≠ 0 → LifeLoss W q z a (other W r lo hi) c' z' a' j := fun j hj => by
    have key := foresight_below S h0 (small_classes _ K q lam) (τ := 1) (τ' := 0) (K1 := K') (dw := lam * (lam / (33 / 100 - lam)) * W.prod.top K) h00 one_pos
      (by rw [eα, eω]; norm_num) (by rw [hcq]; exact hv) hcq.ge (j := j) (by simpa using hj) (hr0 j) w1 (hr1 j) (by rw [t0]; positivity) (by
        show (W.prod.ω - (1 - 0) * lam) * W.prod.top K' - (W.prod.ω - (1 - 1) * lam) * W.prod.top K ≤ _
        rw [eω]
        have g1 := mul_le_mul_of_nonneg_left (show W.prod.top K' ≤ (1 + 33 / 62 * (lam / (33 / 100 - lam))) * W.prod.top K from l2) (by linarith : 0 ≤ 62 / 100 - lam)
        have g2 : 0 < W.prod.top K := S.top_pos u1
        have g3 : (62 / 100 - lam) * (1 + 33 / 62 * (lam / (33 / 100 - lam))) - 62 / 100 ≤ lam * (lam / (33 / 100 - lam)) := by
          have g4 : 33 / 100 * (lam / (33 / 100 - lam)) - lam = lam * (lam / (33 / 100 - lam)) := by field_simp; ring
          have g5 : 0 ≤ lam * (lam / (33 / 100 - lam)) := by positivity
          linarith
        have := mul_le_mul_of_nonneg_right g3 g2.le
        linarith) (by
        have x1 : W.ℓ j = 1 / 4 := by
          show (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j = _
          fin_cases j <;> simp_all
        have x2 : W.x0 j = 3 / 20 := by
          show (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j = _
          fin_cases j <;> simp_all
        rw [x1, x2, eα, eω]
        show 1 / 4 * (lam * (lam / (33 / 100 - lam)) * W.prod.top K + lam * (1 - 33 / 100 / (33 / 100 + 62 / 100)) * (W.prod.top K / K) * (K' - K)) * (24 / 25)
          < (1 - 0) * lam * W.prod.top K * (1 / 4 - 3 / 20) * (1 - 24 / 25)
        have g2 : 0 < W.prod.top K := S.top_pos u1
        have g3 : W.prod.top K / K * (K' - K) ≤ W.prod.top K * ((1 + lam / (33 / 100 - lam)) ^ 2 - 1) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ u1, mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) g2.le
        have g4 : lam / (33 / 100 - lam) ≤ 1 / 164 := by rw [div_le_iff₀ hd]; linarith
        have g5 : 0 < lam / (33 / 100 - lam) := by positivity
        set s := lam / (33 / 100 - lam)
        have g6 : (1 + s) ^ 2 - 1 ≤ 1 / 81 := by nlinarith
        have g7 := mul_le_mul_of_nonneg_left (g3.trans (mul_le_mul_of_nonneg_left g6 g2.le)) h0.le
        have g8 := mul_le_mul_of_nonneg_left g4 (mul_pos h0 g2).le
        have g9 := mul_pos h0 g2
        have e1 : lam * (1 - 33 / 100 / (33 / 100 + 62 / 100)) * (W.prod.top K / K) * (K' - K) = 62 / 95 * (lam * (W.prod.top K / K * (K' - K))) := by ring
        rw [e1]
        linarith) (hc'.trans hcq.ge) S' h' hs
    rw [hcq] at key
    exact key
  have gain : LifeGain W q z a (other W r lo hi) c' z' a' 0 := by
    have hle : K ≤ K' := by
      have T := S.tech h00
      by_contra hlt
      push Not at hlt
      have v1 := T.falls w1 hlt
      have v2 : retAt W lam 1 K < retAt W lam 0 K := by
        unfold retAt
        have := mul_pos h0 (div_pos (S.top_pos u1) u1)
        linarith
      have v3 : W.P.β 0 * retAt W lam 1 K = 1 := hr0 0
      have v4 := hr1 0
      have v5 := mul_lt_mul_of_pos_left (v2.trans v1) (S.base.reg.β_pos 0)
      linarith
    have key := foresight_gains S h0 (τ := 1) (τ' := 0) (K1 := K') (j := 0) h00 one_pos (by rw [hcq]; exact hv) hcq.ge
      (by show (1 / 2 : ℝ) < 7 / 10; norm_num) (hr0 0) w1 hle (hr1 0) (by
        show (W.prod.ω - (1 - 1) * lam) * W.prod.top K ≤ (W.prod.ω - (1 - 0) * lam) * W.prod.top K'
        rw [eω, sub_self, zero_mul, sub_zero, sub_zero, one_mul]; exact l3) (by
        have x1 : W.ℓ 0 = 1 / 2 := rfl
        have x2 : W.x0 0 = 7 / 10 := rfl
        have x3 : W.P.K0 = K := rfl
        rw [x1, x2, x3, eα, eω, show 7 / 10 * K * (33 / 100 - 0 * lam) / K' * (62 / 100) = 7 / 10 * K * (33 / 100) * (62 / 100) / K' by ring, le_div_iff₀ w1]
        have g4 : lam / (33 / 100 - lam) ≤ 1 / 164 := by rw [div_le_iff₀ hd]; linarith
        have g5 : 0 < lam / (33 / 100 - lam) := by positivity
        have g6 : (1 + lam / (33 / 100 - lam)) ^ 2 ≤ 82 / 81 := by nlinarith
        have g7 := l1.trans (mul_le_mul_of_nonneg_right g6 u1.le)
        have g8 := mul_pos h0 w1
        linarith) (hc'.trans hcq.ge) S' h' hs
    rw [hcq] at key
    exact key
  refine ⟨lose, gain, fun hdec => heads_unmoved 0 ⟨le_rfl, zero_le_one⟩ (VotingPower.decisive_mono (fun _ => zero_le_one) (fun j hj => ?_) hdec)⟩
  have hj' := (mem_filter.1 hj).2
  have : j = 0 := by
    by_contra hne
    exact (lose j hne).no_gain hj'
  rw [this]
  simp; norm_num

/-- **The majority of the town that votes by heads keeps its levy with open eyes (PROVED).** Any levy up to 0.2% of output. The town rests with the levy on claims. The motion moves the whole levy to work for good. Everybody foresees the path of capital, wages and
returns, in any equilibrium with that split. Then both small owners lose over their lives. The first household gains. So those who gain cannot carry the motion. Such an equilibrium exists. -/
theorem foresight_keeps_heads {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) : ∃ K q : ℝ, 0 < K ∧ 0 < q ∧
    let W := smallW (headsRule (Fin 3)) K q lam
    let z := still K q 1
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    VoteBase W.toVData (1 / 50) ∧ W.VoteEq q z a ∧ (∃ c' z' a', c' ≤ q ∧ (hold1 W 0).VoteEq c' z' a') ∧
      ∀ c' ≤ q, ∀ z' a', (hold1 W 0).VoteEq c' z' a' → (∀ j, j ≠ 0 → LifeLoss W q z a (hold1 W 0) c' z' a' j) ∧ LifeGain W q z a (hold1 W 0) c' z' a' 0 ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota (@Finset.filter _ (fun j => LifeGain W q z a (hold1 W 0) c' z' a' j) (Classical.decPred _) univ) := by
  obtain ⟨K, q, Kb, hK, hq, S, hcq, hv, hall⟩ := heads_path h0 h1
  have S' := S.held (τ := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨c', z', a', v1, v2⟩ := path_exists S'
  exact ⟨K, q, hK, hq, S.base, hv, ⟨c', z', a', v1.trans hcq.le, v2⟩, fun c' hc' z' a' h' =>
    hall _ _ _ S' c' hc' z' a' h' fun n => le_antisymm (h'.split_mem n).2 (h'.split_mem n).1⟩

/-- **A motion to change the voting rule itself fails in the town that votes by heads (PROVED).** Any levy up to 0.2% of output. The motion is to vote by claims from the first date on. In every outcome under that rule the first household holds more than half of all claims
at every date, and each vote puts the levy on work. The two small owners, who are the majority today, foresee this. Both lose over their lives. -/
theorem foresight_keeps_heads_rule {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) : ∃ K q : ℝ, 0 < K ∧ 0 < q ∧
    let W := smallW (headsRule (Fin 3)) K q lam
    let z := still K q 1
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    VoteBase W.toVData (1 / 50) ∧ W.VoteEq q z a ∧ (∃ c' z' a', c' ≤ q ∧ (CoreFirstCharter.charter W VotingRulesOnMenu.majorityRule).VoteEq c' z' a') ∧
      ∀ c' ≤ q, ∀ z' a', (CoreFirstCharter.charter W VotingRulesOnMenu.majorityRule).VoteEq c' z' a' → (∀ n, z' n 2 = 0) ∧ (∀ j, j ≠ 0 → LifeLoss W q z a (CoreFirstCharter.charter W VotingRulesOnMenu.majorityRule) c' z' a' j) ∧ LifeGain W q z a (CoreFirstCharter.charter W VotingRulesOnMenu.majorityRule) c' z' a' 0 ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota (@Finset.filter _ (fun j => LifeGain W q z a (CoreFirstCharter.charter W VotingRulesOnMenu.majorityRule) c' z' a' j) (Classical.decPred _) univ) := by
  obtain ⟨K, q, Kb, hK, hq, S, hcq, hv, hall⟩ := heads_path h0 h1
  have S' := S.charter (r := VotingRulesOnMenu.majorityRule) le_rfl (fun j => continuous_apply j)
  obtain ⟨c', z', a', v1, v2⟩ := path_exists S'
  refine ⟨K, q, hK, hq, S.base, hv, ⟨c', z', a', v1.trans hcq.le, v2⟩, fun c' hc' z' a' h' => ?_⟩
  have hl := S'.links (hc'.trans hcq.ge) h'
  have H := small_classes (headsRule (Fin 3)) K q lam
  have hC : CoreAboveStays.Classes (CoreFirstCharter.charter (smallW (headsRule (Fin 3)) K q lam) VotingRulesOnMenu.majorityRule).toVData {0} := ⟨H.works, H.β, H.σ, H.inside, H.apart, H.some_in, H.some_out⟩
  have hs : ∀ n, z' n 2 = 0 := fun n => (CoreAboveStays.claims_vote S'.base S'.ok h' hl hC rfl (by rw [sum_singleton]; exact le_rfl) n).2 h0
  exact ⟨hs, hall _ _ _ S' c' hc' z' a' h' hs⟩

/-- The town that votes by claims, against every path with the whole levy on claims from the first date on, whatever ballot and voting rule bring it there. -/
theorem claims_path {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) : ∃ K q Kb : ℝ, 0 < K ∧ 0 < q ∧
    let W := smallW VotingRulesOnMenu.majorityRule K q lam
    let z := still K q 0
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    Steady W (1 / 50) 0 lam Kb (62 / 95) ∧ capTot W.P = q ∧ W.VoteEq q z a ∧
      ∀ r lo hi, Steady (other W r lo hi) (1 / 50) 0 lam Kb (62 / 95) → ∀ c' ≤ q, ∀ z' a', (other W r lo hi).VoteEq c' z' a' → (∀ n, z' n 2 = 1) → LifeLoss W q z a (other W r lo hi) c' z' a' 0 ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota (@Finset.filter _ (fun j => LifeGain W q z a (other W r lo hi) c' z' a' j) (Classical.decPred _) univ) := by
  classical
  obtain ⟨K', K, w1, u1, w2, u2, l1, l2, -⟩ := small_levels h0 h1
  obtain ⟨Kb, -, b1, b2⟩ := town_top K
  have S := small_steady (r := VotingRulesOnMenu.majorityRule) le_rfl (fun j => continuous_apply j) u1 b1 b2 h0 h1
  have hq : 0 < computeAt (townP 1 1) Kb := computeAt_pos (townP_regular one_pos one_pos) (u1.trans_le b1)
  refine ⟨K, computeAt (townP 1 1) Kb, Kb, u1, hq, ?_⟩
  set q := computeAt (townP 1 1) Kb with hqd
  intro W z a
  have hcq : capTot W.P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : W.prod.α = 33 / 100 := by show scarceP.α = _; norm_num [scarceP, ordP]
  have eω : W.prod.ω = 62 / 100 := by show 1 - scarceP.α - scarceP.γ = _; norm_num [scarceP, ordP]
  have eδ : W.P.δ = 2 / 25 := by show scarceP.δ = _; norm_num [scarceP, ordP]
  have t0 : W.prod.top K = 73 / 198 * K := u2
  have t1 : W.prod.top K' = 73 / 600 / (33 / 100 - lam) * K' := w2
  have hd : 0 < 33 / 100 - lam := by linarith
  have hd1 : 33 / 100 - lam ≠ 0 := hd.ne'
  have hd2 : 33 - 100 * lam ≠ 0 := by intro h; linarith
  have hd3 : 33 - lam * 100 ≠ 0 := by intro h; linarith
  have hr0 : ∀ j, W.P.β j * retAt W lam 0 W.P.K0 = 1 := fun j => by
    show 24 / 25 * ((W.prod.α - 0 * lam) * (W.prod.top K / K) + (1 - W.P.δ)) = 1
    rw [t0, eα, eδ, mul_div_assoc, div_self u1.ne']; norm_num
  have hr1 : ∀ j, W.P.β j * retAt W lam 1 K' = 1 := fun j => by
    show 24 / 25 * ((W.prod.α - 1 * lam) * (W.prod.top K' / K') + (1 - W.P.δ)) = 1
    rw [t1, eα, eδ, mul_div_assoc, div_self w1.ne']; field_simp; ring
  have h := division_lasts_at (W := W) (c := q) S.base S.ok S.opened (l := lam) S.levy S.lasts (S.base.mreg.D_mono u1 b1 |>.trans S.room) hcq.ge (τ := 0) ⟨le_rfl, zero_le_one⟩ claims_unmoved fun j => by
    rw [show W.prod.Y (capTot W.P) W.P.K0 = W.prod.top K from S.full u1 ((S.base.mreg.D_mono u1 b1).trans S.room), mul_div_assoc]; exact hr0 j
  have hv := h.1
  have h11 : (1 : ℝ) ∈ Set.Icc W.tlo W.thi := ⟨zero_le_one, le_rfl⟩
  rw [hcq] at hv
  refine ⟨S, hcq, hv, fun r lo hi S' c' hc' z' a' h' hs => ?_⟩
  have g4 : lam / (33 / 100 - lam) ≤ 1 / 164 := by rw [div_le_iff₀ hd]; linarith
  have g5 : 0 < lam / (33 / 100 - lam) := by positivity
  have g2 : 0 < W.prod.top K := S.top_pos u1
  have g2' : 0 < W.prod.top K' := S.top_pos w1
  have l2' : W.prod.top K ≤ (1 + 33 / 62 * (lam / (33 / 100 - lam))) * W.prod.top K' := l2
  have hle : W.prod.top K' ≤ W.prod.top K := S.base.mreg.top_mono w1 (by
    have T := S.tech h11
    by_contra hlt
    push Not at hlt
    have v1 := T.falls u1 hlt
    have v2 : retAt W lam 1 K < retAt W lam 0 K := by
      unfold retAt
      have := mul_pos h0 (div_pos g2 u1)
      linarith
    have v3 := hr0 0
    have v4 := hr1 0
    have v5 := mul_lt_mul_of_pos_left (v1.trans v2) (S.base.reg.β_pos 0)
    have v6 : W.P.β 0 * retAt W lam 0 K = 1 := v3
    linarith)
  have lose : LifeLoss W q z a (other W r lo hi) c' z' a' 0 := by
    have key := foresight_above S h0 (small_classes _ K q lam) (τ := 0) (τ' := 1) (K1 := K') (dw := lam * (lam / (33 / 100 - lam)) * W.prod.top K) h11 one_pos
      (by rw [eα, eω]; norm_num) (by rw [hcq]; exact hv) hcq.ge (j := 0) (by simp) (hr0 0) w1 (hr1 0) (by positivity) (by
        show (W.prod.ω - (1 - 0) * lam) * W.prod.top K - (W.prod.ω - (1 - 1) * lam) * W.prod.top K' ≤ _
        rw [eω]
        have v1 : 33 / 100 * (lam / (33 / 100 - lam)) - lam = lam * (lam / (33 / 100 - lam)) := by field_simp; ring
        set s := lam / (33 / 100 - lam)
        have v2 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 33 / 100 * s)
        have v3 : lam * s * W.prod.top K = 33 / 100 * s * W.prod.top K - lam * W.prod.top K := by rw [← v1]; ring
        rw [v3]
        linarith) (by
        have x1 : W.ℓ 0 = 1 / 2 := rfl
        have x2 : W.x0 0 = 7 / 10 := rfl
        rw [x1, x2, eα, eω]
        show ((1 - 1 / 2) * (lam * (lam / (33 / 100 - lam)) * W.prod.top K) + lam * (33 / 100 / (33 / 100 + 62 / 100) - 0) * (W.prod.top K / K) * (K - K')) * (24 / 25)
          < (1 - 0) * lam * W.prod.top K * (7 / 10 - 1 / 2) * (1 - 24 / 25)
        set s := lam / (33 / 100 - lam)
        have v1 : K - K' ≤ 2 * s * K := by
          have v2 := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ 1 - 2 * s)
          have v3 : (1 - 2 * s) * ((1 + s) ^ 2 * K') ≤ K' := by
            rw [← mul_assoc]
            refine mul_le_of_le_one_left w1.le ?_
            have := mul_pos g5 g5
            have := mul_pos this g5
            nlinarith
          linarith
        have g3 : W.prod.top K / K * (K - K') ≤ W.prod.top K * (2 * s) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ u1, mul_assoc]
          exact mul_le_mul_of_nonneg_left v1 g2.le
        have g9 := mul_pos h0 g2
        have g7 := mul_le_mul_of_nonneg_left g3 h0.le
        have g8 := mul_le_mul_of_nonneg_left g4 g9.le
        have e1 : lam * (33 / 100 / (33 / 100 + 62 / 100) - 0) * (W.prod.top K / K) * (K - K') = 33 / 95 * (lam * (W.prod.top K / K * (K - K'))) := by ring
        rw [e1]
        linarith) (hc'.trans hcq.ge) S' h' hs
    rw [hcq] at key
    exact key
  refine ⟨lose, fun hdec => claims_unmoved 1 ⟨zero_le_one, le_rfl⟩ (VotingPower.decisive_mono (fun i => by show 0 ≤ (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) i; fin_cases i <;> norm_num) (fun j hj => ?_) hdec)⟩
  have hj' := (mem_filter.1 hj).2
  have : j ≠ 0 := fun h => lose.no_gain (h ▸ hj')
  fin_cases j
  · exact absurd rfl this
  · simp; norm_num
  · simp; norm_num

/-- **The rich household of the town that votes by claims keeps the levy on work with open eyes (PROVED).** Any levy up to 0.2% of output. The town rests with the levy on work. The motion moves the whole levy to claims for good, and everybody foresees the path. The first
household holds 70% of all claims, and does half of the work. It loses over its life. So those who gain cannot carry the motion. -/
theorem foresight_keeps_claims {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) : ∃ K q : ℝ, 0 < K ∧ 0 < q ∧
    let W := smallW VotingRulesOnMenu.majorityRule K q lam
    let z := still K q 0
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    VoteBase W.toVData (1 / 50) ∧ W.VoteEq q z a ∧ (∃ c' z' a', c' ≤ q ∧ (hold1 W 1).VoteEq c' z' a') ∧
      ∀ c' ≤ q, ∀ z' a', (hold1 W 1).VoteEq c' z' a' → LifeLoss W q z a (hold1 W 1) c' z' a' 0 ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota (@Finset.filter _ (fun j => LifeGain W q z a (hold1 W 1) c' z' a' j) (Classical.decPred _) univ) := by
  obtain ⟨K, q, Kb, hK, hq, S, hcq, hv, hall⟩ := claims_path h0 h1
  have S' := S.held (τ := 1) ⟨zero_le_one, le_rfl⟩
  obtain ⟨c', z', a', v1, v2⟩ := path_exists S'
  exact ⟨K, q, hK, hq, S.base, hv, ⟨c', z', a', v1.trans hcq.le, v2⟩, fun c' hc' z' a' h' =>
    hall _ _ _ S' c' hc' z' a' h' fun n => le_antisymm (h'.split_mem n).2 (h'.split_mem n).1⟩

/-- **A motion to change the voting rule itself fails in the town that votes by claims (PROVED).** Any levy up to 0.2% of output. The motion is to vote by heads from the first date on. In every outcome under that rule the two small owners put the levy on claims at each vote.
The first household foresees this. It loses over its life, and without it nobody has half of the claims. -/
theorem foresight_keeps_claims_rule {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) : ∃ K q : ℝ, 0 < K ∧ 0 < q ∧
    let W := smallW VotingRulesOnMenu.majorityRule K q lam
    let z := still K q 0
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    VoteBase W.toVData (1 / 50) ∧ W.VoteEq q z a ∧ (∃ c' z' a', c' ≤ q ∧ (CoreFirstCharter.charter W (headsRule (Fin 3))).VoteEq c' z' a') ∧
      ∀ c' ≤ q, ∀ z' a', (CoreFirstCharter.charter W (headsRule (Fin 3))).VoteEq c' z' a' → (∀ n, z' n 2 = 1) ∧ LifeLoss W q z a (CoreFirstCharter.charter W (headsRule (Fin 3))) c' z' a' 0 ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota (@Finset.filter _ (fun j => LifeGain W q z a (CoreFirstCharter.charter W (headsRule (Fin 3))) c' z' a' j) (Classical.decPred _) univ) := by
  obtain ⟨K, q, Kb, hK, hq, S, hcq, hv, hall⟩ := claims_path h0 h1
  have S' := S.charter (r := (headsRule (Fin 3))) le_rfl (fun _ => continuous_const)
  obtain ⟨c', z', a', v1, v2⟩ := path_exists S'
  refine ⟨K, q, hK, hq, S.base, hv, ⟨c', z', a', v1.trans hcq.le, v2⟩, fun c' hc' z' a' h' => ?_⟩
  have hl := S'.links (hc'.trans hcq.ge) h'
  have H := small_classes (VotingRulesOnMenu.majorityRule) K q lam
  have hC : CoreAboveStays.Classes (CoreFirstCharter.charter (smallW (VotingRulesOnMenu.majorityRule) K q lam) (headsRule (Fin 3))).toVData {0} := ⟨H.works, H.β, H.σ, H.inside, H.apart, H.some_in, H.some_out⟩
  have hs : ∀ n, z' n 2 = 1 := fun n => CoreAboveStays.heads_vote S'.base S'.ok h' hl hC rfl (by simp) n h0
  exact ⟨hs, hall _ _ _ S' c' hc' z' a' h' hs⟩

/-- **The condition on claims is needed (NEGATIVE).** In the town that votes by heads, with the same small levy, the same motion and the same foresight, every condition of `foresight_below` holds for the first household but one: it holds more than its part of the work. It gains, and does
not lose. -/
theorem below_needed_NEGATIVE {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) : ∃ (K q c' : ℝ) (z' : Plan (IHist Unit)) (a' : Fin 3 → IHist Unit → ℝ), 0 < K ∧ 0 < q ∧
    let W := smallW (headsRule (Fin 3)) K q lam
    W.VoteEq q (still K q 1) (fun j _ => W.x0 j * K) ∧ (hold1 W 0).VoteEq c' z' a' ∧ W.ℓ 0 < W.x0 0 ∧
      LifeGain W q (still K q 1) (fun j _ => W.x0 j * K) (hold1 W 0) c' z' a' 0 ∧ ¬ LifeLoss W q (still K q 1) (fun j _ => W.x0 j * K) (hold1 W 0) c' z' a' 0 := by
  obtain ⟨K, q, hK, hq, -, hv, ⟨c', z', a', hc', h'⟩, hall⟩ := foresight_keeps_heads h0 h1
  obtain ⟨-, g, -⟩ := hall c' hc' z' a' h'
  exact ⟨K, q, c', z', a', hK, hq, hv, h', by show (1 / 2 : ℝ) < 7 / 10; norm_num, g, fun hl => hl.no_gain g⟩

/-- **The town that votes by heads, with a sunset far enough away (PROVED conditional on the step bound; PARTIAL as a game).** Any levy up to 0.2% of output. The town rests with the levy on claims at capital `K`; `K'` is the rest with the levy on work. There is a `T0 ≥ 1`, not claimed sharp, such that at every second date `T ≥ T0`, in every outcome whose split is on work before `T` and back on claims from `T` on — the explicit sunset sequence `hs`, with no second vote claimed; existence is supplied by the charter clause in `heads_charter_two_date`, with no `hstep` or `hwage` hypothesis there — and which here satisfies the named step bound `hstep` above `K'`, the eventual wage step `hwage` being proved inside, both small owners lose over their lives against the rest, so those who gain cannot carry the motion. No gain conclusion is needed or claimed. The extra bound after the sunset in this conditional form is `D2 = lam * Y / 4` with `Y` output at the rest, uniform in `T` and in the outcome; the bound before `T` is the permanent motion's `D`, at the envelope valued at the prices of the rest and not the gain itself. The charter form recomputes its crude bound and does not reuse this constant. -/
theorem heads_two_date {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) : ∃ K K' q Kb : ℝ, ∃ T0 : ℕ, 0 < K ∧ 0 < K' ∧ 0 < q ∧ 1 ≤ T0 ∧
    let W := smallW (headsRule (Fin 3)) K q lam
    let z := still K q 1
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    Steady W (1 / 50) 0 lam Kb (62 / 95) ∧ capTot W.P = q ∧ W.VoteEq q z a ∧
      ∀ T ≥ T0, ∀ r lo hi, Steady (other W r lo hi) (1 / 50) 0 lam Kb (62 / 95) → ∀ c' ≤ q, ∀ z' a', (other W r lo hi).VoteEq c' z' a' →
        (∀ t, z' (CompleteLoopLongShare.at' t) 2 = if t < T then 0 else 1) →
        (∀ t, kN ((other W r lo hi).full c') plain z' (CompleteLoopLongShare.at' t) ≤ kN ((other W r lo hi).full c') plain z' (CompleteLoopLongShare.at' (t + 1)) →
          K' < kN ((other W r lo hi).full c') plain z' (CompleteLoopLongShare.at' (t + 1)) →
          max (payAt W lam (if t + 1 < T then 0 else 1) (kN ((other W r lo hi).full c') plain z' (CompleteLoopLongShare.at' (t + 1)))
            - payAt W lam (if t < T then 0 else 1) (kN ((other W r lo hi).full c') plain z' (CompleteLoopLongShare.at' t))) 0
            ≤ resAt W lam (kN ((other W r lo hi).full c') plain z' (CompleteLoopLongShare.at' (t + 1))) - resAt W lam (kN ((other W r lo hi).full c') plain z' (CompleteLoopLongShare.at' t))) →
        (∀ j, j ≠ 0 → LifeLoss W q z a (other W r lo hi) c' z' a' j) ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota (@Finset.filter _ (fun j => LifeGain W q z a (other W r lo hi) c' z' a' j) (Classical.decPred _) univ) := by
  classical
  obtain ⟨K, K', u1, w1, u2, w2, l1, l2, l3⟩ := small_levels h0 h1
  obtain ⟨Kb, -, b1, b2⟩ := town_top K
  set q := computeAt (townP 1 1) Kb with hqd
  set W := smallW (headsRule (Fin 3)) K q lam with hWd
  have S : Steady W (1 / 50) 0 lam Kb (62 / 95) := small_steady (r := headsRule (Fin 3)) le_rfl (fun _ => continuous_const) u1 b1 b2 h0 h1
  have hq : 0 < q := computeAt_pos (townP_regular one_pos one_pos) (u1.trans_le b1)
  have hcq : capTot W.P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : W.prod.α = 33 / 100 := by show scarceP.α = _; norm_num [scarceP, ordP]
  have eω : W.prod.ω = 62 / 100 := by show 1 - scarceP.α - scarceP.γ = _; norm_num [scarceP, ordP]
  have eδ : W.P.δ = 2 / 25 := by show scarceP.δ = _; norm_num [scarceP, ordP]
  have t0 : W.prod.top K = 73 / 600 / (33 / 100 - lam) * K := u2
  have hd : 0 < 33 / 100 - lam := by linarith
  have hd1 : 33 / 100 - lam ≠ 0 := hd.ne'
  have hd2 : 33 - 100 * lam ≠ 0 := by intro h; linarith
  have hd3 : 33 - lam * 100 ≠ 0 := by intro h; linarith
  have hr0 : ∀ j, W.P.β j * retAt W lam 1 W.P.K0 = 1 := fun j => by
    show 24 / 25 * ((W.prod.α - 1 * lam) * (W.prod.top K / K) + (1 - W.P.δ)) = 1
    rw [t0, eα, eδ, mul_div_assoc, div_self u1.ne']; field_simp; ring
  have hr1 : ∀ j, W.P.β j * retAt W lam 0 K' = 1 := fun j => by
    show 24 / 25 * ((W.prod.α - 0 * lam) * (W.prod.top K' / K') + (1 - W.P.δ)) = 1
    rw [show W.prod.top K' = 73 / 198 * K' from w2, eα, eδ, mul_div_assoc, div_self w1.ne']; norm_num
  have h := division_lasts_at (W := W) (c := q) S.base S.ok S.opened (l := lam) S.levy S.lasts (S.base.mreg.D_mono u1 b1 |>.trans S.room) hcq.ge (τ := 1) ⟨zero_le_one, le_rfl⟩ heads_unmoved fun j => by
    rw [show W.prod.Y (capTot W.P) W.P.K0 = W.prod.top K from S.full u1 ((S.base.mreg.D_mono u1 b1).trans S.room), mul_div_assoc]; exact hr0 j
  have hv := h.1
  have h00 : (0 : ℝ) ∈ Set.Icc W.tlo W.thi := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc W.tlo W.thi := ⟨zero_le_one, le_rfl⟩
  rw [hcq] at hv
  set s : ℝ := lam / (33 / 100 - lam) with hsd
  have hspos : 0 < s := by rw [hsd]; positivity
  have hsle : s ≤ 1 / 164 := by rw [hsd, div_le_iff₀ hd]; linarith
  have hY : 0 < W.prod.top K := S.top_pos u1
  have hdw : payAt W lam 0 K' - payAt W lam 1 W.P.K0 ≤ lam * s * W.prod.top K := by
    show (W.prod.ω - (1 - 0) * lam) * W.prod.top K' - (W.prod.ω - (1 - 1) * lam) * W.prod.top K ≤ _
    rw [eω]
    have g1 := mul_le_mul_of_nonneg_left (show W.prod.top K' ≤ (1 + 33 / 62 * s) * W.prod.top K from l2) (by linarith : 0 ≤ 62 / 100 - lam)
    have g3 : (62 / 100 - lam) * (1 + 33 / 62 * s) - 62 / 100 ≤ lam * s := by
      have g4 : 33 / 100 * s - lam = lam * s := by rw [hsd]; field_simp; ring
      have g5 : 0 ≤ lam * s := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right g3 hY.le
    linarith
  have hpost : (1 / 4 : ℝ) * (payAt W lam 1 K' - payAt W lam 1 K) ≤ (1 / 4) * (lam * s * W.prod.top K) + lam * W.prod.top K / 4 := by
    show (1 / 4 : ℝ) * ((W.prod.ω - (1 - 1) * lam) * W.prod.top K' - (W.prod.ω - (1 - 1) * lam) * W.prod.top K) ≤ _
    rw [eω]
    have g1 : W.prod.top K' - W.prod.top K ≤ 33 / 62 * s * W.prod.top K := by
      have := show W.prod.top K' ≤ (1 + 33 / 62 * s) * W.prod.top K from l2
      linarith
    have g2 : (62 / 100 : ℝ) * (W.prod.top K' - W.prod.top K) ≤ 33 / 100 * s * W.prod.top K := by
      have := mul_le_mul_of_nonneg_left g1 (by norm_num : (0 : ℝ) ≤ 62 / 100)
      linarith
    have g3 : 33 / 100 * s = lam + lam * s := by rw [hsd]; field_simp; ring
    have g4 := mul_le_mul_of_nonneg_right (le_of_eq g3) hY.le
    linarith
  have hsmall : (1 / 4 : ℝ) * (lam * s * W.prod.top K + lam * (62 / 95) * (W.prod.top K / K) * (K' - K)) * (24 / 25)
      < (1 - 0) * lam * W.prod.top K * (1 / 4 - 3 / 20) * (1 - 24 / 25) := by
    have g2 : 0 < W.prod.top K := hY
    have g3 : W.prod.top K / K * (K' - K) ≤ W.prod.top K * ((1 + s) ^ 2 - 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ u1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by have := l1; linarith) g2.le
    have g6 : (1 + s) ^ 2 - 1 ≤ 1 / 81 := by nlinarith
    have g7 := mul_le_mul_of_nonneg_left (g3.trans (mul_le_mul_of_nonneg_left g6 g2.le)) h0.le
    have g8 := mul_le_mul_of_nonneg_left hsle (mul_pos h0 g2).le
    have g9 := mul_pos h0 g2
    linarith
  have hlim : Tendsto (fun T : ℕ => (lam * W.prod.top K / 4) * (24 / 25 : ℝ) ^ T) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 24 / 25) (by norm_num : (24 / 25 : ℝ) < 1)).const_mul (lam * W.prod.top K / 4)
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show 0 < (1 - 0) * lam * W.prod.top K * (1 / 4 - 3 / 20) * (1 - 24 / 25)
      - (1 / 4 : ℝ) * (lam * s * W.prod.top K + lam * (62 / 95) * (W.prod.top K / K) * (K' - K)) * (24 / 25) by linarith))
  refine ⟨K, K', q, Kb, max T0 1, u1, w1, hq, le_max_right _ _, ?_⟩
  intro W' z a
  refine ⟨S, hcq, hv, fun T hT r lo hi S' c' hc' z' a' h' hs hstep => ?_⟩
  have lose : ∀ j, j ≠ 0 → LifeLoss W q z a (other W r lo hi) c' z' a' j := fun j hj => by
    have x1 : W.ℓ j = 1 / 4 := by
      show (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j = _
      fin_cases j <;> simp_all
    have x2 : W.x0 j = 3 / 20 := by
      show (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j = _
      fin_cases j <;> simp_all
    have hTbound := hT0 T ((le_max_left _ _).trans hT)
    have key := foresight_below_two_date S h0 (small_classes _ K q lam) (τ := 1) (τ' := 0) (K1 := K') (dw := lam * s * W.prod.top K)
      (D2 := lam * W.prod.top K / 4) (T := T) (by omega) h11 h00 one_pos (by rw [eα, eω]; norm_num) (by rw [hcq]; exact hv) hcq.ge (j := j) (by simpa using hj) (hr0 j) w1 (hr1 j)
      (by positivity) hdw (by rw [x1]; exact hpost) (by positivity) (by
        rw [x1, x2]
        show (1 / 4 : ℝ) * (lam * s * W.prod.top K + lam * (1 - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top K / K) * (K' - K)) * (24 / 25)
          + (lam * W.prod.top K / 4) * (24 / 25 : ℝ) ^ T < (1 - 0) * lam * W.prod.top K * (1 / 4 - 3 / 20) * (1 - 24 / 25)
        have eθ : 1 - W.prod.α / (W.prod.α + W.prod.ω) = 62 / 95 := by rw [eα, eω]; norm_num
        rw [eθ]
        linarith) (hc'.trans hcq.ge) (sameEconomy_other r lo hi) S' h' hs hstep
    rw [hcq] at key
    exact key
  refine ⟨lose, fun hdec => heads_unmoved 0 ⟨le_rfl, zero_le_one⟩ (VotingPower.decisive_mono (fun _ => zero_le_one) (fun j hj => ?_) hdec)⟩
  have hj' := (mem_filter.1 hj).2
  have : j = 0 := by
    by_contra hne
    exact (lose j hne).no_gain hj'
  rw [this]
  simp; norm_num

/-- **The town that votes by claims, with a sunset far enough away (PROVED; PARTIAL as a game).** Any levy up to 0.2% of output. The town rests with the levy on work at capital `K`; `K'` is the rest with the levy on claims. There is a `T0 ≥ 1`, not claimed sharp, such that at every second date `T ≥ T0`, in every outcome whose split is on claims before `T` and back on work from `T` on — the explicit sunset sequence `hs`, with no second vote claimed; existence is supplied by the charter clause in `claims_charter_two_date` — the first household loses over its life against the rest, so those who gain cannot carry the motion. No step hypothesis is needed here: the split never rises, so both barriers are proved. The extra bound after the sunset is `D2 = lam * Y / 2` with `Y` output at the rest, uniform in `T` and in the outcome, at the envelope valued at the prices of the rest and not the gain itself. -/
theorem claims_two_date {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) : ∃ K K' q Kb : ℝ, ∃ T0 : ℕ, 0 < K ∧ 0 < K' ∧ 0 < q ∧ 1 ≤ T0 ∧
    let W := smallW VotingRulesOnMenu.majorityRule K q lam
    let z := still K q 0
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    Steady W (1 / 50) 0 lam Kb (62 / 95) ∧ capTot W.P = q ∧ W.VoteEq q z a ∧
      ∀ T ≥ T0, ∀ r lo hi, Steady (other W r lo hi) (1 / 50) 0 lam Kb (62 / 95) → ∀ c' ≤ q, ∀ z' a', (other W r lo hi).VoteEq c' z' a' →
        (∀ t, z' (CompleteLoopLongShare.at' t) 2 = if t < T then 1 else 0) →
        LifeLoss W q z a (other W r lo hi) c' z' a' 0 ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota (@Finset.filter _ (fun j => LifeGain W q z a (other W r lo hi) c' z' a' j) (Classical.decPred _) univ) := by
  classical
  obtain ⟨K', K, w1, u1, w2, u2, l1, l2, -⟩ := small_levels h0 h1
  obtain ⟨Kb, -, b1, b2⟩ := town_top K
  set q := computeAt (townP 1 1) Kb with hqd
  set W := smallW VotingRulesOnMenu.majorityRule K q lam with hWd
  have S : Steady W (1 / 50) 0 lam Kb (62 / 95) := small_steady (r := VotingRulesOnMenu.majorityRule) le_rfl (fun j => continuous_apply j) u1 b1 b2 h0 h1
  have hq : 0 < q := computeAt_pos (townP_regular one_pos one_pos) (u1.trans_le b1)
  have hcq : capTot W.P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : W.prod.α = 33 / 100 := by show scarceP.α = _; norm_num [scarceP, ordP]
  have eω : W.prod.ω = 62 / 100 := by show 1 - scarceP.α - scarceP.γ = _; norm_num [scarceP, ordP]
  have eδ : W.P.δ = 2 / 25 := by show scarceP.δ = _; norm_num [scarceP, ordP]
  have t0 : W.prod.top K = 73 / 198 * K := u2
  have hd : 0 < 33 / 100 - lam := by linarith
  have hd1 : 33 / 100 - lam ≠ 0 := hd.ne'
  have hd2 : 33 - 100 * lam ≠ 0 := by intro h; linarith
  have hd3 : 33 - lam * 100 ≠ 0 := by intro h; linarith
  have hr0 : ∀ j, W.P.β j * retAt W lam 0 W.P.K0 = 1 := fun j => by
    show 24 / 25 * ((W.prod.α - 0 * lam) * (W.prod.top K / K) + (1 - W.P.δ)) = 1
    rw [t0, eα, eδ, mul_div_assoc, div_self u1.ne']; norm_num
  have hr1 : ∀ j, W.P.β j * retAt W lam 1 K' = 1 := fun j => by
    show 24 / 25 * ((W.prod.α - 1 * lam) * (W.prod.top K' / K') + (1 - W.P.δ)) = 1
    rw [show W.prod.top K' = 73 / 600 / (33 / 100 - lam) * K' from w2, eα, eδ, mul_div_assoc, div_self w1.ne']; field_simp; ring
  have h := division_lasts_at (W := W) (c := q) S.base S.ok S.opened (l := lam) S.levy S.lasts (S.base.mreg.D_mono u1 b1 |>.trans S.room) hcq.ge (τ := 0) ⟨le_rfl, zero_le_one⟩ claims_unmoved fun j => by
    rw [show W.prod.Y (capTot W.P) W.P.K0 = W.prod.top K from S.full u1 ((S.base.mreg.D_mono u1 b1).trans S.room), mul_div_assoc]; exact hr0 j
  have hv := h.1
  have h00 : (0 : ℝ) ∈ Set.Icc W.tlo W.thi := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc W.tlo W.thi := ⟨zero_le_one, le_rfl⟩
  rw [hcq] at hv
  set s : ℝ := lam / (33 / 100 - lam) with hsd
  have hspos : 0 < s := by rw [hsd]; positivity
  have hsle : s ≤ 1 / 164 := by rw [hsd, div_le_iff₀ hd]; linarith
  have hY : 0 < W.prod.top K := S.top_pos u1
  have hY' : 0 < W.prod.top K' := S.top_pos w1
  have hle : W.prod.top K' ≤ W.prod.top K := S.base.mreg.top_mono w1 (by
    have T' := S.tech h11
    by_contra hlt
    push Not at hlt
    have v1 := T'.falls u1 hlt
    have v2 : retAt W lam 1 K < retAt W lam 0 K := by
      unfold retAt
      have := mul_pos h0 (div_pos hY u1)
      linarith
    have v3 := hr0 0
    have v4 := hr1 0
    have v5 := mul_lt_mul_of_pos_left (v1.trans v2) (S.base.reg.β_pos 0)
    have v6 : W.P.β 0 * retAt W lam 0 K = 1 := v3
    linarith)
  have l2' : W.prod.top K ≤ (1 + 33 / 62 * s) * W.prod.top K' := l2
  have hdw : payAt W lam 0 W.P.K0 - payAt W lam 1 K' ≤ lam * s * W.prod.top K := by
    show (W.prod.ω - (1 - 0) * lam) * W.prod.top K - (W.prod.ω - (1 - 1) * lam) * W.prod.top K' ≤ _
    rw [eω]
    have v1 : 33 / 100 * s - lam = lam * s := by rw [hsd]; field_simp; ring
    have v2 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 33 / 100 * s)
    have v3 : lam * s * W.prod.top K = 33 / 100 * s * W.prod.top K - lam * W.prod.top K := by rw [← v1]; ring
    rw [v3]
    linarith
  have hpost : (1 - 1 / 2 : ℝ) * (payAt W lam 0 K - payAt W lam 0 K') ≤ (1 - 1 / 2) * (lam * s * W.prod.top K) + lam * W.prod.top K / 2 := by
    show (1 - 1 / 2 : ℝ) * ((W.prod.ω - (1 - 0) * lam) * W.prod.top K - (W.prod.ω - (1 - 0) * lam) * W.prod.top K') ≤ _
    rw [eω]
    have g1 : W.prod.top K - W.prod.top K' ≤ 33 / 62 * s * W.prod.top K := by
      have h2 : W.prod.top K ≤ (1 + 33 / 62 * s) * W.prod.top K' := l2
      have h3 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 33 / 62 * s)
      linarith
    have g2 : (62 / 100 - lam) * (W.prod.top K - W.prod.top K') ≤ 33 / 100 * s * W.prod.top K := by
      have h2 := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ 62 / 100 - lam)
      have h3 : (62 / 100 - lam) * (33 / 62 * s * W.prod.top K) ≤ 33 / 100 * s * W.prod.top K := by
        have h4 := mul_le_mul_of_nonneg_right (show (62 / 100 - lam) * (33 / 62) ≤ 33 / 100 by linarith) (mul_nonneg hspos.le hY.le)
        linarith
      linarith
    have g3 : 33 / 100 * s = lam + lam * s := by rw [hsd]; field_simp; ring
    have g4 := mul_le_mul_of_nonneg_right (le_of_eq g3) hY.le
    linarith
  have hsmall : ((1 - 1 / 2 : ℝ) * (lam * s * W.prod.top K) + lam * (33 / 95) * (W.prod.top K / K) * (K - K')) * (24 / 25)
      < (1 - 0) * lam * W.prod.top K * (7 / 10 - 1 / 2) * (1 - 24 / 25) := by
    have v1 : K - K' ≤ 2 * s * K := by
      have v2 := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ 1 - 2 * s)
      have v3 : (1 - 2 * s) * ((1 + s) ^ 2 * K') ≤ K' := by
        rw [← mul_assoc]
        refine mul_le_of_le_one_left w1.le ?_
        have := mul_pos hspos hspos
        have := mul_pos this hspos
        nlinarith
      linarith
    have g3 : W.prod.top K / K * (K - K') ≤ W.prod.top K * (2 * s) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ u1, mul_assoc]
      exact mul_le_mul_of_nonneg_left v1 hY.le
    have g9 := mul_pos h0 hY
    have g7 := mul_le_mul_of_nonneg_left g3 h0.le
    have g8 := mul_le_mul_of_nonneg_left hsle g9.le
    linarith
  have hlim : Tendsto (fun T : ℕ => (lam * W.prod.top K / 2) * (24 / 25 : ℝ) ^ T) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 24 / 25) (by norm_num : (24 / 25 : ℝ) < 1)).const_mul (lam * W.prod.top K / 2)
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show 0 < (1 - 0) * lam * W.prod.top K * (7 / 10 - 1 / 2) * (1 - 24 / 25)
      - ((1 - 1 / 2 : ℝ) * (lam * s * W.prod.top K) + lam * (33 / 95) * (W.prod.top K / K) * (K - K')) * (24 / 25) by linarith))
  refine ⟨K, K', q, Kb, max T0 1, u1, w1, hq, le_max_right _ _, ?_⟩
  intro W' z a
  refine ⟨S, hcq, hv, fun T hT r lo hi S' c' hc' z' a' h' hs => ?_⟩
  have hTbound := hT0 T ((le_max_left _ _).trans hT)
  have lose : LifeLoss W q z a (other W r lo hi) c' z' a' 0 := by
    have key := foresight_above_two_date S h0 (small_classes _ K q lam) (τ := 0) (τ' := 1) (K1 := K') (dw := lam * s * W.prod.top K)
      (D2 := lam * W.prod.top K / 2) (T := T) (by omega) h00 h11 one_pos (by rw [eα, eω]; norm_num) (by rw [hcq]; exact hv) hcq.ge (j := 0) (by simp) (hr0 0) w1 (hr1 0)
      (by positivity) hdw (by show (1 - W.ℓ 0) * (payAt W lam 0 W.P.K0 - payAt W lam 0 K') ≤ (1 - W.ℓ 0) * (lam * s * W.prod.top K) + lam * W.prod.top K / 2; exact hpost)
      (by positivity) (by
        show ((1 - W.ℓ 0) * (lam * s * W.prod.top K) + lam * (W.prod.α / (W.prod.α + W.prod.ω) - 0) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K')) * (24 / 25)
          + (lam * W.prod.top K / 2) * (24 / 25 : ℝ) ^ T < (1 - 0) * lam * W.prod.top W.P.K0 * (W.x0 0 - W.ℓ 0) * (1 - 24 / 25)
        have eθ : W.prod.α / (W.prod.α + W.prod.ω) - 0 = 33 / 95 := by rw [eα, eω]; norm_num
        rw [eθ]
        show ((1 - 1 / 2 : ℝ) * (lam * s * W.prod.top K) + lam * (33 / 95) * (W.prod.top K / K) * (K - K')) * (24 / 25)
          + (lam * W.prod.top K / 2) * (24 / 25 : ℝ) ^ T < (1 - 0) * lam * W.prod.top K * (7 / 10 - 1 / 2) * (1 - 24 / 25)
        linarith) (hc'.trans hcq.ge) (sameEconomy_other r lo hi) S' h' hs
    rw [hcq] at key
    exact key
  refine ⟨lose, fun hdec => claims_unmoved 1 ⟨zero_le_one, le_rfl⟩ (VotingPower.decisive_mono (fun i => by show 0 ≤ (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) i; fin_cases i <;> norm_num) (fun j hj => ?_) hdec)⟩
  have hj' := (mem_filter.1 hj).2
  have : j ≠ 0 := fun hh => lose.no_gain (hh ▸ hj')
  fin_cases j
  · exact absurd rfl this
  · simp; norm_num
  · simp; norm_num


/-- **The town that votes by heads, with a charter sunset far enough away
(PROVED; PARTIAL as a game).** Any levy up to 0.2% of output. The town rests
with the levy on claims at capital `K`; `K'` is the rest with the levy on
work. There is a `T0 ≥ 1`, not claimed sharp, such that at every second date
`T ≥ T0` a charter sunset outcome exists (`sunsetOutcome_exists`): the ballot
is pinned by the charter to work before `T` and back to claims from `T` on,
the rule at every node is the town's own heads rule, and in that outcome both small
owners lose over their lives against the rest, so those who gain cannot
carry the motion under the heads rule. No step bound `hstep` and no wage step
`hwage` is assumed: capital is within `δ` of `K'` far enough before `T` by
the window barrier, the early envelope is `D + extra(δ)` valued at the prices
of the rest and not the gain itself, with `extra(δ)` paid by the strict
margin, and the crude bound after the threshold is paid by discounting. The
split is **PAID** by the charter clause and is **NOWHERE** the voters' choice
at `T`; the second vote on the rule, amendment, small `T`, a sharp `T0` and
any gain conclusion remain **OPEN**. -/
theorem heads_charter_two_date {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) : ∃ K K' q Kb : ℝ, ∃ T0 : ℕ, 0 < K ∧ 0 < K' ∧ 0 < q ∧ 1 ≤ T0 ∧
    let W := smallW (headsRule (Fin 3)) K q lam
    let z := still K q 1
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    Steady W (1 / 50) 0 lam Kb (62 / 95) ∧ capTot W.P = q ∧ W.VoteEq q z a ∧
      ∀ T ≥ T0, ∃ c' z' a', c' ≤ q ∧
        (sunset W (headsRule (Fin 3)) 0 1 T ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ le_rfl
          (fun _ => continuous_const)).VoteEq c' z' a' ∧
        (∀ t, z' (CompleteLoopLongShare.at' t) 2 = if t < T then 0 else 1) ∧
        (∀ j, j ≠ 0 → LifeLoss W q z a
          (sunset W (headsRule (Fin 3)) 0 1 T ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ le_rfl
            (fun _ => continuous_const)) c' z' a' j) ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota
          (@Finset.filter _ (fun j => LifeGain W q z a
            (sunset W (headsRule (Fin 3)) 0 1 T ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ le_rfl
              (fun _ => continuous_const)) c' z' a' j) (Classical.decPred _) univ) ∧
        (sunset W (headsRule (Fin 3)) 0 1 T ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ le_rfl
          (fun _ => continuous_const)).rl (CompleteLoopLongShare.at' 0) = headsRule (Fin 3) := by
  classical
  obtain ⟨K, K', u1, w1, u2, w2, l1, l2, _l3⟩ := small_levels h0 h1
  obtain ⟨Kb, -, b1, b2⟩ := town_top K
  set q := computeAt (townP 1 1) Kb with hqd
  set W := smallW (headsRule (Fin 3)) K q lam with hWd
  have S : Steady W (1 / 50) 0 lam Kb (62 / 95) := small_steady (r := headsRule (Fin 3)) le_rfl (fun _ => continuous_const) u1 b1 b2 h0 h1
  have hq : 0 < q := computeAt_pos (townP_regular one_pos one_pos) (u1.trans_le b1)
  have hcq : capTot W.P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : W.prod.α = 33 / 100 := by show scarceP.α = _; norm_num [scarceP, ordP]
  have eω : W.prod.ω = 62 / 100 := by show 1 - scarceP.α - scarceP.γ = _; norm_num [scarceP, ordP]
  have eδ : W.P.δ = 2 / 25 := by show scarceP.δ = _; norm_num [scarceP, ordP]
  have t0 : W.prod.top K = 73 / 600 / (33 / 100 - lam) * K := u2
  have hd : 0 < 33 / 100 - lam := by linarith
  have hd1 : 33 / 100 - lam ≠ 0 := hd.ne'
  have hd2 : 33 - 100 * lam ≠ 0 := by intro h; linarith
  have hd3 : 33 - lam * 100 ≠ 0 := by intro h; linarith
  have hr0 : ∀ j, W.P.β j * retAt W lam 1 W.P.K0 = 1 := fun j => by
    show 24 / 25 * ((W.prod.α - 1 * lam) * (W.prod.top K / K) + (1 - W.P.δ)) = 1
    rw [t0, eα, eδ, mul_div_assoc, div_self u1.ne']; field_simp; ring
  have hr1 : ∀ j, W.P.β j * retAt W lam 0 K' = 1 := fun j => by
    show 24 / 25 * ((W.prod.α - 0 * lam) * (W.prod.top K' / K') + (1 - W.P.δ)) = 1
    rw [show W.prod.top K' = 73 / 198 * K' from w2, eα, eδ, mul_div_assoc, div_self w1.ne']; norm_num
  have h := division_lasts_at (W := W) (c := q) S.base S.ok S.opened (l := lam) S.levy S.lasts (S.base.mreg.D_mono u1 b1 |>.trans S.room) hcq.ge (τ := 1) ⟨zero_le_one, le_rfl⟩ heads_unmoved fun j => by
    rw [show W.prod.Y (capTot W.P) W.P.K0 = W.prod.top K from S.full u1 ((S.base.mreg.D_mono u1 b1).trans S.room), mul_div_assoc]; exact hr0 j
  have hv := h.1
  have h00 : (0 : ℝ) ∈ Set.Icc W.tlo W.thi := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc W.tlo W.thi := ⟨zero_le_one, le_rfl⟩
  rw [hcq] at hv
  set s : ℝ := lam / (33 / 100 - lam) with hsd
  have hspos : 0 < s := by rw [hsd]; positivity
  have hsle : s ≤ 1 / 164 := by rw [hsd, div_le_iff₀ hd]; linarith
  have hY : 0 < W.prod.top K := S.top_pos u1
  have hdw : payAt W lam 0 K' - payAt W lam 1 W.P.K0 ≤ lam * s * W.prod.top K := by
    show (W.prod.ω - (1 - 0) * lam) * W.prod.top K' - (W.prod.ω - (1 - 1) * lam) * W.prod.top K ≤ _
    rw [eω]
    have g1 := mul_le_mul_of_nonneg_left (show W.prod.top K' ≤ (1 + 33 / 62 * s) * W.prod.top K from l2) (by linarith : 0 ≤ 62 / 100 - lam)
    have g3 : (62 / 100 - lam) * (1 + 33 / 62 * s) - 62 / 100 ≤ lam * s := by
      have g4 : 33 / 100 * s - lam = lam * s := by rw [hsd]; field_simp; ring
      have g5 : 0 ≤ lam * s := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right g3 hY.le
    linarith
  have hsmall : (1 / 4 : ℝ) * (lam * s * W.prod.top K + lam * (62 / 95) * (W.prod.top K / K) * (K' - K)) * (24 / 25)
      < (1 - 0) * lam * W.prod.top K * (1 / 4 - 3 / 20) * (1 - 24 / 25) := by
    have g2 : 0 < W.prod.top K := hY
    have g3 : W.prod.top K / K * (K' - K) ≤ W.prod.top K * ((1 + s) ^ 2 - 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ u1, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by have := l1; linarith) g2.le
    have g6 : (1 + s) ^ 2 - 1 ≤ 1 / 81 := by nlinarith
    have g7 := mul_le_mul_of_nonneg_left (g3.trans (mul_le_mul_of_nonneg_left g6 g2.le)) h0.le
    have g8 := mul_le_mul_of_nonneg_left hsle (mul_pos h0 g2).le
    have g9 := mul_pos h0 g2
    linarith
  have hmargin : ∀ j : Fin 3, j ≠ 0 →
      (W.ℓ j * (lam * s * W.prod.top K + lam * (1 - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top W.P.K0 / W.P.K0) * (K' - W.P.K0))) * W.P.β j
        < (1 - 0) * lam * W.prod.top W.P.K0 * (W.ℓ j - W.x0 j) * (1 - W.P.β j) := fun j hj => by
    have x1 : W.ℓ j = 1 / 4 := by
      show (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j = _
      fin_cases j <;> simp_all
    have x2 : W.x0 j = 3 / 20 := by
      show (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j = _
      fin_cases j <;> simp_all
    rw [x1, x2]
    show (1 / 4 : ℝ) * (lam * s * W.prod.top K + lam * (1 - W.prod.α / (W.prod.α + W.prod.ω)) * (W.prod.top K / K) * (K' - K)) * (24 / 25)
      < (1 - 0) * lam * W.prod.top K * (1 / 4 - 3 / 20) * (1 - 24 / 25)
    have eθ : 1 - W.prod.α / (W.prod.α + W.prod.ω) = 62 / 95 := by rw [eα, eω]; norm_num
    rw [eθ]
    exact hsmall
  obtain ⟨δ1, -, Wd1, T01, hT01, key1⟩ := foresight_below_window S h0 (small_classes _ K q lam)
    (τ := 1) (τ' := 0) (K1 := K') (dw := lam * s * W.prod.top K) h11 h00 one_pos
    (by rw [eα, eω]; norm_num) (by rw [hcq]; exact hv) hcq.ge (j := 1) (by simp) (hr0 1) w1 (hr1 1)
    (by positivity) hdw (hmargin 1 (by norm_num))
  obtain ⟨δ2, -, Wd2, T02, hT02, key2⟩ := foresight_below_window S h0 (small_classes _ K q lam)
    (τ := 1) (τ' := 0) (K1 := K') (dw := lam * s * W.prod.top K) h11 h00 one_pos
    (by rw [eα, eω]; norm_num) (by rw [hcq]; exact hv) hcq.ge (j := 2) (by simp) (hr0 2) w1 (hr1 2)
    (by positivity) hdw (hmargin 2 (by norm_num))
  refine ⟨K, K', q, Kb, max (max T01 T02) 1, u1, w1, hq, le_max_right _ _, ?_⟩
  intro W' z a
  refine ⟨S, hcq, hv, fun T hT => ?_⟩
  obtain ⟨c', z', a', hc', h', hs⟩ :=
    sunsetOutcome_exists S (r := headsRule (Fin 3)) (τ' := 0) (τ := 1) (T := T)
      h00 h11 le_rfl (fun _ => continuous_const)
  have lose1 : LifeLoss W q z a
      (sunset W (headsRule (Fin 3)) 0 1 T h00 h11 le_rfl (fun _ => continuous_const))
      c' z' a' 1 := by
    have key := key1 T (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT))
      (sameEconomy_sunset (headsRule (Fin 3)) 0 1 T h00 h11 le_rfl
        (fun _ => continuous_const)) hc'
      (S.sunset (headsRule (Fin 3)) 0 1 T h00 h11 le_rfl
        (fun _ => continuous_const)) z' a' h' hs
    rwa [hcq] at key
  have lose2 : LifeLoss W q z a
      (sunset W (headsRule (Fin 3)) 0 1 T h00 h11 le_rfl (fun _ => continuous_const))
      c' z' a' 2 := by
    have key := key2 T (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT))
      (sameEconomy_sunset (headsRule (Fin 3)) 0 1 T h00 h11 le_rfl
        (fun _ => continuous_const)) hc'
      (S.sunset (headsRule (Fin 3)) 0 1 T h00 h11 le_rfl
        (fun _ => continuous_const)) z' a' h' hs
    rwa [hcq] at key
  have lose : ∀ j, j ≠ 0 → LifeLoss W q z a
      (sunset W (headsRule (Fin 3)) 0 1 T h00 h11 le_rfl (fun _ => continuous_const))
      c' z' a' j := fun j hj => by
    have hjj : j = 1 ∨ j = 2 := by
      fin_cases j
      · exact absurd rfl hj
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hjj with rfl | rfl
    · exact lose1
    · exact lose2
  refine ⟨c', z', a', by rwa [hcq] at hc', h', hs, lose,
    fun hdec => heads_unmoved 0 ⟨le_rfl, zero_le_one⟩
      (VotingPower.decisive_mono (fun _ => zero_le_one) (fun j hj => ?_) hdec), rfl⟩
  have hj' := (mem_filter.1 hj).2
  have : j = 0 := by
    by_contra hne
    exact (lose j hne).no_gain hj'
  rw [this]
  simp; norm_num

/-- **The town that votes by claims, with a charter sunset far enough away
(PROVED; PARTIAL as a game).** Any levy up to 0.2% of output. The town rests
with the levy on work at capital `K`; `K'` is the rest with the levy on
claims. There is a `T0 ≥ 1`, not claimed sharp, such that at every second
date `T ≥ T0` a charter sunset outcome exists (`sunsetOutcome_exists`): the
ballot is pinned by the charter to claims before `T` and back to work from
`T` on, the rule at every node is the town's own majority rule, and in that outcome the first
household loses over its life against the rest, so those who gain cannot
carry the motion under the majority rule. No step hypothesis is needed: the
split never rises, so both barriers are proved, and the extra bound after the
sunset is uniform in `T` and in the outcome, valued at the prices of the rest
and not the gain itself. The split is **PAID** by the charter clause and is
**NOWHERE** the voters' choice at `T`; the second vote on the rule,
amendment, small `T`, a sharp `T0` and any gain conclusion remain **OPEN**.
-/
theorem claims_charter_two_date {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1 / 500) : ∃ K K' q Kb : ℝ, ∃ T0 : ℕ, 0 < K ∧ 0 < K' ∧ 0 < q ∧ 1 ≤ T0 ∧
    let W := smallW VotingRulesOnMenu.majorityRule K q lam
    let z := still K q 0
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    Steady W (1 / 50) 0 lam Kb (62 / 95) ∧ capTot W.P = q ∧ W.VoteEq q z a ∧
      ∀ T ≥ T0, ∃ c' z' a', c' ≤ q ∧
        (sunset W (VotingRulesOnMenu.majorityRule) 1 0 T ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ le_rfl
          (fun j => continuous_apply j)).VoteEq c' z' a' ∧
        (∀ t, z' (CompleteLoopLongShare.at' t) 2 = if t < T then 1 else 0) ∧
        LifeLoss W q z a
          (sunset W (VotingRulesOnMenu.majorityRule) 1 0 T ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ le_rfl
            (fun j => continuous_apply j)) c' z' a' 0 ∧
        ¬ VotingPower.Decisive (W.rule.weights W.x0) W.rule.quota
          (@Finset.filter _ (fun j => LifeGain W q z a
            (sunset W (VotingRulesOnMenu.majorityRule) 1 0 T ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ le_rfl
              (fun j => continuous_apply j)) c' z' a' j) (Classical.decPred _) univ) ∧
        (sunset W (VotingRulesOnMenu.majorityRule) 1 0 T ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ le_rfl
          (fun j => continuous_apply j)).rl (CompleteLoopLongShare.at' 0) = VotingRulesOnMenu.majorityRule := by
  classical
  obtain ⟨K', K, w1, u1, w2, u2, l1, l2, -⟩ := small_levels h0 h1
  obtain ⟨Kb, -, b1, b2⟩ := town_top K
  set q := computeAt (townP 1 1) Kb with hqd
  set W := smallW VotingRulesOnMenu.majorityRule K q lam with hWd
  have S : Steady W (1 / 50) 0 lam Kb (62 / 95) := small_steady (r := VotingRulesOnMenu.majorityRule) le_rfl (fun j => continuous_apply j) u1 b1 b2 h0 h1
  have hq : 0 < q := computeAt_pos (townP_regular one_pos one_pos) (u1.trans_le b1)
  have hcq : capTot W.P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : W.prod.α = 33 / 100 := by show scarceP.α = _; norm_num [scarceP, ordP]
  have eω : W.prod.ω = 62 / 100 := by show 1 - scarceP.α - scarceP.γ = _; norm_num [scarceP, ordP]
  have eδ : W.P.δ = 2 / 25 := by show scarceP.δ = _; norm_num [scarceP, ordP]
  have t0 : W.prod.top K = 73 / 198 * K := u2
  have hd : 0 < 33 / 100 - lam := by linarith
  have hd1 : 33 / 100 - lam ≠ 0 := hd.ne'
  have hd2 : 33 - 100 * lam ≠ 0 := by intro h; linarith
  have hd3 : 33 - lam * 100 ≠ 0 := by intro h; linarith
  have hr0 : ∀ j, W.P.β j * retAt W lam 0 W.P.K0 = 1 := fun j => by
    show 24 / 25 * ((W.prod.α - 0 * lam) * (W.prod.top K / K) + (1 - W.P.δ)) = 1
    rw [t0, eα, eδ, mul_div_assoc, div_self u1.ne']; norm_num
  have hr1 : ∀ j, W.P.β j * retAt W lam 1 K' = 1 := fun j => by
    show 24 / 25 * ((W.prod.α - 1 * lam) * (W.prod.top K' / K') + (1 - W.P.δ)) = 1
    rw [show W.prod.top K' = 73 / 600 / (33 / 100 - lam) * K' from w2, eα, eδ, mul_div_assoc, div_self w1.ne']; field_simp; ring
  have h := division_lasts_at (W := W) (c := q) S.base S.ok S.opened (l := lam) S.levy S.lasts (S.base.mreg.D_mono u1 b1 |>.trans S.room) hcq.ge (τ := 0) ⟨le_rfl, zero_le_one⟩ claims_unmoved fun j => by
    rw [show W.prod.Y (capTot W.P) W.P.K0 = W.prod.top K from S.full u1 ((S.base.mreg.D_mono u1 b1).trans S.room), mul_div_assoc]; exact hr0 j
  have hv := h.1
  have h00 : (0 : ℝ) ∈ Set.Icc W.tlo W.thi := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc W.tlo W.thi := ⟨zero_le_one, le_rfl⟩
  rw [hcq] at hv
  set s : ℝ := lam / (33 / 100 - lam) with hsd
  have hspos : 0 < s := by rw [hsd]; positivity
  have hsle : s ≤ 1 / 164 := by rw [hsd, div_le_iff₀ hd]; linarith
  have hY : 0 < W.prod.top K := S.top_pos u1
  have hY' : 0 < W.prod.top K' := S.top_pos w1
  have hle : W.prod.top K' ≤ W.prod.top K := S.base.mreg.top_mono w1 (by
    have T' := S.tech h11
    by_contra hlt
    push Not at hlt
    have v1 := T'.falls u1 hlt
    have v2 : retAt W lam 1 K < retAt W lam 0 K := by
      unfold retAt
      have := mul_pos h0 (div_pos hY u1)
      linarith
    have v3 := hr0 0
    have v4 := hr1 0
    have v5 := mul_lt_mul_of_pos_left (v1.trans v2) (S.base.reg.β_pos 0)
    have v6 : W.P.β 0 * retAt W lam 0 K = 1 := v3
    linarith)
  have l2' : W.prod.top K ≤ (1 + 33 / 62 * s) * W.prod.top K' := l2
  have hdw : payAt W lam 0 W.P.K0 - payAt W lam 1 K' ≤ lam * s * W.prod.top K := by
    show (W.prod.ω - (1 - 0) * lam) * W.prod.top K - (W.prod.ω - (1 - 1) * lam) * W.prod.top K' ≤ _
    rw [eω]
    have v1 : 33 / 100 * s - lam = lam * s := by rw [hsd]; field_simp; ring
    have v2 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 33 / 100 * s)
    have v3 : lam * s * W.prod.top K = 33 / 100 * s * W.prod.top K - lam * W.prod.top K := by rw [← v1]; ring
    rw [v3]
    linarith
  have hpost : (1 - 1 / 2 : ℝ) * (payAt W lam 0 K - payAt W lam 0 K') ≤ (1 - 1 / 2) * (lam * s * W.prod.top K) + lam * W.prod.top K / 2 := by
    show (1 - 1 / 2 : ℝ) * ((W.prod.ω - (1 - 0) * lam) * W.prod.top K - (W.prod.ω - (1 - 0) * lam) * W.prod.top K') ≤ _
    rw [eω]
    have g1 : W.prod.top K - W.prod.top K' ≤ 33 / 62 * s * W.prod.top K := by
      have h2 : W.prod.top K ≤ (1 + 33 / 62 * s) * W.prod.top K' := l2
      have h3 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 33 / 62 * s)
      linarith
    have g2 : (62 / 100 - lam) * (W.prod.top K - W.prod.top K') ≤ 33 / 100 * s * W.prod.top K := by
      have h2 := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ 62 / 100 - lam)
      have h3 : (62 / 100 - lam) * (33 / 62 * s * W.prod.top K) ≤ 33 / 100 * s * W.prod.top K := by
        have h4 := mul_le_mul_of_nonneg_right (show (62 / 100 - lam) * (33 / 62) ≤ 33 / 100 by linarith) (mul_nonneg hspos.le hY.le)
        linarith
      linarith
    have g3 : 33 / 100 * s = lam + lam * s := by rw [hsd]; field_simp; ring
    have g4 := mul_le_mul_of_nonneg_right (le_of_eq g3) hY.le
    linarith
  have hsmall : ((1 - 1 / 2 : ℝ) * (lam * s * W.prod.top K) + lam * (33 / 95) * (W.prod.top K / K) * (K - K')) * (24 / 25)
      < (1 - 0) * lam * W.prod.top K * (7 / 10 - 1 / 2) * (1 - 24 / 25) := by
    have v1 : K - K' ≤ 2 * s * K := by
      have v2 := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ 1 - 2 * s)
      have v3 : (1 - 2 * s) * ((1 + s) ^ 2 * K') ≤ K' := by
        rw [← mul_assoc]
        refine mul_le_of_le_one_left w1.le ?_
        have := mul_pos hspos hspos
        have := mul_pos this hspos
        nlinarith
      linarith
    have g3 : W.prod.top K / K * (K - K') ≤ W.prod.top K * (2 * s) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ u1, mul_assoc]
      exact mul_le_mul_of_nonneg_left v1 hY.le
    have g9 := mul_pos h0 hY
    have g7 := mul_le_mul_of_nonneg_left g3 h0.le
    have g8 := mul_le_mul_of_nonneg_left hsle g9.le
    linarith
  have hlim : Tendsto (fun T : ℕ => (lam * W.prod.top K / 2) * (24 / 25 : ℝ) ^ T) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 24 / 25) (by norm_num : (24 / 25 : ℝ) < 1)).const_mul (lam * W.prod.top K / 2)
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hlim.eventually_lt_const (show 0 < (1 - 0) * lam * W.prod.top K * (7 / 10 - 1 / 2) * (1 - 24 / 25)
      - ((1 - 1 / 2 : ℝ) * (lam * s * W.prod.top K) + lam * (33 / 95) * (W.prod.top K / K) * (K - K')) * (24 / 25) by linarith))
  refine ⟨K, K', q, Kb, max T0 1, u1, w1, hq, le_max_right _ _, ?_⟩
  intro W' z a
  refine ⟨S, hcq, hv, fun T hT => ?_⟩
  obtain ⟨c', z', a', hc', h', hs⟩ :=
    sunsetOutcome_exists S (r := VotingRulesOnMenu.majorityRule) (τ' := 1) (τ := 0) (T := T)
      h11 h00 le_rfl (fun j => continuous_apply j)
  have hTbound := hT0 T ((le_max_left _ _).trans hT)
  have lose : LifeLoss W q z a
      (sunset W (VotingRulesOnMenu.majorityRule) 1 0 T h11 h00 le_rfl (fun j => continuous_apply j))
      c' z' a' 0 := by
    have key := foresight_above_two_date S h0 (small_classes _ K q lam) (τ := 0) (τ' := 1) (K1 := K')
      (dw := lam * s * W.prod.top K) (D2 := lam * W.prod.top K / 2) (T := T) (by omega) h00 h11 one_pos
      (by rw [eα, eω]; norm_num) (by rw [hcq]; exact hv) hcq.ge (j := 0) (by simp) (hr0 0) w1 (hr1 0)
      (by positivity) hdw
      (by show (1 - W.ℓ 0) * (payAt W lam 0 W.P.K0 - payAt W lam 0 K')
          ≤ (1 - W.ℓ 0) * (lam * s * W.prod.top K) + lam * W.prod.top K / 2; exact hpost)
      (by positivity) (by
        show ((1 - W.ℓ 0) * (lam * s * W.prod.top K)
            + lam * (W.prod.α / (W.prod.α + W.prod.ω) - 0) * (W.prod.top W.P.K0 / W.P.K0) * (W.P.K0 - K')) * (24 / 25)
          + (lam * W.prod.top K / 2) * (24 / 25 : ℝ) ^ T
          < (1 - 0) * lam * W.prod.top W.P.K0 * (W.x0 0 - W.ℓ 0) * (1 - 24 / 25)
        have eθ : W.prod.α / (W.prod.α + W.prod.ω) - 0 = 33 / 95 := by rw [eα, eω]; norm_num
        rw [eθ]
        show ((1 - 1 / 2 : ℝ) * (lam * s * W.prod.top K)
            + lam * (33 / 95) * (W.prod.top K / K) * (K - K')) * (24 / 25)
          + (lam * W.prod.top K / 2) * (24 / 25 : ℝ) ^ T
          < (1 - 0) * lam * W.prod.top K * (7 / 10 - 1 / 2) * (1 - 24 / 25)
        linarith) hc'
      (sameEconomy_sunset (VotingRulesOnMenu.majorityRule) 1 0 T h11 h00 le_rfl (fun j => continuous_apply j))
      (S.sunset (VotingRulesOnMenu.majorityRule) 1 0 T h11 h00 le_rfl (fun j => continuous_apply j)) h' hs
    rwa [hcq] at key
  refine ⟨c', z', a', by rwa [hcq] at hc', h', hs, lose,
    fun hdec => claims_unmoved 1 ⟨zero_le_one, le_rfl⟩
      (VotingPower.decisive_mono
        (fun i => by show 0 ≤ (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) i; fin_cases i <;> norm_num)
        (fun j hj => ?_) hdec), rfl⟩
  have hj' := (mem_filter.1 hj).2
  have : j ≠ 0 := fun hh => lose.no_gain (hh ▸ hj')
  fin_cases j
  · exact absurd rfl this
  · simp; norm_num
  · simp; norm_num

end Towns

end CoreForesight

#print axioms CoreForesight.account
#print axioms CoreForesight.by_parts
#print axioms CoreForesight.eats_more
#print axioms CoreForesight.eats_less
#print axioms CoreForesight.Path.all_eat
#print axioms CoreForesight.Path.one
#print axioms CoreForesight.never_below
#print axioms CoreForesight.never_above
#print axioms CoreForesight.loses
#print axioms CoreForesight.Steady.levy_in
#print axioms CoreForesight.Steady.full
#print axioms CoreForesight.Steady.top_pos
#print axioms CoreForesight.Steady.ratio_falls
#print axioms CoreForesight.Steady.covers
#print axioms CoreForesight.Steady.tech
#print axioms CoreForesight.Steady.held
#print axioms CoreForesight.Steady.path
#print axioms CoreForesight.Steady.date_le
#print axioms CoreForesight.Steady.first_date
#print axioms CoreForesight.LifeLoss.no_gain
#print axioms CoreForesight.Steady.charter
#print axioms CoreForesight.rest_or_path
#print axioms CoreForesight.foresight_below
#print axioms CoreForesight.foresight_above
#print axioms CoreForesight.foresight_gains
#print axioms CoreForesight.path_exists
#print axioms CoreForesight.Steady.links
#print axioms CoreForesight.town_top
#print axioms CoreForesight.small_steady
#print axioms CoreForesight.small_classes
#print axioms CoreForesight.small_levels
#print axioms CoreForesight.heads_path
#print axioms CoreForesight.foresight_keeps_heads
#print axioms CoreForesight.foresight_keeps_heads_rule
#print axioms CoreForesight.claims_path
#print axioms CoreForesight.foresight_keeps_claims
#print axioms CoreForesight.foresight_keeps_claims_rule
#print axioms CoreForesight.below_needed_NEGATIVE
#print axioms CoreForesight.Steady.seq_path
#print axioms CoreForesight.rest_or_seq
#print axioms CoreForesight.loses_two_date
#print axioms CoreForesight.rest_or_two_date
#print axioms CoreForesight.rest_or_two_date_eventually
#print axioms CoreForesight.LifeLoss_self_NEGATIVE
#print axioms CoreForesight.two_date_zero_NEGATIVE
#print axioms CoreForesight.first_date_gain_NEGATIVE
#print axioms CoreForesight.SeqPath.all_eat
#print axioms CoreForesight.SeqPath.one
#print axioms CoreForesight.seq_never_below
#print axioms CoreForesight.seq_never_above
#print axioms CoreForesight.Steady.resAt_eq
#print axioms CoreForesight.Steady.retAt_mul
#print axioms CoreForesight.Steady.resAt_mono
#print axioms CoreForesight.Steady.retAt_le_of_le
#print axioms CoreForesight.Steady.payAt_mono
#print axioms CoreForesight.Steady.seq_path_full
#print axioms CoreForesight.seq_path_exists
#print axioms CoreForesight.seq_barrier_below
#print axioms CoreForesight.seq_barrier_above_of_step
#print axioms CoreForesight.seq_barrier_above
#print axioms CoreForesight.foresight_below_two_date
#print axioms CoreForesight.foresight_above_two_date
#print axioms CoreForesight.heads_two_date
#print axioms CoreForesight.claims_two_date
#print axioms CoreForesight.payAt_jump
#print axioms CoreForesight.step_iff_slack
#print axioms CoreForesight.step_of_not_rise
#print axioms CoreForesight.step_fails_at_rise_NEGATIVE
#print axioms CoreForesight.sunset_step_iff
#print axioms CoreForesight.pinned_split
#print axioms CoreForesight.sunsetOutcome_pinned_NEGATIVE
#print axioms CoreForesight.sunsetOutcome_ballot
#print axioms CoreForesight.exists_pos_le_all
#print axioms CoreForesight.seq_above_window
#print axioms CoreForesight.sameEconomy_other
#print axioms CoreForesight.retAt_same
#print axioms CoreForesight.payAt_same
#print axioms CoreForesight.classes_same
#print axioms CoreForesight.sameEconomy_sunset
#print axioms CoreForesight.Steady.sunset
#print axioms CoreForesight.Steady.retAt_le_of_τ_le
#print axioms CoreForesight.Steady.payAt_le_of_τ_le
#print axioms CoreForesight.rest_or_two_date_window
#print axioms CoreForesight.seq_barrier_above_window
#print axioms CoreForesight.foresight_below_window
#print axioms CoreForesight.sunsetOutcome_exists
#print axioms CoreForesight.heads_charter_two_date
#print axioms CoreForesight.claims_charter_two_date
