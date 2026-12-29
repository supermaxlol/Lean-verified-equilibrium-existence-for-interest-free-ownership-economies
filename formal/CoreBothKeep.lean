/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGapHolds

/-!
# Two first charters that keep themselves

`CoreFirstCharter` has a first rule that keeps itself for good, for owners who never work and workers who never save. Here everybody works and may save. An economy at rest, with financing open.

## PROVED

- `both_charters_keep`, the main result. Three households at yearly numbers, with the same people, technology, patience, work and first **parts** of all claims. In a town that votes by claims, the levy falls on work at every
  node and the rule keeps itself. In a town that votes by heads, the levy falls on claims at every node and the rule keeps itself.
- `below_no_gain`: whoever holds less than its part of the work gains from no path that moves the levy to work, however it plans its claims anew. It may hold nothing.
- `above_no_gain`: the other direction. It is sharper than `CoreGapHolds.firm_no_gain`, but only at rest.
- `two_thirds_keep`: in the economy of `CoreGapHolds.gap_witness`, 67% of all claims is enough for half of the work, in place of 70%.
- `node_above`, `node_below`: the one inequality at a node, in each direction. `account_closes`: what they add up to.

## The conditions

Let `G` be the gap in claims, `ρ` the return beyond wear and capital, `e` the meal, `σ` the curvature, and `b` the most that a claim gains or loses at a node when the levy moves.

- Below: `b e ≤ σ ρ² G`. One inequality, with no small number in it. It uses that the curvature is at least one (Bernoulli).
- Above: one inequality too, asked for a plan that has sold everything.

Both are enough. Neither is shown to be needed.

## How

A voter below its part of the work gains from a levy moved to work only once it holds **more** than that part. It has to buy its way up first. Let `y` be how far a plan is above. The account of `CoreGapHolds` runs in the loss
that curvature takes from eating `ρ y` more, not in a square, because `y` has no top. At the far end the account is at most what the plan still holds, and that is what the household gave up for it.

## Limits

- **The two towns do not have the same amount of capital.** Each is where it rests. The levy on claims lowers what a claim gives, so the town that votes by heads has less. This compares two towns at rest. It is not one town that
  chooses its first rule, and it does not show what happens on the way after a change of the rule.
- **The majority eats less at rest under its own rule than in the other town.** Voters take prices and capital as given, so they don't count this. The levy on claims lowers capital, and wages fall with it. So the theorem says who keeps
  the rule, not that anybody is better off with it. `CoreLockCost` has the meals.
- No shocks and no closures. Prices, capital, capacity and investment are given to the voter, as in `CoreRuleKeepsItself`. The vote on new compute is not counted.
- Everybody's part of all claims stays what it was, in both towns. So the first rule decides who bears the levy and how much there is, not who owns which part.
- In the economy of `two_thirds_keep`, between 50.002% and 67% is **OPEN**.
-/

namespace CoreBothKeep

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CrraGeneralSigma CorePriceWhenShut CoreRuleKeepsItself
open CompleteLoopTreeRangeInfinite (ich ipar_ich dat dat_succ crraE crraE_eq)
open CorePartPrices (eatN)
open CoreOneWhenUnlike (odds)

universe u

/-! ## What curvature takes from a change -/

/-- **The loss**: how much less a change `e` of a meal `c` is worth than `e` itself, in units of the meal. -/
noncomputable def loss (σ c e : ℝ) : ℝ := e - c ^ σ * (crraUtility σ (c + e) - crraUtility σ c)

theorem loss_zero (σ c : ℝ) : loss σ c 0 = 0 := by unfold loss; rw [add_zero]; ring

/-- The loss lies above its tangents. -/
theorem loss_tangent {σ c e e0 : ℝ} (hσ : 1 < σ) (hc : 0 < c) (h : 0 < c + e) (h0 : 0 < c + e0) :
    loss σ c e0 + (1 - ((c + e0) / c) ^ (-σ)) * (e - e0) ≤ loss σ c e := by
  have h1 := (crra_supergradient_general (one_pos.trans hσ) hσ.ne' h0).2 _ h
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hc σ).le
  have e1 : ((c + e0) / c) ^ (-σ) = c ^ σ * (c + e0) ^ (-σ) := by
    rw [Real.div_rpow h0.le hc.le, Real.rpow_neg hc.le, div_inv_eq_mul, mul_comm]
  unfold loss
  rw [e1]
  linarith

theorem loss_nonneg {σ c e : ℝ} (hσ : 1 < σ) (hc : 0 < c) (h : 0 < c + e) : 0 ≤ loss σ c e := by
  have := loss_tangent hσ hc h (e0 := 0) (by linarith)
  rw [loss_zero, add_zero, div_self hc.ne', Real.one_rpow] at this
  linarith

theorem loss_le {σ c e : ℝ} (hσ : 1 < σ) (hc : 0 < c) (h : 0 ≤ e) : loss σ c e ≤ e := by
  have := mul_nonneg (Real.rpow_pos_of_pos hc σ).le (sub_nonneg.2 (CompleteLoopTreeRange.crra_mono (σ := σ) (by linarith) hσ.ne' hc (by linarith : c ≤ c + e)))
  unfold loss
  linarith

/-- **One node, for a plan above the part of the work (PROVED).** `y` comes in above it and `y'` goes out above it. -/
theorem node_above {σ c ρ G D y y' e : ℝ} (hσ : 1 < σ) (hc : 0 < c) (hρ : 0 < ρ) (hG : 0 ≤ G) (hgap : D * c ≤ σ * ρ ^ 2 * G)
    (hy : 0 ≤ y) (hy' : 0 ≤ y') (he : 0 < c + e) (h : (1 + ρ + D) * y + ρ * G ≤ y' + e) :
    D * y ≤ loss σ c e + (loss σ c (ρ * y') / ρ - (1 + ρ) * (loss σ c (ρ * y) / ρ)) := by
  have p0 : 0 < c + ρ * y := by positivity
  have t1 := loss_tangent hσ hc he p0
  have t2 := loss_tangent hσ hc (show 0 < c + ρ * y' by positivity) p0
  set B := ((c + ρ * y) / c) ^ σ with hB
  have hB1 : 1 + σ * (ρ * y / c) ≤ B := by
    have := one_add_mul_self_le_rpow_one_add (s := ρ * y / c) (by linarith [show 0 ≤ ρ * y / c by positivity]) hσ.le
    rwa [show 1 + ρ * y / c = (c + ρ * y) / c by field_simp] at this
  have hB0 : 0 < B := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.rpow_neg (by positivity), ← hB] at t1 t2
  have hs : 0 ≤ 1 - B⁻¹ := by
    have : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [show 0 ≤ σ * (ρ * y / c) by positivity])
    linarith
  have k1 : D * y ≤ (1 - B⁻¹) * (ρ * G + D * y) := by
    have h1 : ρ * G + D * y ≤ ρ * G * B := by
      have h2 := mul_le_mul_of_nonneg_left hB1 (mul_nonneg hρ.le hG)
      have h3 : D * y ≤ ρ * G * (σ * (ρ * y / c)) := by
        rw [show ρ * G * (σ * (ρ * y / c)) = σ * ρ ^ 2 * G * y / c by ring, le_div_iff₀ hc]
        have := mul_le_mul_of_nonneg_right hgap hy
        linarith
      linarith
    have h4 : (ρ * G + D * y) * B⁻¹ ≤ ρ * G := by rwa [← div_eq_mul_inv, div_le_iff₀ hB0]
    linarith
  have k2 := mul_le_mul_of_nonneg_left h hs
  have k3 := div_le_div_of_nonneg_right t2 hρ.le
  have e1 : (loss σ c (ρ * y) + (1 - B⁻¹) * (ρ * y' - ρ * y)) / ρ = loss σ c (ρ * y) / ρ + (1 - B⁻¹) * (y' - y) := by field_simp
  have e2 : (1 + ρ) * (loss σ c (ρ * y) / ρ) = loss σ c (ρ * y) / ρ + loss σ c (ρ * y) := by field_simp
  rw [e1] at k3
  rw [e2]
  linarith

/-- **One node, for a plan below the part of the work (PROVED).** It can be at most `Y` below, where it holds nothing. The condition is asked at `Y` alone. -/
theorem node_below {σ c ρ G D b Y y y' e : ℝ} (hσ : 1 < σ) (hc : 0 < c) (hρ : 0 < ρ) (hG : 0 < G) (hD : 0 ≤ D) (hDb : D ≤ b) (hY : 0 < Y) (hYc : ρ * Y < c)
    (hgap : (1 - ρ * Y / c) ^ σ ≤ 1 - b * Y / (ρ * G)) (hy : 0 ≤ y) (hyY : y ≤ Y) (hyY' : y' ≤ Y) (he : 0 < c + e)
    (h : (1 + ρ - D) * y + ρ * G + e ≤ y') :
    D * y ≤ loss σ c e + (loss σ c (-(ρ * y')) / ρ - (1 + ρ) * (loss σ c (-(ρ * y)) / ρ)) := by
  have q0 : ρ * y ≤ ρ * Y := mul_le_mul_of_nonneg_left hyY hρ.le
  have q1 : ρ * y' ≤ ρ * Y := mul_le_mul_of_nonneg_left hyY' hρ.le
  have p0 : 0 < c + -(ρ * y) := by linarith
  have t1 := loss_tangent hσ hc he p0
  have t2 := loss_tangent hσ hc (show 0 < c + -(ρ * y') by linarith) p0
  have hρG : 0 < ρ * G := mul_pos hρ hG
  set B := ((c + -(ρ * y)) / c) ^ σ with hB
  have hB0 : 0 < B := Real.rpow_pos_of_pos (div_pos p0 hc) _
  -- the condition at the end gives it on the way, since the power is convex
  have hB1 : B ≤ 1 - b * y / (ρ * G) := by
    set t := y / Y with ht
    have ht0 : 0 ≤ t := div_nonneg hy hY.le
    have ht1 : t ≤ 1 := (div_le_one hY).2 hyY
    have hyt : y = t * Y := by rw [ht, div_mul_cancel₀ _ hY.ne']
    have h1 := (convexOn_rpow hσ.le).2 (x := 1 - ρ * Y / c) (y := 1) (Set.mem_Ici.2 (by rw [sub_nonneg, div_le_one hc]; exact hYc.le)) (Set.mem_Ici.2 zero_le_one)
      ht0 (sub_nonneg.2 ht1) (by ring)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at h1
    have e1 : t * (1 - ρ * Y / c) + (1 - t) = (c + -(ρ * y)) / c := by rw [hyt]; field_simp; ring
    rw [e1, ← hB] at h1
    have h2 := mul_le_mul_of_nonneg_left hgap ht0
    have e2 : b * y / (ρ * G) = t * (b * Y / (ρ * G)) := by rw [hyt]; ring
    rw [e2]; linarith
  rw [Real.rpow_neg (div_pos p0 hc).le, ← hB] at t1 t2
  have hDy : D * y ≤ b * y := mul_le_mul_of_nonneg_right hDb hy
  have hb : 0 ≤ b * y := (mul_nonneg hD hy).trans hDy
  have hB2 : ρ * G * B ≤ ρ * G - D * y := by
    have := mul_le_mul_of_nonneg_left hB1 hρG.le
    rw [mul_sub, mul_div_cancel₀ _ hρG.ne'] at this
    linarith
  have hs : 0 ≤ B⁻¹ - 1 := by
    have : 1 ≤ B⁻¹ := (one_le_inv₀ hB0).2 (hB1.trans (by linarith [div_nonneg hb hρG.le]))
    linarith
  have k1 : D * y ≤ (B⁻¹ - 1) * (ρ * G - D * y) := by
    have h4 : ρ * G ≤ (ρ * G - D * y) * B⁻¹ := by rwa [← div_eq_mul_inv, le_div_iff₀ hB0]
    linarith
  have k2 := mul_le_mul_of_nonneg_left h hs
  have k3 := div_le_div_of_nonneg_right t2 hρ.le
  have e1 : (loss σ c (-(ρ * y)) + (1 - B⁻¹) * (-(ρ * y') - -(ρ * y))) / ρ = loss σ c (-(ρ * y)) / ρ + (B⁻¹ - 1) * (y' - y) := by
    field_simp; ring
  have e2 : (1 + ρ) * (loss σ c (-(ρ * y)) / ρ) = loss σ c (-(ρ * y)) / ρ + loss σ c (-(ρ * y)) := by field_simp
  rw [e1] at k3
  rw [e2]
  linarith

/-! ## A household at rest -/

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

variable (W c z a) in
/-- **At rest**, as `i` sees it: financing is open, and capital `K`, the return `1 + ρ`, the claims `A` and the meal `e` of `i` never change. The return is worth its patience. -/
structure Rests (i : I) (K ρ A e : ℝ) : Prop where
  opened : ∀ n, W.kap n = 1
  ret : ∀ n, W.r c z n = 1 + ρ
  worth : W.P.β i * (1 + ρ) = 1
  gives : 0 < ρ
  capital : 0 < K
  all : ∀ n, kN (W.full c) plain z n = K
  next : ∀ n, z n 0 = K
  start : W.x0 i * W.P.K0 = A
  holds : ∀ n, a i n = A
  some_claims : 0 ≤ A
  eats : ∀ n, eatN W c z a i n = e
  meal : 0 < e

/-- **The account at rest (PROVED).** `φ` weighs what a plan carries, and gives nothing to what `i` carries in force. If at every node the other path is paid by the loss and the account, `i` gains nothing. -/
theorem account_closes (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {i : I} {K ρ A e : ℝ} (h : Rests W c z a i K ρ A e)
    {t : IHist S → ℝ} {φ : ℝ → ℝ} (h0 : φ A = 0) {B : ℝ} (hB : ∀ x, 0 ≤ x → φ x ≤ x + B)
    (hn : ∀ p, Limits (W.house c) i p → (∀ m, 0 < cN (W.house c) (W.r c (withSplit z t)) (W.y c (withSplit z t)) i p m) → ∀ m,
      let g := cN (W.house c) (W.r c (withSplit z t)) (W.y c (withSplit z t)) i p m - e
      g - loss (W.σ i) e g ≤ ((1 + ρ) * (ain (W.house c) i p m - A) - (p m - A)) + (φ (p m) - (1 + ρ) * φ (ain (W.house c) i p m)))
    {n0 : IHist S} : ¬ PathGains W c z a i n0 t := by
  rintro ⟨p, h1, -, h3, η, hη, h4⟩
  have hσ := b.σ_gt_one i
  have he := h.meal
  have hβ := b.reg.β_pos i
  set d : IHist S → ℝ := fun m => cN (W.house c) (W.r c (withSplit z t)) (W.y c (withSplit z t)) i p m with hd
  set f : IHist S → ℝ := fun m => φ (p m) - (p m - A) with hf
  have hu : 0 < e ^ (-W.σ i) := Real.rpow_pos_of_pos he _
  have hπ : ∀ m, 0 < odds W i m := fun m => mul_pos (pow_pos hβ _) (ho.pr_pos m)
  have hin : ∀ m, inn f m = φ (ain (W.house c) i p m) - (ain (W.house c) i p m - A) := fun m => by
    unfold inn
    rcases hm : ipar m with _ | j
    · rw [CoreReads.ain_root hm, h.start, h0]; ring
    · rw [CoreReads.ain_next hm]
  have htele := tele (μ := odds W i) (ρ := fun _ => 1 + ρ) (m := fun _ => 1) (f := f) fun n => by
    have e1 : ∑ s, odds W i (ich n s) * (1 + ρ) = W.P.β i ^ n.1 * (W.P.β i * (1 + ρ)) * ∑ s, W.pr (ich n s) := by
      rw [mul_sum]
      refine sum_congr rfl fun s _ => ?_
      show W.P.β i ^ (n.1 + 1) * _ * _ = _
      rw [pow_succ]; ring
    rw [e1, h.worth, ho.pr_sum]
    show W.P.β i ^ n.1 * W.pr n * 1 = _
    ring
  have hnode : ∀ m, odds W i m * crraUtility (W.σ i) (d m) ≤ odds W i m * crraUtility (W.σ i) e
      - e ^ (-W.σ i) * (odds W i m * ((1 + ρ) * inn f m - 1 * f m)) := fun m => by
    have k1 : d m - e - loss (W.σ i) e (d m - e) ≤ ((1 + ρ) * (ain (W.house c) i p m - A) - (p m - A)) + (φ (p m) - (1 + ρ) * φ (ain (W.house c) i p m)) :=
      hn p h1 h3 m
    have k2 : d m - e - loss (W.σ i) e (d m - e) = e ^ W.σ i * (crraUtility (W.σ i) (d m) - crraUtility (W.σ i) e) := by
      unfold loss; rw [add_sub_cancel]; ring
    rw [k2] at k1
    have k3 := mul_le_mul_of_nonneg_left k1 (mul_pos (hπ m) hu).le
    have k4 : e ^ (-W.σ i) * e ^ W.σ i = 1 := by rw [← Real.rpow_add he]; simp
    have k5 : odds W i m * e ^ (-W.σ i) * (e ^ W.σ i * (crraUtility (W.σ i) (d m) - crraUtility (W.σ i) e))
        = odds W i m * (crraUtility (W.σ i) (d m) - crraUtility (W.σ i) e) := by linear_combination odds W i m * (crraUtility (W.σ i) (d m) - crraUtility (W.σ i) e) * k4
    rw [k5] at k3
    rw [hin, hf]
    linarith
  have hprsum : ∀ T, dat T W.pr = 1 := fun T => by
    induction T with
    | zero => unfold dat; rw [sum_congr rfl fun v _ => ho.pr_root v]; simp
    | succ T ih => rw [dat_succ]; simpa only [ho.pr_sum] using ih
  have hsum : ∀ T, valN (W.at c (withSplit z t) (W.y c (withSplit z t))) 0 i p (T + 1)
      ≤ valN (W.at c z (W.y c z)) 0 i (a i) (T + 1) + e ^ (-W.σ i) * (A + B) * W.P.β i ^ T := fun T => by
    have e1 : valN (W.at c (withSplit z t) (W.y c (withSplit z t))) 0 i p (T + 1) = dsum (T + 1) fun m => odds W i m * crraUtility (W.σ i) (d m) := by
      unfold valN
      refine congrArg _ (funext fun m => ?_)
      show odds W i m * crraE (W.σ i) (d m) = _
      rw [crraE_eq (h3 m)]
    have e2 : valN (W.at c z (W.y c z)) 0 i (a i) (T + 1) = dsum (T + 1) fun m => odds W i m * crraUtility (W.σ i) e := by
      unfold valN
      refine congrArg _ (funext fun m => ?_)
      show odds W i m * crraE (W.σ i) (eatN W c z a i m) = _
      rw [h.eats, crraE_eq he]
    rw [e1, e2]
    have h5 : dsum (T + 1) (fun m => odds W i m * crraUtility (W.σ i) (d m)) ≤ dsum (T + 1) (fun m => odds W i m * crraUtility (W.σ i) e)
        - e ^ (-W.σ i) * dsum (T + 1) fun m => odds W i m * ((1 + ρ) * inn f m - 1 * f m) := by
      unfold dsum
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun s _ => ?_
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_le_sum fun u _ => hnode ⟨s, u⟩
    rw [htele] at h5
    have h6 : dat T (fun n => odds W i n * 1 * f n) ≤ (A + B) * W.P.β i ^ T := by
      have h7 : dat T (fun n => odds W i n * 1 * f n) ≤ (A + B) * W.P.β i ^ T * dat T W.pr := by
        unfold dat
        rw [mul_sum]
        refine sum_le_sum fun u _ => ?_
        have h8 := mul_le_mul_of_nonneg_left (show f ⟨T, u⟩ ≤ A + B by linarith [hB _ (h1 ⟨T, u⟩).1]) (hπ ⟨T, u⟩).le
        have h9 : odds W i (⟨T, u⟩ : IHist S) = W.P.β i ^ T * W.pr ⟨T, u⟩ := rfl
        rw [h9] at h8
        show odds W i (⟨T, u⟩ : IHist S) * 1 * f ⟨T, u⟩ ≤ _
        rw [h9]
        linarith
      rwa [hprsum, mul_one] at h7
    have h10 := mul_le_mul_of_nonneg_left h6 hu.le
    linarith
  have hlim : Tendsto (fun N => e ^ (-W.σ i) * (A + B) * W.P.β i ^ (N - 1)) atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le (b.β_lt_one i)).const_mul (e ^ (-W.σ i) * (A + B))
  obtain ⟨N, h5, h8, hN⟩ := (h4.and_eventually ((hlim.eventually_lt_const hη).and (eventually_ge_atTop 1))).exists
  obtain ⟨T, rfl⟩ : ∃ T, N = T + 1 := ⟨N - 1, by omega⟩
  have := hsum T
  rw [Nat.add_sub_cancel] at h8
  linarith

omit [Fintype S] in
/-- What `i` eats more under other splits. `D` is what a claim gives up at the node. -/
theorem more_eaten [W.Plain] {i : I} {K ρ A e : ℝ} (h : Rests W c z a i K ρ A e) (t p : IHist S → ℝ) (m : IHist S) :
    cN (W.house c) (W.r c (withSplit z t)) (W.y c (withSplit z t)) i p m - e
      = (1 + ρ) * (ain (W.house c) i p m - A) - (p m - A)
        + (t m - z m 2) * (W.lam m * yN (W.full c) plain z m) / K * (W.ℓ i * K - ain (W.house c) i p m) := by
  have e1 := h.eats m
  have hA : ain (W.house c) i (a i) m = A := by
    rcases hm : ipar m with _ | j
    · rw [CoreReads.ain_root hm, h.start]
    · rw [CoreReads.ain_next hm, h.holds]
  have e2 : W.r c z m * ain (W.house c) i (a i) m + W.y c z i m - a i m = e := e1
  rw [hA, h.ret, h.holds] at e2
  show W.r c (withSplit z t) m * _ + W.y c (withSplit z t) i m - p m - e = _
  rw [ret_split, pay_split, h.ret, h.all, VInf.Plain.lab, ← e2]
  have := h.capital.ne'
  field_simp
  ring

/-- **Below the part of the work, nobody gains from a path that moves the levy to work (PROVED).** At rest. `i` holds at most the part `ℓ` of all claims, zero included. `b` is the most that a claim can gain at a node. The one condition
is `b e ≤ σ ρ² G`, with `G` the gap in claims. It uses that the curvature is at least one. -/
theorem below_no_gain [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hl : ∀ n, NodeLinks (W.full c) z a n)
    {i : I} {K ρ A e β : ℝ} (h : Rests W c z a i K ρ A e) (hx : A ≤ W.ℓ i * K)
    (hβ : ∀ n, (z n 2 - W.lo n) * (W.lam n * yN (W.full c) plain z n) / K ≤ β) (hgap : β * e ≤ W.σ i * ρ ^ 2 * (W.ℓ i * K - A))
    {n0 : IHist S} {t : IHist S → ℝ} (ht : ∀ m, 0 < W.lam m → t m ≤ z m 2) (ht' : ∀ m, W.lo m ≤ t m) : ¬ PathGains W c z a i n0 t := by
  have hσ := b.σ_gt_one i
  have he := h.meal
  have hρ := h.gives
  set φ : ℝ → ℝ := fun x => loss (W.σ i) e (ρ * max 0 (x - W.ℓ i * K)) / ρ with hφ
  have hL : 0 ≤ W.ℓ i * K := h.some_claims.trans hx
  refine account_closes b ho h (φ := φ) (B := 0) ?_ (fun x hx0 => ?_) fun p hp hpc m => ?_
  · simp only [hφ]; rw [max_eq_left (by linarith), mul_zero, loss_zero, zero_div]
  · simp only [hφ]
    have h1 := loss_le hσ he (mul_nonneg hρ.le (le_max_left 0 (x - W.ℓ i * K)))
    have h2 := div_le_div_of_nonneg_right h1 hρ.le
    rw [mul_div_cancel_left₀ _ hρ.ne'] at h2
    have h3 : max 0 (x - W.ℓ i * K) ≤ x := max_le hx0 (by linarith)
    linarith
  · intro g
    have hg : g = _ := more_eaten h t p m
    set X := ain (W.house c) i p m with hX
    set D := (z m 2 - t m) * (W.lam m * yN (W.full c) plain z m) / K with hD
    have hY : 0 < yN (W.full c) plain z m := b.mreg.Y_pos (hl m).room (hl m).owned.1
    have hD0 : 0 ≤ D := by
      refine div_nonneg ?_ h.capital.le
      rcases (ho.lam_nonneg m).eq_or_lt with h1 | h1
      · rw [← h1, zero_mul, mul_zero]
      · exact mul_nonneg (sub_nonneg.2 (ht m h1)) (mul_pos h1 hY).le
    have hDβ : D ≤ β := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [ht' m])
      (mul_nonneg (ho.lam_nonneg m) hY.le)) h.capital.le).trans (hβ m)
    have hg2 : g = (1 + ρ) * (X - A) - (p m - A) + D * (X - W.ℓ i * K) := by rw [hg, hD]; ring
    have hpos : 0 < e + g := by
      have := hpc m
      show 0 < e + (_ - e)
      rwa [add_sub_cancel]
    set y := max 0 (X - W.ℓ i * K) with hy
    set y' := max 0 (p m - W.ℓ i * K) with hy'
    have hy0 : 0 ≤ y := le_max_left _ _
    have hy0' : 0 ≤ y' := le_max_left _ _
    have key : D * y ≤ loss (W.σ i) e g + (loss (W.σ i) e (ρ * y') / ρ - (1 + ρ) * (loss (W.σ i) e (ρ * y) / ρ)) := by
      rcases hy0.eq_or_lt with h1 | h1
      · rw [← h1, mul_zero, mul_zero, loss_zero, zero_div, mul_zero]
        have := loss_nonneg hσ he hpos
        have := div_nonneg (loss_nonneg hσ he (show 0 < e + ρ * y' by positivity)) hρ.le
        linarith
      · have h2 : y = X - W.ℓ i * K := by
          rcases max_cases 0 (X - W.ℓ i * K) with h3 | h3
          · exact absurd h1 (by rw [hy, h3.1]; exact lt_irrefl _)
          · exact h3.1
        refine node_above hσ he hρ (G := W.ℓ i * K - A) (by linarith)
          ((mul_le_mul_of_nonneg_right hDβ he.le).trans hgap) hy0 hy0' hpos ?_
        have h4 : p m - W.ℓ i * K ≤ y' := le_max_right _ _
        rw [hg2, h2]
        linarith
    have h5 : D * (X - W.ℓ i * K) ≤ D * y := mul_le_mul_of_nonneg_left (le_max_right _ _) hD0
    show g - loss (W.σ i) e g ≤ _ + (loss (W.σ i) e (ρ * y') / ρ - (1 + ρ) * (loss (W.σ i) e (ρ * y) / ρ))
    linarith

/-- **Above the part of the work, nobody gains from a path that moves the levy to claims (PROVED).** At rest, and sharper than `CoreGapHolds.firm_no_gain`. The condition is one inequality, asked for a plan that has sold everything. -/
theorem above_no_gain [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hl : ∀ n, NodeLinks (W.full c) z a n)
    {i : I} {K ρ A e β : ℝ} (h : Rests W c z a i K ρ A e) (hℓ : 0 < W.ℓ i) (hx : W.ℓ i * K < A) (hlow : ρ * (W.ℓ i * K) < e)
    (hβ : ∀ n, (W.hi n - z n 2) * (W.lam n * yN (W.full c) plain z n) / K ≤ β)
    (hgap : (1 - ρ * (W.ℓ i * K) / e) ^ W.σ i ≤ 1 - β * (W.ℓ i * K) / (ρ * (A - W.ℓ i * K)))
    {n0 : IHist S} {t : IHist S → ℝ} (ht : ∀ m, 0 < W.lam m → z m 2 ≤ t m) (ht' : ∀ m, t m ≤ W.hi m) : ¬ PathGains W c z a i n0 t := by
  have hσ := b.σ_gt_one i
  have he := h.meal
  have hρ := h.gives
  set Y := W.ℓ i * K with hYd
  have hY0 : 0 < Y := mul_pos hℓ h.capital
  set φ : ℝ → ℝ := fun x => loss (W.σ i) e (-(ρ * max 0 (Y - x))) / ρ with hφ
  have hcap : ∀ x, 0 ≤ x → max 0 (Y - x) ≤ Y := fun x hx0 => max_le hY0.le (by linarith)
  have hin : ∀ x, 0 ≤ x → 0 < e + -(ρ * max 0 (Y - x)) := fun x hx0 => by linarith [mul_le_mul_of_nonneg_left (hcap x hx0) hρ.le]
  -- the loss is bounded, since what is sold is
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, 0 ≤ x → φ x ≤ B := by
    refine ⟨e ^ W.σ i * (crraUtility (W.σ i) e - crraUtility (W.σ i) (e - ρ * Y)) / ρ, fun x hx0 => ?_⟩
    have h1 := CompleteLoopTreeRange.crra_mono (σ := W.σ i) (by linarith) hσ.ne' (show 0 < e - ρ * Y by linarith)
      (show e - ρ * Y ≤ e + -(ρ * max 0 (Y - x)) by linarith [mul_le_mul_of_nonneg_left (hcap x hx0) hρ.le])
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos he (W.σ i)).le
    refine div_le_div_of_nonneg_right ?_ hρ.le
    unfold loss
    have := mul_nonneg hρ.le (le_max_left 0 (Y - x))
    linarith
  refine account_closes b ho h (φ := φ) (B := B) ?_ (fun x hx0 => by linarith [hB x hx0]) fun p hp hpc m => ?_
  · simp only [hφ]; rw [max_eq_left (by linarith), mul_zero, neg_zero, loss_zero, zero_div]
  · intro g
    have hg : g = _ := more_eaten h t p m
    set X := ain (W.house c) i p m with hX
    set D := (t m - z m 2) * (W.lam m * yN (W.full c) plain z m) / K with hD
    have hY : 0 < yN (W.full c) plain z m := b.mreg.Y_pos (hl m).room (hl m).owned.1
    have hX0 : 0 ≤ X := by
      rcases hm : ipar m with _ | j
      · rw [hX, CoreReads.ain_root hm, h.start]; exact h.some_claims
      · rw [hX, CoreReads.ain_next hm]; exact (hp j).1
    have hD0 : 0 ≤ D := by
      refine div_nonneg ?_ h.capital.le
      rcases (ho.lam_nonneg m).eq_or_lt with h1 | h1
      · rw [← h1, zero_mul, mul_zero]
      · exact mul_nonneg (sub_nonneg.2 (ht m h1)) (mul_pos h1 hY).le
    have hDβ : D ≤ β := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [ht' m])
      (mul_nonneg (ho.lam_nonneg m) hY.le)) h.capital.le).trans (hβ m)
    have hpos : 0 < e + g := by
      have := hpc m
      show 0 < e + (_ - e)
      rwa [add_sub_cancel]
    set y := max 0 (Y - X) with hy
    set y' := max 0 (Y - p m) with hy'
    have hy0 : 0 ≤ y := le_max_left _ _
    have key : D * y ≤ loss (W.σ i) e g + (loss (W.σ i) e (-(ρ * y')) / ρ - (1 + ρ) * (loss (W.σ i) e (-(ρ * y)) / ρ)) := by
      rcases hy0.eq_or_lt with h1 | h1
      · rw [← h1, mul_zero, mul_zero, neg_zero, loss_zero, zero_div, mul_zero]
        have := loss_nonneg hσ he hpos
        have : 0 ≤ loss (W.σ i) e (-(ρ * y')) / ρ := div_nonneg (loss_nonneg hσ he (hin (p m) (hp m).1)) hρ.le
        linarith
      · have h2 : y = Y - X := by
          rcases max_cases 0 (Y - X) with h3 | h3
          · exact absurd h1 (by rw [hy, h3.1]; exact lt_irrefl _)
          · exact h3.1
        refine node_below hσ he hρ (G := A - Y) (by linarith) hD0 hDβ hY0 hlow hgap hy0 (hcap X hX0) (hcap (p m) (hp m).1) hpos ?_
        have h4 : Y - p m ≤ y' := le_max_right _ _
        rw [hg, h2]
        linarith
    have h5 : D * (Y - X) ≤ D * y := mul_le_mul_of_nonneg_left (le_max_right _ _) hD0
    show g - loss (W.σ i) e g ≤ _ + (loss (W.σ i) e (-(ρ * y')) / ρ - (1 + ρ) * (loss (W.σ i) e (-(ρ * y)) / ρ))
    linarith

/-- **When a decisive group has nobody who gains, the rule keeps itself (PROVED).** -/
theorem keeps_of_none (b : VoteBase W.toVData lbar) (hv : W.VoteEq c z a) (hl : ∀ n, NodeLinks (W.full c) z a n) {G : Finset I}
    (hdec : ∀ n, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G)
    (hno : ∀ i ∈ G, ∀ n t, PathFrom W z n t → ¬ PathGains W c z a i n t) : KeepsItself W c z a := fun n t ht ⟨H, hH, hg⟩ => by
  obtain ⟨i, hiG, hiH⟩ := decisive_meet ((W.rl n).weights_nonneg _ (part_nonneg b hv hl n)) (W.keep.quota b.quota n) (hdec n) hH
  exact hno i hiG n t ht (hg i hiH)

/-! ## Two towns at yearly numbers -/

section Witness

open CompleteLoopLongShareWorkers CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopVoteMarket CoreFirstCharter

/-- The yearly technology with three households of patience `0.96`, first capital `K` and compute `q`. -/
noncomputable def townP (K q : ℝ) : CanonicalPrimitives (Fin 3) (Fin 1) (Fin 1) := { threeP (fun _ => false) q (24 / 25) with K0 := K }

theorem townP_regular {K q : ℝ} (hK : 0 < K) (hq : 0 < q) : Regular (townP K q) :=
  { threeP_regular (o := fun _ => false) (b := 24 / 25) hq (by norm_num) with K0_pos := hK }

/-- **The town.** Three households who all work and may all save, with patience `0.96` and curvature two. The first does half of the work and starts with 70% of all claims. The other two do a quarter of the work each and start with
15% each. The levy is 1% of output, and its whole split is on the ballot. `r` is the voting rule. -/
noncomputable def townW (r : VotingRulesOnMenu.VotingRule (Fin 3)) (K q : ℝ) : VInf Unit (Fin 3) (Fin 1) (Fin 1) where
  P := townP K q
  x0 := ![7 / 10, 3 / 20, 3 / 20]
  σ := fun _ => 2
  ℓ := ![1 / 2, 1 / 4, 1 / 4]
  prod := fixedL (townP K q)
  work := fun _ _ _ => 0
  dc := 0
  bc := 100
  tlo := 0
  thi := 1
  rule := r
  lam := fun _ => 1 / 100
  kap := fun _ => 1
  pr := fun _ => 1

instance (r : VotingRulesOnMenu.VotingRule (Fin 3)) (K q : ℝ) : (townW r K q).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem townW_base {r : VotingRulesOnMenu.VotingRule (Fin 3)} {K q : ℝ} (hK : 0 < K) (hq : 0 < q) (hr : 1 / 2 ≤ r.quota)
    (hc : ∀ j, Continuous fun x => r.weights x j) : VoteBase (townW r K q).toVData (1 / 50) where
  reg := townP_regular hK hq
  mreg := fixedL_reg (townP_regular hK hq) (by norm_num [townP, threeP, scarceP, ordP])
  top := fixedL_top (townP_regular hK hq) (by norm_num [townP, threeP, scarceP, ordP])
  β_lt_one := fun _ => by show (24 / 25 : ℝ) < 1; norm_num
  σ_gt_one := fun _ => by show (1 : ℝ) < 2; norm_num
  ℓ_nonneg := fun j => by show 0 ≤ (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j; fin_cases j <;> norm_num
  ℓ_sum := by show ∑ j, (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j = 1; norm_num [Fin.sum_univ_three]
  δ_pos := by norm_num [townW, townP, threeP, scarceP, ordP]
  δ_lt_one := by norm_num [townW, townP, threeP, scarceP, ordP]
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := zero_le_one
  thi_le_one := le_rfl
  cap_ok := by norm_num [townW, townP, fixedL, threeP, scarceP, ordP]
  wage_ok := by norm_num [townW, townP, fixedL, threeP, scarceP, ordP]
  x0_nonneg := fun j => by show 0 ≤ (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j; fin_cases j <;> norm_num
  x0_sum := by show ∑ j, (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j = 1; norm_num [Fin.sum_univ_three]
  able := fun j => Or.inl (by show 0 < (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j; fin_cases j <;> norm_num)
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K' _ _ => by
    show ∑ _j : Fin 3, (0 : ℝ) = (1 - (townP K q).α - (townP K q).γ - (1 - (townP K q).α - (townP K q).γ)) * _
    simp
  dc_nonneg := le_rfl
  dc_lt_one := one_pos
  bc_pos := by show (0 : ℝ) < 100; norm_num
  quota := hr
  weights_cont := hc

theorem townW_ok (r : VotingRulesOnMenu.VotingRule (Fin 3)) (K q : ℝ) : InfOK (townW r K q) (1 / 50) 0 where
  lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 100; norm_num
  lam_le := fun _ => by show (1 / 100 : ℝ) ≤ 1 / 50; norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [townW]
  pr_pos := fun _ => one_pos
  pr_root := fun _ => rfl
  pr_sum := fun _ => by show ∑ _s : Unit, (1 : ℝ) = 1; simp

/-- There is a level of capital, with compute that is just enough, at which output is `v` for each unit of capital. -/
theorem town_level {v : ℝ} (hv : 0 < v) : ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ (fixedL (townP K q)).D K = q ∧ (fixedL (townP K q)).Y q K = v * K := by
  have h0 := townP_regular one_pos one_pos
  set A := CompleteLoopJoins.Atil (townP 1 1) with hA
  set θ := CompleteLoopJoins.theta (townP 1 1) with hθ
  have hA0 : 0 < A := CompleteLoopJoins.Atil_pos h0
  have hθ1 : θ ≠ 1 := by
    rw [hθ]; unfold CompleteLoopJoins.theta; norm_num [townP, threeP, scarceP, ordP]
  have hx0 : 0 < v / A := by positivity
  set K := (v / A) ^ (θ - 1)⁻¹ with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos hx0 _
  refine ⟨K, computeAt (townP 1 1) K, hK0, computeAt_pos h0 hK0, rfl, ?_⟩
  have e1 : (fixedL (townP K (computeAt (townP 1 1) K))).Y (computeAt (townP 1 1) K) K = A * K ^ θ := by
    rw [hA, hθ, ← CompleteLoopJoins.outY_power h0 hK0]
    show min (outY (townP 1 1) K) (bse (townP 1 1) K * computeAt (townP 1 1) K ^ (townP 1 1).γ) = _
    exact min_eq_left le_rfl
  have e2 : K ^ θ / K = v / A := by
    rw [← Real.rpow_sub_one hK0.ne', hK, ← Real.rpow_mul hx0.le, inv_mul_cancel₀ (sub_ne_zero.2 hθ1), Real.rpow_one]
  rw [div_eq_iff hK0.ne'] at e2
  rw [e1, e2]
  field_simp

/-- **The town at rest (PROVED)**, with the levy at the split `τ`, whenever nobody can carry a change from `τ`. Everybody's part of all claims is the first one at every date. -/
theorem town_rests {r : VotingRulesOnMenu.VotingRule (Fin 3)} {K q v τ : ℝ} (hK : 0 < K) (hq : 0 < q) (hr : 1 / 2 ≤ r.quota)
    (hc : ∀ j, Continuous fun x => r.weights x j) (hD : (fixedL (townP K q)).D K = q) (hY : (fixedL (townP K q)).Y q K = v * K)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (hrest : (33 / 100 - τ * (1 / 100)) * v = 73 / 600)
    (hvote : ∀ τ' ∈ Set.Icc (0 : ℝ) 1, ¬ VotingPower.Decisive (r.weights ![7 / 10, 3 / 20, 3 / 20]) r.quota
      (univ.filter fun j => 0 < (τ' - τ) * ((![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j - (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j))) :
    let W := townW r K q
    let z := still K q τ
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    VoteBase W.toVData (1 / 50) ∧ W.VoteEq q z a ∧ (∀ n, NodeLinks (W.full q) z a n) ∧ (∀ n j, xN (W.full q) plain z a n j = W.x0 j) ∧
      (∀ n, yN (W.full q) plain z n = v * K) ∧
      ∀ j, Rests W q z a j K (1 / 24) (W.x0 j * K) ((W.x0 j / 24 + W.ℓ j * ((62 / 100 - (1 - τ) * (1 / 100)) * v)) * K) := by
  intro W z a
  have b : VoteBase W.toVData (1 / 50) := townW_base hK hq hr hc
  have ho : InfOK W (1 / 50) 0 := townW_ok r K q
  have hcq : capTot W.P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : W.prod.α = 33 / 100 := by show scarceP.α = _; norm_num [scarceP, ordP]
  have eω : W.prod.ω = 62 / 100 := by show 1 - scarceP.α - scarceP.γ = _; norm_num [scarceP, ordP]
  have eδ : W.P.δ = 2 / 25 := by show scarceP.δ = _; norm_num [scarceP, ordP]
  have h := division_lasts_at (W := W) (c := q) b ho (fun _ => rfl) (l := 1 / 100) (fun _ => rfl) rfl (by rw [hcq]; exact hD.le) hcq.ge (τ := τ) hτ hvote fun j => by
    rw [hcq, eα, eδ]
    show 24 / 25 * ((33 / 100 - τ * (1 / 100)) * (fixedL (townP K q)).Y q K / K + (1 - 2 / 25)) = 1
    rw [hY, ← mul_assoc, hrest, mul_div_assoc, div_self hK.ne']; norm_num
  rw [hcq] at h
  have hv : W.VoteEq q z a := h.1
  have hl := CoreOneWhenUnlike.links_when_kept b ho rfl hcq.ge hK hv (fun _ => le_rfl) fun _ => hcq.symm
  have hkN : ∀ m, kN (W.full q) plain z m = K := fun m => by unfold kN; split <;> rfl
  have hC : ∀ m, CompleteLoopVoteTree.cap (W.full q) z m = q := fun m => by unfold CompleteLoopVoteTree.cap; split <;> [exact hcq; rfl]
  have hyN : ∀ m, yN (W.full q) plain z m = v * K := fun m => by
    show W.prod.Y (CompleteLoopVoteTree.cap (W.full q) z m) (kN (W.full q) plain z m) = _
    rw [hC, hkN]; exact hY
  have hret : ∀ m, W.r q z m = 1 + 1 / 24 := fun m => by
    have L := hl m
    have g1 : ¬ 0 < rnN (W.full q) plain z m := fun g => by
      have g2 := L.compute.2.1 g
      rw [hC, hkN] at g2
      exact absurd hD (ne_of_gt g2)
    have g2 := L.compute.1
    have g3 := L.capacity.1
    have g4 := L.capacity.2.1
    rw [topUpN_zero _ _ _ (show (W.full q).topUp = 0 from rfl), add_zero] at g4
    have g5 := CoreOneWhenUnlike.all_ret L
    have g6 : rnN (W.full q) plain z m = 0 := le_antisymm (not_lt.1 g1) g2
    rw [hkN, hyN, eα, eδ, g6, show iN (W.full q) plain z m = 0 by linarith] at g5
    refine mul_right_cancel₀ hK.ne' (g5.trans ?_)
    show (33 / 100 - τ * (1 / 100)) * (v * K) + (0 - 0) + (1 - 2 / 25) * K = _
    linear_combination K * hrest
  refine ⟨b, hv, hl, h.2, hyN, fun j => ?_⟩
  have hx0 : 0 ≤ W.x0 j := b.x0_nonneg j
  have hℓ : 0 < W.ℓ j := by show 0 < (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j; fin_cases j <;> norm_num
  have hv0 : 0 < v := pos_of_mul_pos_right (by rw [hrest]; norm_num) (by linarith [hτ.2] : (0 : ℝ) ≤ 33 / 100 - τ * (1 / 100))
  refine ⟨fun _ => rfl, hret, by show (24 / 25 : ℝ) * _ = 1; norm_num, by norm_num, hK, hkN, fun _ => rfl, rfl, fun _ => rfl, mul_nonneg hx0 hK.le, fun n => ?_, ?_⟩
  · have hA : ain (W.house q) j (a j) n = W.x0 j * K := by unfold ain; split <;> rfl
    show W.r q z n * ain (W.house q) j (a j) n + W.ℓ j * ((W.prod.ω - (1 - τ) * (1 / 100)) * yN (W.full q) plain z n) - W.x0 j * K = _
    rw [hA, hret, hyN, eω]; ring
  · have : 0 < (62 / 100 - (1 - τ) * (1 / 100)) * v := mul_pos (by linarith [hτ.1]) hv0
    have := mul_pos hℓ this
    positivity

/-- In the town that votes by claims, nobody can carry the levy off work. -/
theorem claims_unmoved : ∀ τ' ∈ Set.Icc (0 : ℝ) 1, ¬ VotingPower.Decisive (VotingRulesOnMenu.majorityRule.weights ![7 / 10, 3 / 20, 3 / 20]) (VotingRulesOnMenu.majorityRule (I := Fin 3)).quota
    (univ.filter fun j => 0 < (τ' - 0) * ((![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j - (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j)) := fun τ' hτ' hd => by
  have h1 := VotingPower.decisive_mono (T := {1, 2}) (w := (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ)) (fun i => by fin_cases i <;> norm_num) (fun j hj => by
    have h2 := (mem_filter.1 hj).2
    fin_cases j
    · exact absurd h2 (not_lt.2 (by show (τ' - 0) * (1 / 2 - 7 / 10) ≤ 0; linarith [hτ'.1]))
    · simp
    · simp) hd
  have h3 : 1 / 2 * ∑ j, (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j < ∑ j ∈ ({1, 2} : Finset (Fin 3)), (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j := h1
  rw [Fin.sum_univ_three, sum_pair (by decide)] at h3
  norm_num at h3

/-- In the town that votes by heads, nobody can carry the levy off claims. -/
theorem heads_unmoved : ∀ τ' ∈ Set.Icc (0 : ℝ) 1, ¬ VotingPower.Decisive ((headsRule (Fin 3)).weights ![7 / 10, 3 / 20, 3 / 20]) (headsRule (Fin 3)).quota
    (univ.filter fun j => 0 < (τ' - 1) * ((![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j - (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j)) := fun τ' hτ' hd => by
  have h1 := VotingPower.decisive_mono (T := {0}) (w := fun _ : Fin 3 => (1 : ℝ)) (fun _ => zero_le_one) (fun j hj => by
    have h2 := (mem_filter.1 hj).2
    fin_cases j
    · simp
    · exact absurd h2 (not_lt.2 (by show (τ' - 1) * (1 / 4 - 3 / 20) ≤ 0; linarith [hτ'.2]))
    · exact absurd h2 (not_lt.2 (by show (τ' - 1) * (1 / 4 - 3 / 20) ≤ 0; linarith [hτ'.2]))) hd
  have h3 : 1 / 2 * ∑ _j : Fin 3, (1 : ℝ) < ∑ _j ∈ ({0} : Finset (Fin 3)), (1 : ℝ) := h1
  norm_num at h3

/-- The town that votes by claims, at rest with the levy on work. -/
theorem claims_town {K q : ℝ} (hK : 0 < K) (hq : 0 < q) (hD : (fixedL (townP K q)).D K = q) (hY : (fixedL (townP K q)).Y q K = 73 / 198 * K) :
    let W := townW VotingRulesOnMenu.majorityRule K q
    let z := still K q 0
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    VoteBase W.toVData (1 / 50) ∧ W.VoteEq q z a ∧ (∀ n, NodeLinks (W.full q) z a n) ∧ (∀ n j, xN (W.full q) plain z a n j = W.x0 j) ∧
      (∀ n, yN (W.full q) plain z n = 73 / 198 * K) ∧
      ∀ j, Rests W q z a j K (1 / 24) (W.x0 j * K) ((W.x0 j / 24 + W.ℓ j * ((62 / 100 - (1 - 0) * (1 / 100)) * (73 / 198))) * K) :=
  town_rests (r := VotingRulesOnMenu.majorityRule) (τ := 0) hK hq le_rfl (fun j => continuous_apply j) hD hY ⟨le_rfl, zero_le_one⟩ (by norm_num) claims_unmoved

/-- The town that votes by heads, at rest with the levy on claims. -/
theorem heads_town {K q : ℝ} (hK : 0 < K) (hq : 0 < q) (hD : (fixedL (townP K q)).D K = q) (hY : (fixedL (townP K q)).Y q K = 73 / 192 * K) :
    let W := townW (headsRule (Fin 3)) K q
    let z := still K q 1
    let a : Fin 3 → IHist Unit → ℝ := fun j _ => W.x0 j * K
    VoteBase W.toVData (1 / 50) ∧ W.VoteEq q z a ∧ (∀ n, NodeLinks (W.full q) z a n) ∧ (∀ n j, xN (W.full q) plain z a n j = W.x0 j) ∧
      (∀ n, yN (W.full q) plain z n = 73 / 192 * K) ∧
      ∀ j, Rests W q z a j K (1 / 24) (W.x0 j * K) ((W.x0 j / 24 + W.ℓ j * ((62 / 100 - (1 - 1) * (1 / 100)) * (73 / 192))) * K) :=
  town_rests (r := (headsRule (Fin 3))) (τ := 1) hK hq le_rfl (fun _ => continuous_const) hD hY ⟨zero_le_one, le_rfl⟩ (by norm_num) heads_unmoved

/-- It keeps its rule. -/
theorem claims_town_keeps {K q : ℝ} (hK : 0 < K) (hq : 0 < q) (hD : (fixedL (townP K q)).D K = q) (hY : (fixedL (townP K q)).Y q K = 73 / 198 * K) :
    KeepsItself (townW VotingRulesOnMenu.majorityRule K q) q (still K q 0) (fun j _ => (townW VotingRulesOnMenu.majorityRule K q).x0 j * K) := by
  obtain ⟨b, hv, hl, hx, hy, hrest⟩ := claims_town hK hq hD hY
  refine keeps_of_none b hv hl (G := {0}) (fun n => ?_) fun i hi n t ht => ?_
  · have e : xN ((townW VotingRulesOnMenu.majorityRule K q).full q) plain (still K q 0) (fun j _ => (townW VotingRulesOnMenu.majorityRule K q).x0 j * K) n = ![7 / 10, 3 / 20, 3 / 20] := funext (hx n)
    show 1 / 2 * ∑ j, xN ((townW VotingRulesOnMenu.majorityRule K q).full q) plain (still K q 0) (fun j _ => (townW VotingRulesOnMenu.majorityRule K q).x0 j * K) n j
      < ∑ j ∈ {0}, xN ((townW VotingRulesOnMenu.majorityRule K q).full q) plain (still K q 0) (fun j _ => (townW VotingRulesOnMenu.majorityRule K q).x0 j * K) n j
    rw [e, sum_singleton, Fin.sum_univ_three]
    show 1 / 2 * (7 / 10 + 3 / 20 + 3 / 20) < (7 / 10 : ℝ)
    norm_num
  · rw [mem_singleton.1 hi]
    refine above_no_gain b (townW_ok _ K q) hl (hrest 0) (β := 73 / 19800) (by show (0 : ℝ) < 1 / 2; norm_num) (by show 1 / 2 * K < 7 / 10 * K; linarith) ?_ (fun n => ?_) ?_
      (fun m _ => (ht m).1.1) fun m => (ht m).1.2
    · show 1 / 24 * (1 / 2 * K) < (7 / 10 / 24 + 1 / 2 * ((62 / 100 - (1 - 0) * (1 / 100)) * (73 / 198))) * K
      rw [← mul_assoc]
      exact mul_lt_mul_of_pos_right (by norm_num) hK
    · rw [hy]
      show (1 - 0) * (1 / 100 * (73 / 198 * K)) / K ≤ _
      rw [div_le_iff₀ hK]; linarith
    · show (1 - 1 / 24 * (1 / 2 * K) / ((7 / 10 / 24 + 1 / 2 * ((62 / 100 - (1 - 0) * (1 / 100)) * (73 / 198))) * K)) ^ (2 : ℝ)
        ≤ 1 - 73 / 19800 * (1 / 2 * K) / (1 / 24 * (7 / 10 * K - 1 / 2 * K))
      rw [show 1 / 24 * (1 / 2 * K) / ((7 / 10 / 24 + 1 / 2 * ((62 / 100 - (1 - 0) * (1 / 100)) * (73 / 198))) * K)
          = 1 / 48 / (7 / 10 / 24 + 1 / 2 * ((62 / 100 - (1 - 0) * (1 / 100)) * (73 / 198))) by field_simp; norm_num,
        show 73 / 19800 * (1 / 2 * K) / (1 / 24 * (7 / 10 * K - 1 / 2 * K)) = 73 / 39600 / (1 / 120) by
          rw [show 1 / 24 * (7 / 10 * K - 1 / 2 * K) = 1 / 120 * K by ring]; field_simp; norm_num, Real.rpow_two]
      norm_num

/-- It keeps its rule. -/
theorem heads_town_keeps {K q : ℝ} (hK : 0 < K) (hq : 0 < q) (hD : (fixedL (townP K q)).D K = q) (hY : (fixedL (townP K q)).Y q K = 73 / 192 * K) :
    KeepsItself (townW (headsRule (Fin 3)) K q) q (still K q 1) (fun j _ => (townW (headsRule (Fin 3)) K q).x0 j * K) := by
  obtain ⟨b, hv, hl, hx, hy, hrest⟩ := heads_town hK hq hD hY
  refine keeps_of_none b hv hl (G := {1, 2}) (fun n => ?_) fun i hi n t ht => ?_
  · show 1 / 2 * ∑ _j : Fin 3, (1 : ℝ) < ∑ _j ∈ ({1, 2} : Finset (Fin 3)), (1 : ℝ)
    rw [sum_const, sum_const, card_univ, show ({1, 2} : Finset (Fin 3)).card = 2 from rfl]
    norm_num
  · have e0 : (townW (headsRule (Fin 3)) K q).x0 i = 3 / 20 ∧ (townW (headsRule (Fin 3)) K q).ℓ i = 1 / 4 := by
      rcases mem_insert.1 hi with rfl | hi
      · exact ⟨rfl, rfl⟩
      · rw [mem_singleton.1 hi]; exact ⟨rfl, rfl⟩
    have hi' := hrest i
    rw [e0.1, e0.2] at hi'
    refine below_no_gain b (townW_ok _ K q) hl hi' (β := 73 / 19200) (by rw [e0.2]; linarith) (fun n => ?_) ?_
      (fun m _ => (ht m).1.2) fun m => (ht m).1.1
    · rw [hy]
      show (1 - 0) * (1 / 100 * (73 / 192 * K)) / K ≤ _
      rw [div_le_iff₀ hK]; linarith
    · rw [e0.2]
      show 73 / 19200 * ((3 / 20 / 24 + 1 / 4 * ((62 / 100 - (1 - 1) * (1 / 100)) * (73 / 192))) * K) ≤ 2 * (1 / 24) ^ 2 * (1 / 4 * K - 3 / 20 * K)
      linarith

/-- **Each first rule keeps itself (PROVED).** Yearly numbers. Three households who all work and may all save. People, technology, patience, work, the levy and the first **parts** of all claims are the same in both towns.

1. Votes by claims, in a town at rest. The levy falls on work at every node, and the rule keeps itself.
2. Votes by heads, in a town at rest. The levy falls on claims at every node, and the rule keeps itself.

In both, everybody's part of all claims stays what it was. The two towns do **not** have the same amount of capital: `K` and `K'` are where each of them rests. -/
theorem both_charters_keep : ∃ K q K' q' : ℝ, 0 < K ∧ 0 < q ∧ 0 < K' ∧ 0 < q' ∧
    (∃ z a, (townW VotingRulesOnMenu.majorityRule K q).VoteEq q z a ∧
      (∀ n, z n 0 = K ∧ z n 2 = 0 ∧ ∀ j, xN ((townW VotingRulesOnMenu.majorityRule K q).full q) plain z a n j = (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j) ∧
      KeepsItself (townW VotingRulesOnMenu.majorityRule K q) q z a) ∧
    ∃ z a, (townW (headsRule (Fin 3)) K' q').VoteEq q' z a ∧
      (∀ n, z n 0 = K' ∧ z n 2 = 1 ∧ ∀ j, xN ((townW (headsRule (Fin 3)) K' q').full q') plain z a n j = (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j) ∧
      KeepsItself (townW (headsRule (Fin 3)) K' q') q' z a := by
  obtain ⟨K, q, hK, hq, hD, hY⟩ := town_level (v := 73 / 198) (by norm_num)
  obtain ⟨K', q', hK', hq', hD', hY'⟩ := town_level (v := 73 / 192) (by norm_num)
  exact ⟨K, q, K', q', hK, hq, hK', hq',
    ⟨_, _, (claims_town hK hq hD hY).2.1, fun n => ⟨rfl, rfl, (claims_town hK hq hD hY).2.2.2.1 n⟩, claims_town_keeps hK hq hD hY⟩,
    ⟨_, _, (heads_town hK' hq' hD' hY').2.1, fun n => ⟨rfl, rfl, (heads_town hK' hq' hD' hY').2.2.2.1 n⟩, heads_town_keeps hK' hq' hD' hY'⟩⟩

/-- **The open part is smaller (PROVED).** The economy of `CoreGapHolds.gap_witness`, with two households that do half of the work each. The first keeps the rule from 67% of all claims on, in place of 70%. -/
theorem two_thirds_keep : ∃ K q : ℝ, 0 < K ∧ 0 < q ∧
    (∀ s ∈ Set.Icc (67 / 100 : ℝ) 1, ∃ z a, (restW K q s).VoteEq q z a ∧ (∀ n, z n 2 = 0 ∧ xN ((restW K q s).full q) plain z a n 0 = s) ∧
      KeepsItself (restW K q s) q z a) ∧
    ∀ s ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + 1 / 50000), ∃ z a, (restW K q s).VoteEq q z a ∧ (∀ n, z n 2 = 0 ∧ xN ((restW K q s).full q) plain z a n 0 = s) ∧
      ¬ KeepsItself (restW K q s) q z a := by
  obtain ⟨K, q, hK, hq, hD, hR⟩ := rest_level
  refine ⟨K, q, hK, hq, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨b, ho, hv, hl, hx⟩ := CoreSellFirst.rest_votes hK hq hD hR (s := s) ⟨by linarith [hs.1], hs.2⟩
    obtain ⟨hr, hw, hy, hk⟩ := CoreSellFirst.rest_prices hK hD hR hl
    refine ⟨_, _, hv, fun n => ⟨rfl, hx n 0⟩, keeps_of_none b hv hl (G := {0}) (fun n => ?_) fun i hi n t ht => ?_⟩
    · have e : xN ((restW K q s).full q) plain (still K q 0) (fun j _ => (restW K q s).x0 j * K) n = ![s, 1 - s] := funext (hx n)
      show 1 / 2 * ∑ i, xN ((restW K q s).full q) plain (still K q 0) (fun j _ => (restW K q s).x0 j * K) n i
        < ∑ i ∈ {0}, xN ((restW K q s).full q) plain (still K q 0) (fun j _ => (restW K q s).x0 j * K) n i
      rw [e, sum_singleton, Fin.sum_univ_two]
      show 1 / 2 * (s + (1 - s)) < s
      linarith [hs.1]
    · rw [mem_singleton.1 hi]
      have he0 : 0 < s / 24 + 61 * 73 / 39600 := by linarith [hs.1]
      have hrest : Rests (restW K q s) q (still K q 0) (fun j _ => (restW K q s).x0 j * K) 0 K (1 / 24) (s * K) ((s / 24 + 61 * 73 / 39600) * K) :=
        ⟨fun _ => rfl, fun m => by rw [hr]; norm_num, by show (24 / 25 : ℝ) * _ = 1; norm_num, by norm_num, hK, hk, fun _ => rfl, rfl, fun _ => rfl,
          mul_nonneg (by linarith [hs.1]) hK.le, fun m => by
            have hA : ain ((restW K q s).house q) 0 (fun _ => (restW K q s).x0 0 * K) m = s * K := by unfold ain; split <;> rfl
            show (restW K q s).r q (still K q 0) m * ain ((restW K q s).house q) 0 (fun _ => (restW K q s).x0 0 * K) m
              + 1 / 2 * wgN ((restW K q s).full q) plain (still K q 0) m - s * K = _
            rw [hA, hr, hw]; ring, by positivity⟩
      refine above_no_gain b ho hl hrest (β := 73 / 19800) (by show (0 : ℝ) < 1 / 2; norm_num) (by show 1 / 2 * K < s * K; exact mul_lt_mul_of_pos_right (by linarith [hs.1]) hK) ?_
        (fun n => ?_) ?_ (fun m _ => (ht m).1.1) fun m => (ht m).1.2
      · show 1 / 24 * (1 / 2 * K) < (s / 24 + 61 * 73 / 39600) * K
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right (by linarith [hs.1]) hK
      · rw [hy]
        show (1 - 0) * (1 / 100 * (73 / 198 * K)) / K ≤ _
        rw [div_le_iff₀ hK]; linarith
      · have hs0 : 0 < s - 1 / 2 := by linarith [hs.1]
        show (1 - 1 / 24 * (1 / 2 * K) / ((s / 24 + 61 * 73 / 39600) * K)) ^ (2 : ℝ) ≤ 1 - 73 / 19800 * (1 / 2 * K) / (1 / 24 * (s * K - 1 / 2 * K))
        rw [show 1 / 24 * (1 / 2 * K) / ((s / 24 + 61 * 73 / 39600) * K) = 1 / 48 / (s / 24 + 61 * 73 / 39600) by field_simp; norm_num,
          show 73 / 19800 * (1 / 2 * K) / (1 / 24 * (s * K - 1 / 2 * K)) = 73 / 1650 / (s - 1 / 2) by
            rw [show 1 / 24 * (s * K - 1 / 2 * K) = (s - 1 / 2) * K / 24 by ring]; field_simp; norm_num, Real.rpow_two]
        have key : 73 / 1650 / (s - 1 / 2) ≤ 2 * (1 / 48 / (s / 24 + 61 * 73 / 39600)) - (1 / 48 / (s / 24 + 61 * 73 / 39600)) ^ 2 := by
          rw [div_pow, mul_div_assoc', div_sub_div _ _ he0.ne' (pow_pos he0 2).ne', div_le_div_iff₀ hs0 (by positivity)]
          have h1 : 0 ≤ s - 67 / 100 := by linarith [hs.1]
          have h2 : 0 ≤ 1 - s := by linarith [hs.2]
          nlinarith [mul_nonneg h1 h2, mul_nonneg h1 h1, mul_nonneg (mul_nonneg h1 h2) h1, mul_nonneg (mul_nonneg h1 h1) h1]
        linarith
  · obtain ⟨z, a, h1, h2, -, -, h3⟩ := CoreSellFirst.replan_at hK hq hD hR s hs
    exact ⟨z, a, h1, fun n => ⟨(h2 n).1, (h2 n).2.1⟩, h3⟩

end Witness

end CoreBothKeep

#print axioms CoreBothKeep.loss_zero
#print axioms CoreBothKeep.loss_tangent
#print axioms CoreBothKeep.loss_nonneg
#print axioms CoreBothKeep.loss_le
#print axioms CoreBothKeep.node_above
#print axioms CoreBothKeep.node_below
#print axioms CoreBothKeep.account_closes
#print axioms CoreBothKeep.more_eaten
#print axioms CoreBothKeep.below_no_gain
#print axioms CoreBothKeep.above_no_gain
#print axioms CoreBothKeep.keeps_of_none
#print axioms CoreBothKeep.townP_regular
#print axioms CoreBothKeep.townW_base
#print axioms CoreBothKeep.townW_ok
#print axioms CoreBothKeep.town_level
#print axioms CoreBothKeep.town_rests
#print axioms CoreBothKeep.claims_town
#print axioms CoreBothKeep.heads_town
#print axioms CoreBothKeep.claims_town_keeps
#print axioms CoreBothKeep.heads_town_keeps
#print axioms CoreBothKeep.both_charters_keep
#print axioms CoreBothKeep.two_thirds_keep
