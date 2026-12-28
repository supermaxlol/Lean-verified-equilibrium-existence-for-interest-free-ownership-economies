/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreBothKeep

/-!
# What a locked rule costs, and what bounds it

`CoreBothKeep` has two towns at rest, each keeping its own first rule. This file says what people eat in each, and what no vote can pass.

## PROVED

- `rest_shifts_all`, between two rests: moving the whole levy from work to claims leaves a household without claims with **less**, when capital's part of output is below labour's. The split gives it more of the wages. Capital is
  lower, and wages fall by a little more than that.
- `rest_bound`, between two rests: for any two splits on the ballot, one bound holds for every household at once, whatever its claims and work. It goes to nothing with the width of the ballot.
- `lose_at_given_prices`, `little_to_lose`, at given prices: under any path of splits, whoever keeps its claims as they are eats less at a node by at most the ballot's width times the levy times the gap between its part of the
  work and of the claims. Shocks, closures and the limit of no debt are in.
- `narrow_range`, at given prices and at rest: a narrower ballot makes the most that can be lost smaller, in proportion. It makes the gap that is enough to keep the rule smaller too, also in proportion. `narrow_locks`: for whoever is below its
  part of the work, however little, some width is so small that it keeps its rule.

## NEGATIVE

- `heads_keep_costs_NEGATIVE`: the majority keeps a rule that leaves it with less. In the two towns of `CoreBothKeep.both_charters_keep`, everybody eats less at rest in the town that votes by heads. The first household has
  between 0.94% and 0.97% less, the other two between 0.45% and 0.49% less. Still that town keeps its rule. Voters take prices and capital as given, so they don't count this.

## What is old here

That a tax on capital falls on wages in the long run is old: Chamley (1986) and Judd (1985). We do not claim it. What is added is that a majority keeps such a levy by its own rule.

## Limits

- The rests are compared, not the way from one to the other. On the way the majority may gain, since wages have not fallen yet. That is not shown here. Each rest has compute that is just enough for its capital, so compute
  differs too. Everybody has the same patience.
- `rest_shifts_all` needs capital's part below labour's (`α < ω`). When they are equal the two meals are the same, and above that the sign turns. Neither is stated as a theorem.
- A bound between two equilibria that are not at rest is **OPEN**.
- The range is given. Whoever writes it decides the bound. If the range is on a ballot too, the question starts again one step higher, and `CoreOpenClause.clause_open` is what wealth can't close.
- A narrow range does not open a lock. It makes it worth less, and easier to hold. Nothing here says who owns which part of the claims.
-/

namespace CoreLockCost

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CrraGeneralSigma CorePriceWhenShut CoreRuleKeepsItself CoreBothKeep
open CompleteLoopTreeRangeInfinite (ich ipar_ich)
open CorePartPrices (eatN)

universe u

/-! ## Two rests of one technology -/

/-- **A rest**: output is `A K ^ θ`, with compute that is just enough, and it is `v` for each unit of capital. -/
structure RestAt (A θ v K Y : ℝ) : Prop where
  scale : 0 < A
  capital : 0 < K
  makes : Y = A * K ^ θ
  ratio : Y = v * K

/-- How capital and output differ between two rests: `h` is the output for each unit of capital at the first over that at the second. -/
theorem rests_apart {A θ v v' K K' Y Y' h : ℝ} (hθ : θ < 1) (hv : 0 < v) (hv' : 0 < v') (H : RestAt A θ v K Y) (H' : RestAt A θ v' K' Y') (hh : h * v' = v) :
    K' = h ^ (1 / (1 - θ)) * K ∧ Y' = h ^ (θ / (1 - θ)) * Y := by
  have h1θ : 0 < 1 - θ := by linarith
  have hh0 : 0 < h := pos_of_mul_pos_left (by rw [hh]; exact hv) hv'.le
  have hK := H.capital
  have hK' := H'.capital
  -- a unit of capital makes `v`
  have e : ∀ {v K Y}, RestAt A θ v K Y → 0 < v → K ^ (1 - θ) = A / v := fun {v K Y} H hv => by
    have h1 := H.capital
    have h2 : A * K ^ θ = v * K := H.makes.symm.trans H.ratio
    rw [Real.rpow_sub h1, Real.rpow_one, eq_div_iff hv.ne', div_mul_eq_mul_div, div_eq_iff (Real.rpow_pos_of_pos h1 _).ne']
    linarith
  have h1 : K' ^ (1 - θ) = h * K ^ (1 - θ) := by
    rw [e H hv, e H' hv', ← hh]; field_simp
  have h2 : K' = h ^ (1 / (1 - θ)) * K := by
    have h3 := congrArg (· ^ (1 / (1 - θ))) h1
    rwa [Real.mul_rpow hh0.le (Real.rpow_nonneg hK.le _), ← Real.rpow_mul hK'.le, ← Real.rpow_mul hK.le, mul_one_div, div_self h1θ.ne', Real.rpow_one,
      Real.rpow_one] at h3
  refine ⟨h2, ?_⟩
  rw [H'.makes, H.makes, h2, Real.mul_rpow (Real.rpow_nonneg hh0.le _) hK.le, ← Real.rpow_mul hh0.le, one_div_mul_eq_div]
  ring

/-- **What a household eats at rest**, with the part `x` of all claims and `l` of the work, when the levy `lam` is split at `t`. -/
def restMeal (ρ ω lam t x l K Y : ℝ) : ℝ := ρ * (x * K) + l * ((ω - (1 - t) * lam) * Y)

/-- **At rest the levy on claims falls on work (PROVED)**, between two rests. The whole levy moves from work to claims. A household that works and holds no claims eats less in the end. Capital's part of output is below labour's. -/
theorem rest_shifts_all {A α γ ω lam v v' K K' Y Y' ρ l : ℝ} (hα : 0 < α) (hω : ω = 1 - α - γ) (hαω : α < ω) (hlam : 0 < lam) (hlα : lam < α)
    (hv : 0 < v) (hv' : 0 < v') (H : RestAt A (α / (1 - γ)) v K Y) (H' : RestAt A (α / (1 - γ)) v' K' Y') (hr : α * v = (α - lam) * v') (hl : 0 < l) :
    restMeal ρ ω lam 1 0 l K' Y' < restMeal ρ ω lam 0 0 l K Y := by
  have hω0 : 0 < ω := hα.trans hαω
  have h1γ : 0 < 1 - γ := by linarith
  have hθ : α / (1 - γ) < 1 := by rw [div_lt_one h1γ]; linarith
  have hY : 0 < Y := by rw [H.ratio]; exact mul_pos hv H.capital
  obtain ⟨-, h2⟩ := rests_apart (h := 1 - lam / α) hθ hv hv' H H' (by field_simp; linarith)
  have e0 : 1 - α / (1 - γ) = ω / (1 - γ) := by rw [hω, one_sub_div h1γ.ne']; ring
  have e1 : α / (1 - γ) / (1 - α / (1 - γ)) = α / ω := by rw [e0, div_div_div_cancel_right₀ h1γ.ne']
  rw [e1] at h2
  -- a power below one lies below its tangent
  have h3 := rpow_one_add_lt_one_add_mul_self (s := -(lam / α)) (p := α / ω) (by linarith [(div_lt_one hα).2 hlα]) (by have := div_pos hlam hα; linarith)
    (div_pos hα hω0) ((div_lt_one hω0).2 hαω)
  have e2 : 1 + α / ω * -(lam / α) = (ω - lam) / ω := by field_simp; ring
  rw [e2, ← sub_eq_add_neg] at h3
  have h4 : ω * (1 - lam / α) ^ (α / ω) < ω - lam := by
    have := mul_lt_mul_of_pos_left h3 hω0
    rwa [mul_div_cancel₀ _ hω0.ne'] at this
  unfold restMeal
  rw [h2]
  have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h4 hY) hl
  linarith

/-- **One bound for everybody (PROVED)**, between two rests. The splits are `t < t'`, and `h` is what is left to capital at `t'` over what is left at `t`. Whatever a household holds and does, its meal at `t'` is at least a power of `h` of its meal at
`t`, and its meal at `t` is at least the ratio of the net wages of its meal at `t'`. -/
theorem rest_bound {A α γ ω lam t t' v v' K K' Y Y' ρ : ℝ} (hα : 0 < α) (hω : ω = 1 - α - γ) (hω0 : 0 < ω) (hlam : 0 ≤ lam)
    (htt : t ≤ t') (hαt : 0 < α - t' * lam) (hwt : 0 < ω - (1 - t) * lam)
    (hv : 0 < v) (hv' : 0 < v') (H : RestAt A (α / (1 - γ)) v K Y) (H' : RestAt A (α / (1 - γ)) v' K' Y')
    (hr : (α - t * lam) * v = (α - t' * lam) * v') (hρ : 0 ≤ ρ) :
    1 - (α - t' * lam) / (α - t * lam) = (t' - t) * lam / (α - t * lam) ∧ ∀ x l, 0 ≤ x → 0 ≤ l →
      ((α - t' * lam) / (α - t * lam)) ^ ((1 - γ) / ω) * restMeal ρ ω lam t x l K Y ≤ restMeal ρ ω lam t' x l K' Y' ∧
      (ω - (1 - t) * lam) / (ω - (1 - t') * lam) * restMeal ρ ω lam t' x l K' Y' ≤ restMeal ρ ω lam t x l K Y := by
  have htl : t * lam ≤ t' * lam := mul_le_mul_of_nonneg_right htt hlam
  have hαt0 : 0 < α - t * lam := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hθ : α / (1 - γ) < 1 := by rw [div_lt_one h1γ]; linarith
  have hK := H.capital
  have hY : 0 < Y := by rw [H.ratio]; exact mul_pos hv hK
  set h := (α - t' * lam) / (α - t * lam) with hh
  have hh0 : 0 < h := div_pos hαt hαt0
  have hh1 : h ≤ 1 := (div_le_one hαt0).2 (by linarith)
  obtain ⟨k1, k2⟩ := rests_apart (h := h) hθ hv hv' H H' (by rw [hh, div_mul_eq_mul_div, div_eq_iff hαt0.ne']; linarith)
  have e0 : 1 - α / (1 - γ) = ω / (1 - γ) := by rw [hω, one_sub_div h1γ.ne']; ring
  have e1 : α / (1 - γ) / (1 - α / (1 - γ)) = α / ω := by rw [e0, div_div_div_cancel_right₀ h1γ.ne']
  have e2 : 1 / (1 - α / (1 - γ)) = (1 - γ) / ω := by rw [e0, one_div_div]
  rw [e2] at k1
  rw [e1] at k2
  set p := h ^ ((1 - γ) / ω) with hp
  set u := h ^ (α / ω) with hu
  have hp0 : 0 ≤ p := Real.rpow_nonneg hh0.le _
  have hu1 : u ≤ 1 := Real.rpow_le_one hh0.le hh1 (div_pos hα hω0).le
  have hp1 : p ≤ 1 := Real.rpow_le_one hh0.le hh1 (div_pos h1γ hω0).le
  have hpu : p ≤ u := Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (div_le_div_of_nonneg_right (by linarith) hω0.le)
  have hw : ω - (1 - t) * lam ≤ ω - (1 - t') * lam := by linarith
  have hw' : 0 < ω - (1 - t') * lam := hwt.trans_le hw
  refine ⟨by rw [hh, one_sub_div hαt0.ne']; ring, fun x l hx hl => ⟨?_, ?_⟩⟩
  · unfold restMeal
    rw [k1, k2]
    have h1 : l * ((ω - (1 - t) * lam) * Y) * p ≤ l * ((ω - (1 - t') * lam) * Y) * u :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hY.le) hl) hpu hp0 (mul_nonneg hl (mul_pos hw' hY).le)
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hw']
    unfold restMeal
    rw [k1, k2]
    have h1 : ρ * (x * K) * p * (ω - (1 - t) * lam) ≤ ρ * (x * K) * 1 * (ω - (1 - t') * lam) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp1 (mul_nonneg hρ (mul_nonneg hx hK.le))) hw hwt.le (by have := mul_nonneg hρ (mul_nonneg hx hK.le); linarith)
    have h2 : l * ((ω - (1 - t') * lam) * Y) * (ω - (1 - t) * lam) * u ≤ l * ((ω - (1 - t') * lam) * Y) * (ω - (1 - t) * lam) * 1 :=
      mul_le_mul_of_nonneg_left hu1 (mul_nonneg (mul_nonneg hl (mul_pos hw' hY).le) hwt.le)
    linarith

/-! ## At given prices, on any path -/

section Given

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- **What a path of splits changes at a node, at given prices (PROVED)**, for whoever keeps its claims as they are. -/
theorem lose_at_given_prices [W.Plain] (t : IHist S → ℝ) (i : I) (n : IHist S) (hK : 0 < kN (W.full c) plain z n) :
    cN (W.house c) (W.r c (withSplit z t)) (W.y c (withSplit z t)) i (a i) n
      = eatN W c z a i n + (t n - z n 2) * (W.lam n * yN (W.full c) plain z n) * (W.ℓ i - xN (W.full c) plain z a n i) := by
  show W.r c (withSplit z t) n * ain (W.house c) i (a i) n + W.y c (withSplit z t) i n - a i n
    = W.r c z n * ain (W.house c) i (a i) n + W.y c z i n - a i n + _ * (_ - ain (W.house c) i (a i) n / kN (W.full c) plain z n)
  rw [ret_split, pay_split, VInf.Plain.lab]
  have := hK.ne'
  field_simp
  ring

/-- **No vote on the split can take more than this at a node, at given prices (PROVED).** `w` is the width of the ballot there. -/
theorem little_to_lose [Fintype S] [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hl : ∀ n, NodeLinks (W.full c) z a n) {t : IHist S → ℝ} (i : I) {n : IHist S} {w : ℝ}
    (ht : |t n - z n 2| ≤ w) :
    eatN W c z a i n - w * (W.lam n * yN (W.full c) plain z n) * |W.ℓ i - xN (W.full c) plain z a n i|
      ≤ cN (W.house c) (W.r c (withSplit z t)) (W.y c (withSplit z t)) i (a i) n := by
  rw [lose_at_given_prices t i n (hl n).owned.1]
  have hY : 0 ≤ W.lam n * yN (W.full c) plain z n := mul_nonneg (ho.lam_nonneg n) (b.mreg.Y_pos (hl n).room (hl n).owned.1).le
  have h1 := neg_abs_le ((t n - z n 2) * (W.lam n * yN (W.full c) plain z n) * (W.ℓ i - xN (W.full c) plain z a n i))
  rw [abs_mul, abs_mul, abs_of_nonneg hY] at h1
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hY) (abs_nonneg (W.ℓ i - xN (W.full c) plain z a n i))
  linarith

variable [Fintype S]

/-- **A narrower ballot costs less and holds better (PROVED)**, at given prices and at rest. `y` is the most that the levy is for each unit of capital, and `w` the width of the ballot below the split in force. The loss at a node is at most `w y`
times the gap. When `w y e ≤ σ ρ² G`, whoever is below its part of the work by `G` gains from no path of splits. Both sides are in proportion to `w`. -/
theorem narrow_range [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hl : ∀ n, NodeLinks (W.full c) z a n)
    {i : I} {K ρ A e y w : ℝ} (h : Rests W c z a i K ρ A e) (hx : A ≤ W.ℓ i * K) (hw : ∀ n, 0 ≤ z n 2 - W.lo n ∧ z n 2 - W.lo n ≤ w)
    (hy : ∀ n, W.lam n * yN (W.full c) plain z n / K ≤ y) {t : IHist S → ℝ} (ht : ∀ m, W.lo m ≤ t m ∧ t m ≤ z m 2) :
    (∀ n, e - w * y * (W.ℓ i * K - A) ≤ cN (W.house c) (W.r c (withSplit z t)) (W.y c (withSplit z t)) i (a i) n) ∧
      (w * y * e ≤ W.σ i * ρ ^ 2 * (W.ℓ i * K - A) → ∀ n0, ¬ PathGains W c z a i n0 t) := by
  have hYn : ∀ n, 0 ≤ W.lam n * yN (W.full c) plain z n / K := fun n =>
    div_nonneg (mul_nonneg (ho.lam_nonneg n) (b.mreg.Y_pos (hl n).room (hl n).owned.1).le) h.capital.le
  have hwy : ∀ n s, 0 ≤ s → s ≤ z n 2 - W.lo n → s * (W.lam n * yN (W.full c) plain z n) / K ≤ w * y := fun n s h0 hs => by
    rw [mul_div_assoc]
    exact mul_le_mul (hs.trans (hw n).2) (hy n) (hYn n) (h0.trans (hs.trans (hw n).2))
  refine ⟨fun n => ?_, fun hgap n0 => ?_⟩
  · have e1 := more_eaten h t (a i) n
    have hA : ain (W.house c) i (a i) n = A := by
      rcases hm : ipar n with _ | j
      · rw [CoreReads.ain_root hm, h.start]
      · rw [CoreReads.ain_next hm, h.holds]
    rw [hA, h.holds, sub_self, mul_zero, sub_self, zero_add] at e1
    have e2 := mul_le_mul_of_nonneg_right (hwy n (z n 2 - t n) (by linarith [(ht n).2]) (by linarith [(ht n).1])) (sub_nonneg.2 hx)
    have e3 : (t n - z n 2) * (W.lam n * yN (W.full c) plain z n) / K * (W.ℓ i * K - A)
        = -((z n 2 - t n) * (W.lam n * yN (W.full c) plain z n) / K * (W.ℓ i * K - A)) := by ring
    rw [e3] at e1
    linarith
  · exact below_no_gain b ho hl h hx (β := w * y) (fun n => hwy n _ (hw n).1 le_rfl) hgap (fun m _ => (ht m).2) fun m => (ht m).1

omit [Fintype S] in
/-- **Some width is narrow enough to lock (PROVED).** Whoever is below its part of the work at rest, by however little, meets the condition of `narrow_range` for every narrower ballot. -/
theorem narrow_locks {i : I} {K ρ A e y : ℝ} (hσ : 0 < W.σ i) (h : Rests W c z a i K ρ A e) (hx : A < W.ℓ i * K) (hy : 0 < y) :
    ∃ w0 > 0, ∀ w ≤ w0, w * y * e ≤ W.σ i * ρ ^ 2 * (W.ℓ i * K - A) := by
  have he := h.meal
  have hρ := h.gives
  have hG := sub_pos.2 hx
  refine ⟨W.σ i * ρ ^ 2 * (W.ℓ i * K - A) / (y * e), by positivity, fun w hw => ?_⟩
  rw [le_div_iff₀ (mul_pos hy he)] at hw
  linarith

end Given

/-! ## The majority's own rule leaves it with less -/

section Witness

open CompleteLoopLongShareWorkers CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopVoteMarket CoreFirstCharter

/-- The two levels of the town are two rests of one technology. -/
theorem town_level_rest {K q v : ℝ} (hK : 0 < K) (hD : (fixedL (townP K q)).D K = q) (hY : (fixedL (townP K q)).Y q K = v * K) :
    RestAt (CompleteLoopJoins.Atil (townP 1 1)) (33 / 100 / (1 - 1 / 20)) v K (v * K) := by
  have h0 := townP_regular one_pos one_pos
  refine ⟨CompleteLoopJoins.Atil_pos h0, hK, ?_, rfl⟩
  have e0 : CompleteLoopJoins.theta (townP 1 1) = 33 / 100 / (1 - 1 / 20) := by
    unfold CompleteLoopJoins.theta; norm_num [townP, threeP, scarceP, ordP]
  rw [← hY, ← e0, ← CompleteLoopJoins.outY_power h0 hK]
  have hD' : computeAt (townP 1 1) K = q := hD
  show min (outY (townP 1 1) K) (bse (townP 1 1) K * q ^ (townP 1 1).γ) = _
  rw [← hD']
  exact min_eq_left le_rfl

/-- The power of the two towns lies between two fractions. -/
theorem power_between : (983638 / 1000000 : ℝ) < (32 / 33 : ℝ) ^ (33 / 62 : ℝ) ∧ (32 / 33 : ℝ) ^ (33 / 62 : ℝ) < 61 / 62 := by
  constructor
  · have h1 := rpow_one_add_lt_one_add_mul_self (s := 1 / 32) (p := 33 / 62) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 : (1 + 1 / 32 : ℝ) ^ (33 / 62 : ℝ) * (32 / 33 : ℝ) ^ (33 / 62 : ℝ) = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h3 : 0 < (32 / 33 : ℝ) ^ (33 / 62 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h4 := mul_lt_mul_of_pos_right h1 h3
    rw [h2] at h4
    linarith
  · have h1 := rpow_one_add_lt_one_add_mul_self (s := -(1 / 33)) (p := 33 / 62) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h1 ⊢
    linarith

/-- **The majority keeps a rule that leaves it with less (NEGATIVE).** The two towns of `CoreBothKeep.both_charters_keep`, at rest, with the same people, technology, patience, work and parts of all claims. Each town keeps its own rule. In the town that votes by
heads everybody eats less: the first household by 0.94% to 0.97%, the other two by 0.45% to 0.49%. The other two are the majority there. Voters take prices and capital as given. -/
theorem heads_keep_costs_NEGATIVE : ∃ K q K' q' : ℝ, 0 < K ∧ 0 < q ∧ 0 < K' ∧ 0 < q' ∧
    ∃ z a z' a', (townW VotingRulesOnMenu.majorityRule K q).VoteEq q z a ∧ (townW (headsRule (Fin 3)) K' q').VoteEq q' z' a' ∧
      KeepsItself (townW VotingRulesOnMenu.majorityRule K q) q z a ∧ KeepsItself (townW (headsRule (Fin 3)) K' q') q' z' a' ∧
      ∀ n,
        eatN (townW (headsRule (Fin 3)) K' q') q' z' a' 0 n ∈ Set.Ioo (9903 / 10000 * eatN (townW VotingRulesOnMenu.majorityRule K q) q z a 0 n)
          (9906 / 10000 * eatN (townW VotingRulesOnMenu.majorityRule K q) q z a 0 n) ∧
        ∀ j ≠ 0, eatN (townW (headsRule (Fin 3)) K' q') q' z' a' j n ∈ Set.Ioo (9951 / 10000 * eatN (townW VotingRulesOnMenu.majorityRule K q) q z a j n)
          (9955 / 10000 * eatN (townW VotingRulesOnMenu.majorityRule K q) q z a j n) := by
  obtain ⟨K, q, hK, hq, hD, hY⟩ := town_level (v := 73 / 198) (by norm_num)
  obtain ⟨K', q', hK', hq', hD', hY'⟩ := town_level (v := 73 / 192) (by norm_num)
  obtain ⟨-, hv, -, -, -, h1⟩ := claims_town hK hq hD hY
  obtain ⟨-, hv', -, -, -, h2⟩ := heads_town hK' hq' hD' hY'
  refine ⟨K, q, K', q', hK, hq, hK', hq', _, _, _, _, hv, hv', claims_town_keeps hK hq hD hY, heads_town_keeps hK' hq' hD' hY', fun n => ?_⟩
  obtain ⟨e1, -⟩ := rests_apart (h := 32 / 33) (by norm_num) (by norm_num) (by norm_num) (town_level_rest hK hD hY) (town_level_rest hK' hD' hY') (by norm_num)
  obtain ⟨p1, p2⟩ := power_between
  have e2 : (32 / 33 : ℝ) ^ (1 / (1 - 33 / 100 / (1 - 1 / 20)) : ℝ) = 32 / 33 * (32 / 33 : ℝ) ^ (33 / 62 : ℝ) := by
    rw [show (1 / (1 - 33 / 100 / (1 - 1 / 20)) : ℝ) = 1 + 33 / 62 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  rw [e2] at e1
  set u := (32 / 33 : ℝ) ^ (33 / 62 : ℝ) with hu
  have u1 := mul_lt_mul_of_pos_right p1 hK
  have u2 := mul_lt_mul_of_pos_right p2 hK
  refine ⟨?_, fun j hj => ?_⟩
  · rw [(h1 0).eats n, (h2 0).eats n, e1]
    show (7 / 10 / 24 + 1 / 2 * ((62 / 100 - (1 - 1) * (1 / 100)) * (73 / 192))) * (32 / 33 * u * K) ∈ Set.Ioo
      (9903 / 10000 * ((7 / 10 / 24 + 1 / 2 * ((62 / 100 - (1 - 0) * (1 / 100)) * (73 / 198))) * K)) (9906 / 10000 * ((7 / 10 / 24 + 1 / 2 * ((62 / 100 - (1 - 0) * (1 / 100)) * (73 / 198))) * K))
    constructor <;> linarith
  · have e3 : (![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j = 3 / 20 ∧ (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j = 1 / 4 := by
      fin_cases j
      · exact absurd rfl hj
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    rw [(h1 j).eats n, (h2 j).eats n, e1]
    show ((![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j / 24 + (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j * ((62 / 100 - (1 - 1) * (1 / 100)) * (73 / 192))) * (32 / 33 * u * K) ∈ Set.Ioo
      (9951 / 10000 * (((![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j / 24 + (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j * ((62 / 100 - (1 - 0) * (1 / 100)) * (73 / 198))) * K))
      (9955 / 10000 * (((![7 / 10, 3 / 20, 3 / 20] : Fin 3 → ℝ) j / 24 + (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) j * ((62 / 100 - (1 - 0) * (1 / 100)) * (73 / 198))) * K))
    rw [e3.1, e3.2]
    constructor <;> linarith

end Witness

end CoreLockCost

#print axioms CoreLockCost.rests_apart
#print axioms CoreLockCost.rest_shifts_all
#print axioms CoreLockCost.rest_bound
#print axioms CoreLockCost.lose_at_given_prices
#print axioms CoreLockCost.little_to_lose
#print axioms CoreLockCost.narrow_range
#print axioms CoreLockCost.narrow_locks
#print axioms CoreLockCost.town_level_rest
#print axioms CoreLockCost.power_between
#print axioms CoreLockCost.heads_keep_costs_NEGATIVE
