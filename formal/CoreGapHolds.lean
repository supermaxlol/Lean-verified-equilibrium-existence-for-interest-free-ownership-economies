/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreSellFirst
import CoreAboveStays

/-!
# Far enough above to keep the rule

`CoreSellFirst.replan_NEGATIVE` shows that a group which holds a little more than its part of the work can lose its own rule. Its members gain when they sell first and the levy falls on claims after.
This file gives a gap that is enough.

## PROVED

- `firm_no_gain`: a household that always holds more than its part of the work, and is **firm**, gains from no path of splits, at no node, however it plans its claims anew. Shocks, closures and the limit
  of no debt are in.
- `firm_keeps`: a group of such households that is decisive at every node keeps the levy on work, as far as the ballot allows, and keeps the rule. Every member has to be firm. Any other decisive group has a member
  in it, because the quota is at least a half. Nothing is asked of the others.
- `firm_of_one`: one number for all nodes is enough to be firm.
- `gap_witness`: one economy at yearly numbers, with a levy of 1% and two households that do half of the work each. The first keeps the rule when it holds from 70% to all of the claims. It does **not** keep it when it holds from
  50% to 50.002%. Its part stays the same at every date. At 100% the other household holds nothing.

## What firm says

The **margin** is what a household eats above its part of the work of what all eat. The **bite** is the most that the levy can take from a claim. Firm asks at each node that the margin, times a number that curvature and the return
set, covers the bite. At rest the margin is the gap in claims times the return beyond wear and capital. So at rest, for a small levy, the formula asks for a gap in proportion to the levy. That is read off the formula, and no
theorem states it.

## How

- A plan gains from the levy on claims only while it holds **less** than the part of the work. Let `y` be how far it is below. The gain at a node is at most the bite times `y`.
- An account runs along the tree, in `y` squared. What goes out below on one node is owed at the next nodes, weighed by what a unit is worth to the household itself. So a gain long after a sale is set against what the household
  eats less at that same node.
- Whoever stays below has less and eats less, and `less_costs` bounds that cost for a fall of any size. `node_pays` is the one inequality at a node. Where `y` is zero it is trivial.
- The account starts at zero, because the household holds more than its part at the start. It ends at zero, because `held_fades` bounds what is held in the end.
- At a shut node the price of an old claim is the household's **own** (`claimPrice`), so a sale there loses what the price is above one.

## Limits

- Prices, capital, capacity and investment are given to the voter, as in `CoreRuleKeepsItself`. What a rule does to the vote on new compute is not counted. Labour is as in the plain core.
- Firm is a condition on the outcome in force, node by node. It is shown here for an economy at rest. With shocks it may fail. It needs a return above one after the bite, at least on the mean of the nodes. The weights may
  differ by node, so one bad year need not break it, but no example with shocks is given.
- The witness is at rest, without shocks or closures.
- Enough is not needed. `CoreBothKeep.two_thirds_keep` brings the 70% down to 67%. Between 50.002% and 67% the witness economy is **OPEN** in Lean. Numbers, not proved, put the true line near 65%, and at 60% the household still gains from selling first.
-/

namespace CoreGapHolds

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CrraGeneralSigma CorePriceWhenShut CoreRuleKeepsItself
open CompleteLoopTreeRangeInfinite (ich ipar_ich dat dat_succ crraE crraE_eq)
open CorePartPrices (eatN)
open CoreOneWhenUnlike (odds)

universe u

/-! ## Two inequalities -/

/-- **Eating less costs more than the slope says (PROVED).** Below `c` the curvature at `c` is a floor. -/
theorem less_costs {σ c y : ℝ} (hσ : 1 < σ) (hy : 0 < y) (hyc : y ≤ c) :
    crraUtility σ y ≤ crraUtility σ c + c ^ (-σ) * ((y - c) - σ / (2 * c) * (c - y) ^ 2) := by
  have hc : 0 < c := hy.trans_le hyc
  set f : ℝ → ℝ := fun x => crraUtility σ c + (c ^ (-σ) * (x - c) - σ / 2 * c ^ (-σ - 1) * (c - x) ^ 2) - crraUtility σ x with hf
  have hd : ∀ x, 0 < x → HasDerivAt f (c ^ (-σ) + σ * c ^ (-σ - 1) * (c - x) - x ^ (-σ)) x := fun x hx => by
    have h1 := ((hasDerivAt_id x).sub_const c).const_mul (c ^ (-σ))
    have h2 := (((hasDerivAt_id x).const_sub c).pow 2).const_mul (σ / 2 * c ^ (-σ - 1))
    have h3 := ((h1.sub h2).const_add (crraUtility σ c)).sub (CompleteLoopTreeRange.crra_deriv hσ.ne' hx)
    have e : c ^ (-σ) + σ * c ^ (-σ - 1) * (c - x) - x ^ (-σ)
        = c ^ (-σ) * 1 - σ / 2 * c ^ (-σ - 1) * (↑2 * (c - id x) ^ (2 - 1) * -1) - x ^ (-σ) := by
      norm_num; ring
    rw [e]
    exact h3
  have hs : ∀ x, 0 < x → c ^ (-σ) + σ * c ^ (-σ - 1) * (c - x) ≤ x ^ (-σ) := fun x hx => by
    have h1 := (crra_supergradient_general (σ := σ + 1) (by linarith) (by linarith) hc).2 x hx
    unfold crraUtility at h1
    rw [show 1 - (σ + 1) = -σ by ring, show -(σ + 1) = -σ - 1 by ring] at h1
    have h0 : 0 < σ := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h0.le
    have e1 : σ * ((x ^ (-σ) - 1) / -σ) = -(x ^ (-σ) - 1) := by field_simp
    have e2 : σ * ((c ^ (-σ) - 1) / -σ + c ^ (-σ - 1) * (x - c)) = -(c ^ (-σ) - 1) + σ * c ^ (-σ - 1) * (x - c) := by field_simp
    rw [e1, e2] at h2
    linarith
  have hanti : AntitoneOn f (Set.Icc y c) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc y c) (fun x hx => (hd x (hy.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hy.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    have hx0 := hy.trans_le (interior_subset hx).1
    rw [(hd x hx0).deriv]
    linarith [hs x hx0]
  have h1 := hanti ⟨le_rfl, hyc⟩ ⟨hyc, le_rfl⟩ hyc
  have h2 : f c = 0 := by simp only [hf]; ring
  rw [h2] at h1
  have e : c ^ (-σ - 1) = c ^ (-σ) / c := by rw [Real.rpow_sub_one hc.ne']
  simp only [hf, e] at h1
  have e2 : σ / 2 * (c ^ (-σ) / c) * (c - y) ^ 2 = c ^ (-σ) * (σ / (2 * c) * (c - y) ^ 2) := by field_simp
  rw [e2] at h1
  linarith

/-- **The account at one node (PROVED).** `y` is how far a plan comes in below the part of the work, and `y'` how far it goes out below. `E` is what it eats less, and `m` the margin in
force. What the levy hands to it is paid by eating less, or goes on the account: `v` weighs what comes in, `o` what goes out. -/
theorem node_pays {A o v R b m y y' E : ℝ} (hA : 0 < A) (ho : 0 ≤ o) (hR : 0 ≤ R) (hm : 0 ≤ m)
    (h1 : v ≤ A * o / (A + o) * R ^ 2) (h2 : b ≤ 2 * (A * o / (A + o)) * R * m) (hy : 0 ≤ y)
    (h : R * y + m - E ≤ y') : b * y ≤ A * E ^ 2 + (o * y' ^ 2 - v * y ^ 2) := by
  have hs : 0 < A + o := by positivity
  have h3 : A * o / (A + o) * (E + y') ^ 2 ≤ A * E ^ 2 + o * y' ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    linarith [sq_nonneg (A * E - o * y')]
  set g := A * o / (A + o) with hg
  have hg0 : 0 ≤ g := by positivity
  have h4 : (R * y + m) ^ 2 ≤ (E + y') ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h5 := mul_le_mul_of_nonneg_left h4 hg0
  have h6 := mul_le_mul_of_nonneg_right h1 (sq_nonneg y)
  have h7 := mul_le_mul_of_nonneg_right h2 hy
  have h8 := mul_nonneg hg0 (sq_nonneg m)
  linarith

/-! ## One household -/

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

variable (W c z) in
/-- The most that a claim can lose at a node when the levy falls on claims instead. -/
noncomputable def bite (n : IHist S) : ℝ :=
  (W.hi n - z n 2) * (W.lam n * yN (W.full c) plain z n) / kN (W.full c) plain z n

variable (W c z a) in
/-- **The margin**: what `j` eats above its part of the work of what all eat. -/
noncomputable def margin (j : I) (n : IHist S) : ℝ :=
  eatN W c z a j n - W.ℓ j * (W.r c z n * kN (W.full c) plain z n + wgN (W.full c) plain z n - z n 0)

variable (W c z a) in
/-- What a unit eaten less costs `j` beyond the unit, for each unit eaten less: half the curvature over the meal. -/
noncomputable def bend (j : I) (n : IHist S) : ℝ := W.σ j / (2 * eatN W c z a j n)

variable (W c z a k) in
/-- **Firm.** There are weights `v` for what comes into a node below the part of the work and `o` for what goes out below it. What goes out is weighed by no more than what it is weighed by at the next nodes, on the
mean, with what a unit is worth to `j` itself. At every node eating less pays for the rest, and the margin covers the bite. -/
def Firm (j : I) : Prop := ∃ (v o : IHist S → ℝ) (Θ : ℝ), 0 ≤ Θ ∧
  (∀ n, wt W c z a j n * o n ≤ ∑ s, wt W c z a j (ich n s) * v (ich n s)) ∧
  ∀ n, 0 ≤ o n ∧ v n ≤ Θ * paysAt W c z (claimPrice W c z a k j) n ∧ 0 ≤ margin W c z a j n ∧ bite W c z n ≤ W.r c z n ∧
    v n ≤ bend W c z a j n * o n / (bend W c z a j n + o n) * (W.r c z n - bite W c z n) ^ 2 ∧
    bite W c z n ≤ 2 * (bend W c z a j n * o n / (bend W c z a j n + o n)) * (W.r c z n - bite W c z n) * margin W c z a j n

/-- **One number for all nodes is enough (PROVED).** -/
theorem firm_of_one (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hv : W.VoteEq c z a) {j : I} (ha : ∀ n, 0 < a j n) {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ n, 0 ≤ margin W c z a j n ∧ bite W c z n ≤ W.r c z n ∧
      θ * paysAt W c z (claimPrice W c z a k j) n ≤ bend W c z a j n * (θ * claimPrice W c z a k j n)
        / (bend W c z a j n + θ * claimPrice W c z a k j n) * (W.r c z n - bite W c z n) ^ 2 ∧
      bite W c z n ≤ 2 * (bend W c z a j n * (θ * claimPrice W c z a k j n) / (bend W c z a j n + θ * claimPrice W c z a k j n))
        * (W.r c z n - bite W c z n) * margin W c z a j n) : Firm W c k z a j := by
  refine ⟨fun n => θ * paysAt W c z (claimPrice W c z a k j) n, fun n => θ * claimPrice W c z a k j n, θ, hθ, fun n => le_of_eq ?_, fun n =>
    ⟨mul_nonneg hθ (zero_le_one.trans (price_is_mean b ho hv ha n).2), le_rfl, h n⟩⟩
  have h1 := wt_mean ho hv j (claimPrice W c z a k j) n
  rw [← (price_is_mean b ho hv ha n).1] at h1
  calc _ = θ * (wt W c z a j n * claimPrice W c z a k j n) := by ring
    _ = _ := by rw [h1, mul_sum]; exact sum_congr rfl fun s _ => by ring

/-- **Whoever is firm and above its part of the work gains from no path of splits (PROVED)**, at no node, however it plans its claims anew. Shocks, closures and the limit of no debt are in. -/
theorem firm_no_gain [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hv : W.VoteEq c z a) (hl : ∀ n, NodeLinks (W.full c) z a n)
    {i : I} (ha : ∀ n, 0 < a i n) (hx : W.ℓ i ≤ W.x0 i) (hup : ∀ n, W.ℓ i * z n 0 ≤ a i n) (hF : Firm W c k z a i)
    {fl X : ℝ} (hfl : 0 < fl) (he : ∀ n, fl ≤ eatN W c z a i n) (hX : ∀ n, a i n ≤ X) {n0 : IHist S} {t : IHist S → ℝ}
    (ht : ∀ m, 0 < W.lam m → z m 2 ≤ t m) (ht' : ∀ m, t m ≤ W.hi m) : ¬ PathGains W c z a i n0 t := by
  rintro ⟨p, h1, -, h3, η, hη, h4⟩
  obtain ⟨v, o, Θ, hΘ, hvo, hn⟩ := hF
  set q := claimPrice W c z a k i with hq
  have hσ := b.σ_gt_one i
  have hπ : ∀ m, 0 < odds W i m := fun m => mul_pos (pow_pos (b.reg.β_pos i) _) (ho.pr_pos m)
  have hw := wt_pos b ho hv i
  have hfix := fun n => price_is_mean b ho hv ha n
  have hℓ := b.ℓ_nonneg i
  have hK : ∀ m, 0 < kN (W.full c) plain z m := fun m => (hl m).owned.1
  have hY : ∀ m, 0 < yN (W.full c) plain z m := fun m => b.mreg.Y_pos (hl m).room (hK m)
  have hr := fun m => CompleteLoopGroupExit.return_left b (hl m)
  -- how far a plan is below the part of the work
  set F : IHist S → ℝ := fun m => max 0 (W.ℓ i * z m 0 - p m) ^ 2 with hFd
  set yi : IHist S → ℝ := fun m => max 0 (W.ℓ i * kN (W.full c) plain z m - ain (W.house c) i p m) with hyi
  have hin : ∀ m, inn F m = yi m ^ 2 := fun m => by
    rcases h0 : ipar m with _ | j
    · have e1 : inn F m = 0 := by unfold inn; rw [h0]
      have e2 : yi m = 0 := by
        rw [hyi]; dsimp only
        rw [CoreReads.ain_root h0, CoreReads.kN_root h0]
        exact max_eq_left (by linarith [mul_le_mul_of_nonneg_right hx b.reg.K0_pos.le])
      rw [e1, e2]; ring
    · have e1 : inn F m = F j := by unfold inn; rw [h0]
      rw [e1, hyi, hFd]; dsimp only
      rw [CoreReads.ain_next h0, CoreReads.kN_next h0]
  set d : IHist S → ℝ := fun m => cN (W.house c) (W.r c (withSplit z t)) (W.y c (withSplit z t)) i p m with hd
  set Δ : IHist S → ℝ := fun m => (t m - z m 2) * (W.lam m * yN (W.full c) plain z m) / kN (W.full c) plain z m with hΔ
  have hΔ0 : ∀ m, 0 ≤ Δ m := fun m => by
    refine div_nonneg ?_ (hK m).le
    rcases (ho.lam_nonneg m).eq_or_lt with h | h
    · rw [← h, zero_mul, mul_zero]
    · exact mul_nonneg (sub_nonneg.2 (ht m h)) (mul_pos h (hY m)).le
  have hΔb : ∀ m, Δ m ≤ bite W c z m := fun m =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [ht' m]) (mul_nonneg (ho.lam_nonneg m) (hY m).le)) (hK m).le
  have hbud : ∀ m, d m = W.r c z m * ain (W.house c) i p m + W.ℓ i * wgN (W.full c) plain z m
      + Δ m * (W.ℓ i * kN (W.full c) plain z m - ain (W.house c) i p m) - p m := fun m => by
    have hy : W.y c z i m = W.ℓ i * wgN (W.full c) plain z m := by
      show W.lab i m * wgN (W.full c) plain z m = _
      rw [VInf.Plain.lab]
    show W.r c (withSplit z t) m * _ + W.y c (withSplit z t) i m - p m = _
    rw [ret_split, pay_split, hy, VInf.Plain.lab, hΔ]
    dsimp only
    have := (hK m).ne'
    field_simp
    ring
  -- one node
  have hnode : ∀ m, odds W i m * crraUtility (W.σ i) (d m) ≤ odds W i m * crraUtility (W.σ i) (eatN W c z a i m)
      + (wt W c z a i m * (paysAt W c z q m * inn (fun m => p m - a i m) m - q m * (p m - a i m))
        + wt W c z a i m * (o m * F m - v m * inn F m)) := fun m => by
    obtain ⟨g1, -, g3, g4, g5, g6⟩ := hn m
    have hc := hv.pos i m
    have hc : 0 < eatN W c z a i m := hc
    have hA : 0 < bend W c z a i m := div_pos (by linarith) (by linarith)
    set E := max 0 (eatN W c z a i m - d m) with hE
    have hE0 : 0 ≤ E := le_max_left _ _
    have hyi0 : 0 ≤ yi m := le_max_left _ _
    -- the bite is paid
    have k1 : bite W c z m * yi m ≤ bend W c z a i m * E ^ 2 + (o m * F m - v m * yi m ^ 2) := by
      rcases hyi0.eq_or_lt with h0 | h0
      · rw [← h0]
        have := mul_nonneg hA.le (sq_nonneg E)
        have := mul_nonneg g1 (sq_nonneg (max 0 (W.ℓ i * z m 0 - p m)))
        simp only [hFd]
        linarith
      · have e1 : yi m = W.ℓ i * kN (W.full c) plain z m - ain (W.house c) i p m := by
          rcases max_cases 0 (W.ℓ i * kN (W.full c) plain z m - ain (W.house c) i p m) with h | h
          · exact absurd h0 (by rw [hyi]; dsimp only; rw [h.1]; exact lt_irrefl _)
          · exact h.1
        refine node_pays hA g1 (by linarith) g3 g5 g6 hyi0 (le_trans ?_ (le_max_right _ _))
        have e2 : W.ℓ i * z m 0 - p m = (W.r c z m - Δ m) * yi m + margin W c z a i m + (d m - eatN W c z a i m) := by
          rw [hbud m, e1]; unfold margin; ring
        have e3 : eatN W c z a i m - d m ≤ E := le_max_right _ _
        have e4 := mul_le_mul_of_nonneg_right (hΔb m) hyi0
        rw [e2]
        linarith
    -- the first order
    have k2 : d m - eatN W c z a i m ≤ paysAt W c z q m * inn (fun m => p m - a i m) m - q m * (p m - a i m) + bite W c z m * yi m := by
      have e1 := ain_diff (W := W) (c := c) i p (a i) m
      have e2 : eatN W c z a i m = W.r c z m * ain (W.house c) i (a i) m + W.ℓ i * wgN (W.full c) plain z m - a i m := by
        show _ + W.lab i m * wgN (W.full c) plain z m - _ = _
        rw [VInf.Plain.lab]
      have e3 : Δ m * (W.ℓ i * kN (W.full c) plain z m - ain (W.house c) i p m) ≤ bite W c z m * yi m :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (hΔ0 m)).trans (mul_le_mul_of_nonneg_right (hΔb m) hyi0)
      have e4 : 0 ≤ (q m - 1) * ((1 - W.P.δ) * inn (fun m => p m - a i m) m - (p m - a i m)) := by
        by_cases hfull : Full W c a i m
        · refine mul_nonneg (sub_nonneg.2 (hfix m).2) ?_
          have h5 := (h1 m).2 hfull.1
          have h6 := hfull.2
          rw [← e1]
          have h7 : p m ≤ (1 - W.P.δ) * ain (W.house c) i p m := h5
          linarith
        · rw [show q m = 1 from (claim_fix ho i m).2 hfull]; simp
      rw [hbud m, e2]
      unfold paysAt
      rw [← e1] at e4 ⊢
      linarith
    -- utility
    have k3 : crraUtility (W.σ i) (d m) ≤ crraUtility (W.σ i) (eatN W c z a i m)
        + eatN W c z a i m ^ (-W.σ i) * ((d m - eatN W c z a i m) - bend W c z a i m * E ^ 2) := by
      rcases le_total (d m) (eatN W c z a i m) with h | h
      · rw [hE, max_eq_right (sub_nonneg.2 h)]
        exact less_costs hσ (h3 m) h
      · rw [hE, max_eq_left (sub_nonpos.2 h)]
        have := (crra_supergradient_general (one_pos.trans hσ) hσ.ne' hc).2 _ (h3 m)
        simpa using this
    have hin' := hin m
    have k4 : (d m - eatN W c z a i m) - bend W c z a i m * E ^ 2
        ≤ (paysAt W c z q m * inn (fun m => p m - a i m) m - q m * (p m - a i m)) + (o m * F m - v m * inn F m) := by
      rw [hin']; linarith
    have k5 := mul_le_mul_of_nonneg_left k3 (hπ m).le
    have k6 := mul_le_mul_of_nonneg_left k4 (hw m).le
    have e1 : wt W c z a i m = odds W i m * eatN W c z a i m ^ (-W.σ i) := rfl
    have e2 : odds W i m * (crraUtility (W.σ i) (eatN W c z a i m)
        + eatN W c z a i m ^ (-W.σ i) * ((d m - eatN W c z a i m) - bend W c z a i m * E ^ 2))
        = odds W i m * crraUtility (W.σ i) (eatN W c z a i m)
          + wt W c z a i m * ((d m - eatN W c z a i m) - bend W c z a i m * E ^ 2) := by rw [e1]; ring
    rw [e2] at k5
    rw [mul_add] at k6
    linarith
  -- the two accounts, to a depth
  have tq := tele (μ := wt W c z a i) (ρ := paysAt W c z q) (m := q) (f := fun m => p m - a i m)
    fun n => by rw [show q n = meanOf W c z a i q n from (hfix n).1]; exact wt_mean ho hv i q n
  set mv : IHist S → ℝ := fun n => (∑ s, wt W c z a i (ich n s) * v (ich n s)) / wt W c z a i n with hmv
  have hmv1 : ∀ n, wt W c z a i n * mv n = ∑ s, wt W c z a i (ich n s) * v (ich n s) := fun n => mul_div_cancel₀ _ (hw n).ne'
  have tv := tele (μ := wt W c z a i) (ρ := v) (m := mv) (f := F) hmv1
  have hF0 : ∀ n, 0 ≤ F n := fun n => sq_nonneg _
  have hFa : ∀ n, F n ≤ X * a i n := fun n => by
    have h5 : max 0 (W.ℓ i * z n 0 - p n) ≤ a i n := max_le (ha n).le (by linarith [hup n, (h1 n).1])
    have h6 := pow_le_pow_left₀ (le_max_left _ _) h5 2
    have h7 := mul_le_mul_of_nonneg_right (hX n) (ha n).le
    show max 0 _ ^ 2 ≤ _
    linarith [sq (a i n)]
  have hmvq : ∀ n, wt W c z a i n * mv n ≤ Θ * (wt W c z a i n * q n) := fun n => by
    have h5 := wt_mean ho hv i q n
    rw [← (hfix n).1] at h5
    rw [hmv1, h5, mul_sum]
    refine sum_le_sum fun s _ => ?_
    have := mul_le_mul_of_nonneg_left (hn (ich n s)).2.1 (hw (ich n s)).le
    linarith
  have hsum : ∀ T, dsum (T + 1) (fun m => odds W i m * crraUtility (W.σ i) (d m))
      ≤ dsum (T + 1) (fun m => odds W i m * crraUtility (W.σ i) (eatN W c z a i m))
        + (1 + Θ * X) * dat T fun m => wt W c z a i m * q m * a i m := fun T => by
    have h5 : dsum (T + 1) (fun m => odds W i m * crraUtility (W.σ i) (d m))
        ≤ dsum (T + 1) (fun m => odds W i m * crraUtility (W.σ i) (eatN W c z a i m))
          + (dsum (T + 1) (fun m => wt W c z a i m * (paysAt W c z q m * inn (fun m => p m - a i m) m - q m * (p m - a i m)))
            - dsum (T + 1) (fun m => wt W c z a i m * (v m * inn F m - mv m * F m))) := by
      unfold dsum
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun s _ => ?_
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      have h6 := hnode ⟨s, u⟩
      have h7 := mul_le_mul_of_nonneg_right (hvo ⟨s, u⟩) (hF0 ⟨s, u⟩)
      rw [← hmv1] at h7
      linarith
    rw [tq, tv] at h5
    have h6 : -dat T (fun n => wt W c z a i n * q n * (p n - a i n)) ≤ dat T fun n => wt W c z a i n * q n * a i n := by
      unfold dat
      rw [← sum_neg_distrib]
      refine sum_le_sum fun u _ => ?_
      have := mul_nonneg (mul_nonneg (hw ⟨T, u⟩).le (zero_le_one.trans (hfix ⟨T, u⟩).2)) (h1 ⟨T, u⟩).1
      linarith
    have h7 : dat T (fun n => wt W c z a i n * mv n * F n) ≤ Θ * X * dat T fun n => wt W c z a i n * q n * a i n := by
      unfold dat
      rw [mul_sum]
      refine sum_le_sum fun u _ => ?_
      set m : IHist S := ⟨T, u⟩
      have g1 := mul_le_mul_of_nonneg_right (hmvq m) (hF0 m)
      have g2 := mul_le_mul_of_nonneg_left (hFa m) (mul_nonneg hΘ (mul_nonneg (hw m).le (zero_le_one.trans (hfix m).2)))
      linarith
    linarith
  -- the far end
  have hy0 : ∀ m, 0 ≤ W.y c z i m := fun m => by
    show 0 ≤ W.lab i m * wgN (W.full c) plain z m
    rw [VInf.Plain.lab]
    exact mul_nonneg hℓ (hl m).covers.2.le
  have hlim := (held_fades b ho hv hr hy0 hfl he hX (k + 1)).const_mul (1 + Θ * X)
  rw [mul_zero] at hlim
  have hlate := (tendsto_add_atTop_iff_nat (f := fun N => (1 + Θ * X) * dat (N - 1) fun n =>
    wt W c z a i n * stepP W c z a i (k + 1) n * a i n) 1).1 (by simpa only [Nat.add_sub_cancel] using hlim)
  obtain ⟨N, h5, h8, hN⟩ := (h4.and_eventually ((hlate.eventually_lt_const hη).and (eventually_ge_atTop 1))).exists
  obtain ⟨T, rfl⟩ : ∃ T, N = T + 1 := ⟨N - 1, by omega⟩
  have h7 := hsum T
  have e1 : valN (W.at c (withSplit z t) (W.y c (withSplit z t))) 0 i p (T + 1) = dsum (T + 1) fun m => odds W i m * crraUtility (W.σ i) (d m) := by
    unfold valN
    refine congrArg _ (funext fun m => ?_)
    show odds W i m * crraE (W.σ i) (d m) = _
    rw [crraE_eq (h3 m)]
  have e2 : valN (W.at c z (W.y c z)) 0 i (a i) (T + 1) = dsum (T + 1) fun m => odds W i m * crraUtility (W.σ i) (eatN W c z a i m) := by
    unfold valN
    refine congrArg _ (funext fun m => ?_)
    show odds W i m * crraE (W.σ i) (eatN W c z a i m) = _
    rw [crraE_eq (show 0 < eatN W c z a i m from hv.pos i m)]
  rw [e1, e2] at h5
  rw [Nat.add_sub_cancel] at h8
  have h9 : (1 + Θ * X) * dat T (fun m => wt W c z a i m * q m * a i m) < η := h8
  linarith

/-! ## A group -/

/-- **A group far enough above its part of the work keeps the rule (PROVED).** Under the rule in force `G` is decisive at every node. Everybody in `G` works, always holds a larger part of
all claims than of all work, and is firm. Then the levy falls on work as far as the ballot allows, wherever there is one, and the rules keep themselves. Any other decisive group has a member in `G`,
because the quota is at least a half. Nothing is asked of the others. -/
theorem firm_keeps [W.Plain] [Nonempty S] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hv : W.VoteEq c z a) (hl : ∀ n, NodeLinks (W.full c) z a n)
    {m0 M cT : ℝ} (hm0 : 0 < m0) (hcT : 0 < cT) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hcap : ∀ n, cT ≤ z n 1)
    {G : Finset I} (hℓ : ∀ i ∈ G, 0 < W.ℓ i) (hup : ∀ i ∈ G, ∀ n, W.ℓ i < xN (W.full c) plain z a n i) (hF : ∀ i ∈ G, Firm W c k z a i)
    (hdec : ∀ n, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G) :
    (∀ n, 0 < W.lam n → z n 2 = W.lo n) ∧ KeepsItself W c z a := by
  have h1 : ∀ n, 0 < W.lam n → z n 2 = W.lo n := fun n hn => by
    by_contra hne
    have h2 : W.lo n < z n 2 := lt_of_le_of_ne (hv.split_mem n).1 (Ne.symm hne)
    refine hv.split_unbeaten n (W.lo n) ⟨le_rfl, (hv.split_mem n).1.trans (hv.split_mem n).2⟩ ⟨G, hdec n, fun i hi => ?_⟩
    refine CoreBrokenPromise.gain_split b ho hv (hl n).owned.1 (hl n).room hn ?_
    rw [VInf.Plain.lab]
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith [hup i hi n])
  refine ⟨h1, fun n t ht ⟨H, hH, hg⟩ => ?_⟩
  obtain ⟨i, hiG, hiH⟩ := decisive_meet ((W.rl n).weights_nonneg _ (part_nonneg b hv hl n)) (W.keep.quota b.quota n) (hdec n) hH
  obtain ⟨s0⟩ := ‹Nonempty S›
  have hain : ∀ m, W.ℓ i * kN (W.full c) plain z m < ain (W.house c) i (a i) m := fun m => (lt_div_iff₀ (hl m).owned.1).1 (hup i hiG m)
  have hup' : ∀ m, W.ℓ i * z m 0 < a i m := fun m => by
    have := hain (ich m s0)
    rwa [CoreReads.ain_next (ipar_ich m s0), CoreReads.kN_next (ipar_ich m s0)] at this
  have hx : W.ℓ i ≤ W.x0 i := by
    have := hain ⟨0, Fin.elim0⟩
    have h0 : ipar (⟨0, Fin.elim0⟩ : IHist S) = none := rfl
    rw [CoreReads.ain_root h0, CoreReads.kN_root h0] at this
    exact (lt_of_mul_lt_mul_right this b.reg.K0_pos.le).le
  have ha : ∀ m, 0 < a i m := fun m => (mul_pos (hℓ i hiG) (hm0.trans_le (hband m).1)).trans (hup' m)
  obtain ⟨yl, hyl, hyl'⟩ := CompleteLoopAmendForever.income_floor b ho hm0 hcT hv.split_mem (fun n => (hband n).1) hcap i (hℓ i hiG) (c := c)
  have hfl := CompleteLoopOutcomes.even_floor b ho hv (fun n =>
    (by linarith [b.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans (CompleteLoopGroupExit.return_left b (hl n))) hyl hyl'
  refine firm_no_gain b ho hv hl ha hx (fun m => (hup' m).le) (hF i hiG)
    (mul_pos hyl (Real.rpow_pos_of_pos (by linarith [b.β_lt_one i]) _)) hfl (X := M) (fun m => ?_)
    (fun m hm => by rw [h1 m hm]; exact (ht m).1.1) (fun m => (ht m).1.2) (hg i hiH)
  refine le_trans ?_ (hband m).2
  rw [hv.clear m]
  exact single_le_sum (f := fun j => a j m) (fun j _ => (hv.limits j m).1) (mem_univ i)

/-! ## Yearly numbers -/

section Witness

open CompleteLoopLongShareWorkers CompleteLoopOneOutcome CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopVoteMarket CoreSellFirst

/-- The numbers of the economy at rest. `x` is the part held, for one unit of capital. -/
theorem firm_numbers {x : ℝ} (hx : 7 / 10 ≤ x) :
    let e := x / 24 + 61 * 73 / 39600
    let g := 1 / e * (17 / 500 * (1 / e)) / (1 / e + 17 / 500 * (1 / e))
    17 / 500 * (1 / e) * (25 / 24) ≤ g * (25 / 24 - 73 / 19800) ^ 2 ∧ 73 / 19800 ≤ 2 * g * (25 / 24 - 73 / 19800) * ((x - 1 / 2) / 24) := by
  intro e g
  have he : 0 < e := by show 0 < x / 24 + 61 * 73 / 39600; linarith
  have hg : g = 17 / 517 * (1 / e) := by show 1 / e * (17 / 500 * (1 / e)) / (1 / e + 17 / 500 * (1 / e)) = _; field_simp; norm_num
  rw [hg]
  constructor
  · have := one_div_pos.2 he
    nlinarith
  · rw [show 2 * (17 / 517 * (1 / e)) * (25 / 24 - 73 / 19800) * ((x - 1 / 2) / 24)
      = 2 * (17 / 517) * (25 / 24 - 73 / 19800) * ((x - 1 / 2) / 24) / e by ring, le_div_iff₀ he]
    show 73 / 19800 * (x / 24 + 61 * 73 / 39600) ≤ _
    linarith

/-- **At rest, 70% of all claims for half of the work is enough (PROVED).** -/
theorem rest_firm {K q s : ℝ} (hK : 0 < K) (hq : 0 < q) (hD : (fixedL (restP K q)).D K = q)
    (hR : 24 / 25 * (33 / 100 * (fixedL (restP K q)).Y q K / K + 23 / 25) = 1) (hs : s ∈ Set.Icc (7 / 10 : ℝ) 1) :
    Firm (restW K q s) q 0 (still K q 0) (fun j _ => (restW K q s).x0 j * K) 0 := by
  obtain ⟨b, ho, hv, hl, -⟩ := rest_votes hK hq hD hR (s := s) ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨hr, hw, hy, hk⟩ := rest_prices hK hD hR hl
  set W := restW K q s with hW
  have hx0 : W.x0 0 = s := rfl
  have he : ∀ n, eatN W q (still K q 0) (fun j _ => W.x0 j * K) 0 n = (s / 24 + 61 * 73 / 39600) * K := fun n => by
    show W.r q (still K q 0) n * ain (W.house q) 0 (fun _ => W.x0 0 * K) n + 1 / 2 * wgN (W.full q) plain (still K q 0) n - W.x0 0 * K = _
    have : ain (W.house q) 0 (fun _ => W.x0 0 * K) n = s * K := by unfold ain; split <;> rfl
    rw [this, hr, hw, hx0]; ring
  have he0 : 0 < s / 24 + 61 * 73 / 39600 := by linarith [hs.1]
  have hb : ∀ n, bite W q (still K q 0) n = 73 / 19800 := fun n => by
    show (1 - 0) * (1 / 100 * yN (W.full q) plain (still K q 0) n) / kN (W.full q) plain (still K q 0) n = _
    rw [hy, hk]; field_simp; norm_num
  have hm : ∀ n, margin W q (still K q 0) (fun j _ => W.x0 j * K) 0 n = (s - 1 / 2) / 24 * K := fun n => by
    unfold margin
    rw [he, hr, hw, hk]
    show _ - 1 / 2 * (_ - K) = _
    ring
  have hA : ∀ n, bend W q (still K q 0) (fun j _ => W.x0 j * K) 0 n = 1 / (s / 24 + 61 * 73 / 39600) * (1 / K) := fun n => by
    unfold bend; rw [he]
    show 2 / _ = _
    field_simp
  have hp : ∀ n, claimPrice W q (still K q 0) (fun j _ => W.x0 j * K) 0 0 n = 1 := fun n =>
    (claim_fix ho 0 n).2 fun h => one_ne_zero (α := ℝ) h.1
  obtain ⟨n1, n2⟩ := firm_numbers hs.1
  refine firm_of_one b ho hv (fun n => mul_pos (by rw [hx0]; linarith [hs.1]) hK) (θ := 17 / 500 * (1 / (s / 24 + 61 * 73 / 39600)) * (1 / K)) (by positivity) fun n => ?_
  have hpay : paysAt W q (still K q 0) (claimPrice W q (still K q 0) (fun j _ => W.x0 j * K) 0 0) n = 25 / 24 := by
    unfold paysAt; rw [hp, hr]; ring
  rw [hm, hb, hr, hpay, hp, hA]
  set e := s / 24 + 61 * 73 / 39600 with hed
  have hKi : 0 < 1 / K := one_div_pos.2 hK
  have e1 : 1 / e * (1 / K) * (17 / 500 * (1 / e) * (1 / K) * 1) / (1 / e * (1 / K) + 17 / 500 * (1 / e) * (1 / K) * 1)
      = 1 / e * (17 / 500 * (1 / e)) / (1 / e + 17 / 500 * (1 / e)) * (1 / K) := by field_simp
  rw [e1]
  refine ⟨mul_nonneg (by linarith [hs.1]) hK.le, by norm_num, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right n1 hKi.le
    linarith
  · refine n2.trans (le_of_eq ?_)
    field_simp

/-- **One economy, two answers (PROVED).** Yearly numbers: patience `0.96`, curvature two, a levy of 1%, and two households that do half of the work each. Votes are by claims, and the whole split is on the
ballot. The first household holds the part `s` of all claims at every date, and alone it is decisive when `s` is above a half. When `s` is one, the other holds nothing.

1. For every `s` from `0.7` to one, the levy falls on work at every node and the rule keeps itself.
2. For every `s` from a half to `0.50002`, the levy falls on work at every node too, and the rule does **not** keep itself. -/
theorem gap_witness : ∃ K q : ℝ, 0 < K ∧ 0 < q ∧
    (∀ s ∈ Set.Icc (7 / 10 : ℝ) 1, ∃ z a, (restW K q s).VoteEq q z a ∧ (∀ n, z n 2 = 0 ∧ xN ((restW K q s).full q) plain z a n 0 = s) ∧
      KeepsItself (restW K q s) q z a) ∧
    ∀ s ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + 1 / 50000), ∃ z a, (restW K q s).VoteEq q z a ∧ (∀ n, z n 2 = 0 ∧ xN ((restW K q s).full q) plain z a n 0 = s) ∧
      ¬ KeepsItself (restW K q s) q z a := by
  obtain ⟨K, q, hK, hq, hD, hR⟩ := rest_level
  refine ⟨K, q, hK, hq, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨b, ho, hv, hl, hx⟩ := rest_votes hK hq hD hR (s := s) ⟨by linarith [hs.1], hs.2⟩
    refine ⟨_, _, hv, fun n => ⟨rfl, hx n 0⟩, (firm_keeps b ho hv hl (m0 := K) (M := K) (cT := q) hK hq (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => le_rfl)
      (G := {0}) (fun i _ => by show (0 : ℝ) < 1 / 2; norm_num) (fun i hi n => ?_) (fun i hi => ?_) fun n => ?_).2⟩
    · rw [mem_singleton.1 hi, hx n 0]
      show 1 / 2 < s
      linarith [hs.1]
    · rw [mem_singleton.1 hi]; exact rest_firm hK hq hD hR hs
    · have e : xN ((restW K q s).full q) plain (still K q 0) (fun j _ => (restW K q s).x0 j * K) n = ![s, 1 - s] := funext (hx n)
      show 1 / 2 * ∑ i, xN ((restW K q s).full q) plain (still K q 0) (fun j _ => (restW K q s).x0 j * K) n i
        < ∑ i ∈ {0}, xN ((restW K q s).full q) plain (still K q 0) (fun j _ => (restW K q s).x0 j * K) n i
      rw [e, sum_singleton, Fin.sum_univ_two]
      show 1 / 2 * (s + (1 - s)) < s
      linarith [hs.1]
  · obtain ⟨z, a, h1, h2, -, -, h3⟩ := replan_at hK hq hD hR s hs
    exact ⟨z, a, h1, fun n => ⟨(h2 n).1, (h2 n).2.1⟩, h3⟩

end Witness

end CoreGapHolds

#print axioms CoreGapHolds.less_costs
#print axioms CoreGapHolds.node_pays
#print axioms CoreGapHolds.firm_of_one
#print axioms CoreGapHolds.firm_no_gain
#print axioms CoreGapHolds.firm_keeps
#print axioms CoreGapHolds.firm_numbers
#print axioms CoreGapHolds.rest_firm
#print axioms CoreGapHolds.gap_witness
