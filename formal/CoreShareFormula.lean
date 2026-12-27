/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreOneWhenUnlike

/-!
# How a part of all claims moves

A certain future with financing open. Everybody has one patience and one curvature, and holds some claims at every date. Let `h(t)` be what all wages from date `t` on are worth,
divided by what all claims are worth at `t`.

## PROVED

- `share_formula`: `x_j(t) - l_j = (x_j(0) - l_j) (1 + h(t)) / (1 + h(0))` for every household `j`, where `x_j` is its part of all claims and `l_j` its part of all work. So
  one common factor moves everybody away from, or back to, their part of the work.
- `meals_fixed`: everybody eats a fixed part of all meals at every date.
- `small_falls_iff`: the part of a household that starts below its part of the work falls between two dates exactly when `h` rises between them.

The levy, its split and the votes may be anything. They enter through `h` alone.

## NEGATIVE

- `share_still_NEGATIVE`: a rule held for ever by the larger owner doesn't by itself shrink the smaller owner's part. Yearly numbers, votes by claims, a levy that falls on work at every date for
  ever, and an owner who alone is decisive at every date. The smaller owner's part never moves.

So a lock on the rule is not a law of rising concentration. What the lock does is to keep the levy off claims.

## Limits

- Everybody holds claims at every date **by hypothesis**. When somebody runs out of claims the formula does not apply.
- The setting is `Givens`: nothing from claims' earnings goes to compute (`topUp` is zero), the return falls fast enough with capital (`falls`, `fast`), and capital starts and stays in a band.
- No risk, no closures, one patience and one curvature. When patience differs, claims go to the most patient (`CompleteLoopLongShare`), whatever the rule.
- `h` comes out of the outcome. How a rule moves `h` is **OPEN** here. `CompleteLoopAmendShare.vote_decides_share` has an example on two dates.
-/

namespace CoreShareFormula

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopOneOutcome CompleteLoopLongShareWorkers CompleteLoopLongShare CorePriceWhenShut CoreOneWhenUnlike
open CompleteLoopTreeRangeInfinite (ich ipar_ich)
open CorePartPrices (eatN)

/-! ## On sequences -/

/-- What `w` from `t` on is worth at the returns `r`. -/
noncomputable def worthFrom (r w : ℕ → ℝ) (t : ℕ) : ℝ := ∑' s, w (t + s) / ∏ u ∈ range s, r (t + u + 1)

section Seq

variable {q r w : ℕ → ℝ} {β lo hi wb : ℝ}

theorem price_ratio (hq : ∀ t, 0 < q t) (h : ∀ t, q t = q (t + 1) * r (t + 1)) (t : ℕ) :
    ∀ s, 0 < ∏ u ∈ range s, r (t + u + 1) ∧ (∏ u ∈ range s, r (t + u + 1))⁻¹ = q (t + s) / q t := by
  intro s
  induction s with
  | zero => simp [(hq t).ne']
  | succ s ih =>
    have h1 : 0 < r (t + s + 1) := pos_of_mul_pos_right (by rw [← h]; exact hq _) (hq (t + s + 1)).le
    rw [prod_range_succ, mul_inv, ih.2]
    refine ⟨mul_pos ih.1 h1, ?_⟩
    have := h (t + s)
    have h2 := (hq t).ne'
    have h3 := h1.ne'
    rw [show t + (s + 1) = t + s + 1 by ring]
    field_simp
    linarith

variable (hβ : 0 < β) (hβ1 : β < 1) (hlo : 0 < lo) (hq : ∀ t, lo * β ^ t ≤ q t ∧ q t ≤ hi * β ^ t) (h : ∀ t, q t = q (t + 1) * r (t + 1))
  (hw : ∀ t, 0 ≤ w t ∧ w t ≤ wb)
include hβ hβ1 hlo hq h hw

omit hβ1 in
theorem term_le (t s : ℕ) : 0 ≤ w (t + s) / ∏ u ∈ range s, r (t + u + 1) ∧
    w (t + s) / ∏ u ∈ range s, r (t + u + 1) ≤ wb * (hi / lo) * β ^ s := by
  have hq0 : ∀ t, 0 < q t := fun t => (mul_pos hlo (pow_pos hβ t)).trans_le (hq t).1
  obtain ⟨h1, h2⟩ := price_ratio hq0 h t s
  refine ⟨div_nonneg (hw _).1 h1.le, ?_⟩
  rw [div_eq_mul_inv, h2]
  have h3 : q (t + s) / q t ≤ hi / lo * β ^ s := by
    rw [div_le_iff₀ (hq0 t)]
    have h4 := (hq (t + s)).2
    have h5 : 0 ≤ hi / lo * β ^ s := by
      have : 0 < hi * β ^ s := (hq0 s).trans_le (hq s).2
      have : 0 < hi := pos_of_mul_pos_left this (pow_pos hβ s).le
      positivity
    have h6 := mul_le_mul_of_nonneg_left (hq t).1 h5
    refine h4.trans (le_trans (le_of_eq ?_) h6)
    rw [pow_add]; field_simp
  calc w (t + s) * (q (t + s) / q t) ≤ wb * (hi / lo * β ^ s) :=
        mul_le_mul (hw _).2 h3 (div_pos (hq0 _) (hq0 _)).le ((hw 0).1.trans (hw 0).2)
    _ = _ := by ring

theorem worth_summable (t : ℕ) : Summable fun s => w (t + s) / ∏ u ∈ range s, r (t + u + 1) :=
  Summable.of_nonneg_of_le (fun s => (term_le hβ hlo hq h hw t s).1) (fun s => (term_le hβ hlo hq h hw t s).2)
    ((summable_geometric_of_lt_one hβ.le hβ1).mul_left _)

/-- What wages are worth is bounded, and follows its recursion. -/
theorem worth_facts (t : ℕ) : 0 ≤ worthFrom r w t ∧ worthFrom r w t ≤ wb * (hi / lo) * (1 - β)⁻¹ ∧
    worthFrom r w (t + 1) = r (t + 1) * (worthFrom r w t - w t) := by
  have hs := worth_summable hβ hβ1 hlo hq h hw
  have hq0 : ∀ t, 0 < q t := fun t => (mul_pos hlo (pow_pos hβ t)).trans_le (hq t).1
  have hr : 0 < r (t + 1) := pos_of_mul_pos_right (by rw [← h]; exact hq0 _) (hq0 (t + 1)).le
  refine ⟨tsum_nonneg fun s => (term_le hβ hlo hq h hw t s).1, ?_, ?_⟩
  · rw [← tsum_geometric_of_lt_one hβ.le hβ1, ← tsum_mul_left]
    exact (hs t).tsum_le_tsum (fun s => (term_le hβ hlo hq h hw t s).2) ((summable_geometric_of_lt_one hβ.le hβ1).mul_left _)
  · have h1 : worthFrom r w t = w t + ∑' s, w (t + (s + 1)) / ∏ u ∈ range (s + 1), r (t + u + 1) := by
      unfold worthFrom
      rw [(hs t).tsum_eq_zero_add]
      simp
    rw [h1, add_sub_cancel_left, ← tsum_mul_left]
    unfold worthFrom
    refine tsum_congr fun s => ?_
    rw [prod_range_succ', show t + (s + 1) = t + 1 + s by ring]
    have e : ∏ u ∈ range s, r (t + (u + 1) + 1) = ∏ u ∈ range s, r (t + 1 + u + 1) := prod_congr rfl fun u _ => by
      rw [show t + (u + 1) + 1 = t + 1 + u + 1 by ring]
    rw [e, add_zero]
    have h2 := (price_ratio hq0 h (t + 1) s).1.ne'
    field_simp

omit hw in
/-- What grows at the return and stays bounded is zero. -/
theorem bounded_zero {e : ℕ → ℝ} {B : ℝ} (he : ∀ t, e (t + 1) = r (t + 1) * e t) (hB : ∀ t, |e t| ≤ B) (t : ℕ) : e t = 0 := by
  have hq0 : ∀ t, 0 < q t := fun t => (mul_pos hlo (pow_pos hβ t)).trans_le (hq t).1
  have h1 : ∀ t, q t * e t = q 0 * e 0 := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [← ih, he, h t]; ring
  have h2 : Tendsto (fun t => |q t * e t|) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun t => hi * B * β ^ t) (fun t => abs_nonneg _) (fun t => ?_) ?_
    · rw [abs_mul, abs_of_pos (hq0 t)]
      calc q t * |e t| ≤ hi * β ^ t * B := mul_le_mul (hq t).2 (hB t) (abs_nonneg _) ((hq0 t).le.trans (hq t).2)
        _ = _ := by ring
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).const_mul (hi * B)
  have h3 : |q 0 * e 0| = 0 := tendsto_nhds_unique (by simpa only [h1] using tendsto_const_nhds (x := |q 0 * e 0|) (f := atTop (α := ℕ))) h2
  have h4 := h1 t
  rw [abs_eq_zero.1 h3] at h4
  exact (mul_eq_zero.1 h4).resolve_left (hq0 t).ne'

end Seq

/-! ## In the core -/

section Core

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {W : VInf Unit I κ J} [W.Plain] {lbar c m0 M cT e : ℝ} {k : ℕ}
  {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}

variable (W c z) in
/-- What all wages from date `t` on are worth, divided by what all claims are worth at `t`. -/
noncomputable def wagesToClaims (t : ℕ) : ℝ :=
  worthFrom (fun t => W.r c z (at' t)) (fun t => wgN (W.full c) plain z (at' t)) t / (W.r c z (at' t) * kN (W.full c) plain z (at' t))

variable (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT) (hk : ∀ n, W.kap n = 1)
  (hβ : ∀ i j, W.P.β i = W.P.β j) (hσ : ∀ i j, W.σ i = W.σ j) (ha : ∀ j n, 0 < a j n)
include G h hk hβ hσ ha

omit [W.Plain] in
/-- One growth of meals for all. -/
theorem grow_alike (i j : I) (n : IHist Unit) : eatN W c z a j (ich n ()) * eatN W c z a i n = eatN W c z a i (ich n ()) * eatN W c z a j n := by
  have hσ0 : 0 < W.σ i := by linarith [G.base.σ_gt_one i]
  have hcp : ∀ j n, 0 < eatN W c z a j n := fun j n => h.votes.pos j n
  have eu : ∀ j, eatN W c z a j n ^ (-W.σ i) = W.P.β i * W.r c z (ich n ()) * eatN W c z a j (ich n ()) ^ (-W.σ i) := fun j => by
    have h0 : ∀ m, claimPrice W c z a k j m = 1 := fun m =>
      (claim_fix G.ok j m).2 fun hF => zero_ne_one (hF.1.symm.trans (hk m))
    have h1 := wt_mean G.ok h.votes j (claimPrice W c z a k j) n
    rw [← (price_is_mean G.base G.ok h.votes (ha j) n).1, h0] at h1
    unfold wt paysAt at h1
    rw [Fintype.sum_unique, show (default : Unit) = () from rfl, h0, hβ j i, hσ j i, show (ich n ()).1 = n.1 + 1 from rfl, pow_succ] at h1
    have hp := G.ok.pr_sum n
    rw [Fintype.sum_unique, show (default : Unit) = () from rfl] at hp
    rw [hp] at h1
    refine mul_left_cancel₀ (mul_pos (pow_pos (G.base.reg.β_pos i) n.1) (G.ok.pr_pos n)).ne' ?_
    linarith
  have hr : 0 < W.r c z (ich n ()) := (by linarith [G.base.δ_lt_one] : (0 : ℝ) < 1 - W.P.δ).trans_le
    (CompleteLoopGroupExit.return_left G.base (h.links _))
  have hB := mul_pos (G.base.reg.β_pos i) hr
  have key : (eatN W c z a j (ich n ()) * eatN W c z a i n) ^ (-W.σ i) = (eatN W c z a i (ich n ()) * eatN W c z a j n) ^ (-W.σ i) := by
    rw [Real.mul_rpow (hcp _ _).le (hcp _ _).le, Real.mul_rpow (hcp _ _).le (hcp _ _).le, eu i, eu j]; ring
  have h2 := congrArg (fun x : ℝ => x ^ (-W.σ i)⁻¹) key
  rwa [Real.rpow_rpow_inv (mul_pos (hcp _ _) (hcp _ _)).le (by linarith), Real.rpow_rpow_inv (mul_pos (hcp _ _) (hcp _ _)).le (by linarith)] at h2

omit [W.Plain] in
/-- **Everybody eats a fixed part of all meals (PROVED).** -/
theorem meals_fixed (j : I) (t : ℕ) : eatN W c z a j (at' t) / ∑ i, eatN W c z a i (at' t) = eatN W c z a j (at' 0) / ∑ i, eatN W c z a i (at' 0) := by
  have hcp : ∀ j n, 0 < eatN W c z a j n := fun j n => h.votes.pos j n
  have hT : ∀ n, 0 < ∑ i, eatN W c z a i n := fun n => sum_pos (fun i _ => hcp i n) ⟨j, mem_univ j⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih, div_eq_div_iff (hT _).ne' (hT _).ne', mul_sum, mul_sum, ← at_succ]
    refine sum_congr rfl fun i _ => ?_
    rw [grow_alike G h hk hβ hσ ha i j]; ring

/-- The worth of wages to come, against claims, is not negative, and claims are worth something. -/
theorem parts (j : I) (t : ℕ) : 0 ≤ wagesToClaims W c z t ∧
    xN (W.full c) plain z a (at' t) j + W.ℓ j * wagesToClaims W c z t
      = eatN W c z a j (at' 0) / (∑ i, eatN W c z a i (at' 0)) * (1 + wagesToClaims W c z t) := by
  obtain ⟨fl, hfl, hS⟩ := side_of_all G h hk hβ hσ ha j
  have S := hS fl le_rfl
  set top := ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1) * M + W.prod.ω * W.prod.top M with htop
  set R := (W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1 with hR
  have hσ0 : 0 < W.σ j := by linarith [G.base.σ_gt_one j]
  have hβ0 := G.base.reg.β_pos j
  have hcp : ∀ j n, 0 < eatN W c z a j n := fun j n => h.votes.pos j n
  set C : ℕ → ℝ := fun t => ∑ i, eatN W c z a i (at' t) with hC
  have hC0 : ∀ t, 0 < C t := fun t => hfl.trans_le (S.eat _).1
  set r : ℕ → ℝ := fun t => W.r c z (at' t) with hr
  set w : ℕ → ℝ := fun t => wgN (W.full c) plain z (at' t) with hw
  set K : ℕ → ℝ := fun t => kN (W.full c) plain z (at' t) with hK
  -- the price of a unit at `t`
  set q : ℕ → ℝ := fun t => W.P.β j ^ t * C t ^ (-W.σ j) with hq
  have q1 : ∀ t, top ^ (-W.σ j) * W.P.β j ^ t ≤ q t ∧ q t ≤ fl ^ (-W.σ j) * W.P.β j ^ t := fun t => by
    have h1 := S.eat (at' t)
    have hp := (pow_pos hβ0 t).le
    rw [hq]
    constructor
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hC0 t) h1.2 (by linarith)) hp
    · rw [mul_comm (fl ^ _)]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hfl h1.1 (by linarith)) hp
  have su : ∀ f : Unit → ℝ, ∑ s, f s = f () := fun f => Fintype.sum_unique f
  have q2 : ∀ t, q t = q (t + 1) * r (t + 1) := fun t => by
    have h1 := S.euler (at' t)
    have hp := G.ok.pr_sum (at' t)
    rw [su] at h1 hp
    rw [hp, at_succ] at h1
    have h2 : C t ^ (-W.σ j) = W.P.β j * (C (t + 1) ^ (-W.σ j) * r (t + 1)) := by
      refine mul_left_cancel₀ (G.ok.pr_pos (at' t)).ne' ?_
      show W.pr (at' t) * (∑ i, eatN W c z a i (at' t)) ^ (-W.σ j) = _
      rw [mul_one] at h1
      rw [h1, hC, hr]; ring
    rw [hq]
    dsimp only
    rw [h2, pow_succ]; ring
  have htop0 : 0 < top := (hC0 0).trans_le (S.eat _).2
  have w1 : ∀ t, 0 ≤ w t ∧ w t ≤ W.prod.ω * W.prod.top M := fun t => ⟨(h.links _).covers.2.le, (G.wage_in h _).2⟩
  have F := worth_facts (r := r) (w := w) hβ0 (G.base.β_lt_one j) (Real.rpow_pos_of_pos htop0 _) q1 q2 w1
  set H := worthFrom r w with hH
  set Hb := W.prod.ω * W.prod.top M * (fl ^ (-W.σ j) / top ^ (-W.σ j)) * (1 - W.P.β j)⁻¹ with hHb
  have hr0 : ∀ t, 0 < r t ∧ r t ≤ R := fun t => ⟨by have := (G.ret_le h (at' t)).1; show 0 < W.r c z (at' t); linarith [G.base.δ_lt_one], (G.ret_le h _).2⟩
  have hK0 : ∀ t, 0 < K t ∧ K t ≤ M := fun t => ⟨(h.links _).owned.1, (G.K_in h _).2⟩
  set A : ℕ → ℝ := fun t => ain (W.house c) j (a j) (at' t) with hA
  have hA0 : ∀ t, 0 ≤ A t ∧ A t ≤ K t := fun t => by
    have h1 : ∀ i, 0 ≤ ain (W.house c) i (a i) (at' t) := fun i => by
      cases t with
      | zero => rw [ain_zero]; exact mul_nonneg (G.base.x0_nonneg i) G.base.reg.K0_pos.le
      | succ t => rw [ain_succ]; exact (ha i _).le
    refine ⟨h1 j, ?_⟩
    show _ ≤ kN (W.full c) plain z (at' t)
    rw [← CoreReads.ain_sum G.base h.votes.clear]
    exact single_le_sum (f := fun i => ain (W.house c) i (a i) (at' t)) (fun i _ => h1 i) (mem_univ j)
  set p := eatN W c z a j (at' 0) / ∑ i, eatN W c z a i (at' 0) with hp
  have hp0 : 0 ≤ p ∧ p ≤ 1 := ⟨(div_pos (hcp _ _) (hC0 0)).le, (div_le_one (hC0 0)).2 (single_le_sum (f := fun i => eatN W c z a i (at' 0)) (fun i _ => (hcp i _).le) (mem_univ j))⟩
  have hℓ : 0 ≤ W.ℓ j ∧ W.ℓ j ≤ 1 := ⟨G.base.ℓ_nonneg j, by rw [← G.base.ℓ_sum]; exact single_le_sum (fun i _ => G.base.ℓ_nonneg i) (mem_univ j)⟩
  -- the gap in the worth of all that `j` has
  have zero := bounded_zero (r := r) hβ0 (G.base.β_lt_one j) (Real.rpow_pos_of_pos htop0 _) q1 q2
    (e := fun t => r t * A t + W.ℓ j * H t - p * (r t * K t + H t)) (B := R * M + Hb) (fun t => ?_) (fun t => ?_)
  · have h1 := zero t
    have h2 : 0 < r t * K t := mul_pos (hr0 t).1 (hK0 t).1
    refine ⟨div_nonneg (F t).1 h2.le, ?_⟩
    have e1 : xN (W.full c) plain z a (at' t) j = A t / K t := rfl
    have e2 : wagesToClaims W c z t = H t / (r t * K t) := rfl
    rw [e1, e2]
    have h3 := (hr0 t).1.ne'
    have h4 := (hK0 t).1.ne'
    field_simp
    linarith
  · have h1 := (F t).2.2
    have h2 : A (t + 1) = a j (at' t) := ain_succ (W := W) (c := c) j (a j) t
    have h3 : K (t + 1) = z (at' t) 0 := by
      show kN (W.full c) plain z (at' (t + 1)) = _
      rw [← at_succ, CoreForgetsStart.kN_ich]
    have h4 : C t = r t * K t + w t - z (at' t) 0 := together G h (at' t)
    have h5 : eatN W c z a j (at' t) = r t * A t + W.ℓ j * w t - a j (at' t) := by
      show W.r c z (at' t) * ain (W.house c) j (a j) (at' t) + W.y c z j (at' t) - a j (at' t) = _
      rw [VInf.Plain.y]
    have h6 : eatN W c z a j (at' t) = p * C t := by
      rw [hp, ← meals_fixed G h hk hβ hσ ha j t, div_mul_cancel₀ _ (hC0 t).ne']
    rw [h1, h2, h3]
    have h7 : a j (at' t) = r t * A t + W.ℓ j * w t - p * C t := by linarith
    have h8 : z (at' t) 0 = r t * K t + w t - C t := by linarith
    rw [h7, h8]; ring
  · have h1 := F t
    have h2 := mul_le_mul (hr0 t).2 (hK0 t).2 (hK0 t).1.le ((hr0 t).1.le.trans (hr0 t).2)
    have h3 := mul_nonneg (hr0 t).1.le (hA0 t).1
    have h4 := mul_le_mul_of_nonneg_left (hA0 t).2 (hr0 t).1.le
    have h5 := mul_nonneg hℓ.1 h1.1
    have h6 := mul_le_of_le_one_left h1.1 hℓ.2
    have h7 : 0 ≤ r t * K t + H t := add_nonneg (mul_nonneg (hr0 t).1.le (hK0 t).1.le) h1.1
    have h8 := mul_nonneg hp0.1 h7
    have h9 := mul_le_of_le_one_left h7 hp0.2
    have h10 : H t ≤ Hb := h1.2.1
    rw [abs_le]
    constructor <;> linarith

/-- **How a part of all claims moves (PROVED).** Everybody's distance from their own part of the work moves by one common factor. The factor is one plus the worth of all wages to come
against all claims, now over then. -/
theorem share_formula (j : I) (t : ℕ) : xN (W.full c) plain z a (at' t) j - W.ℓ j
    = (xN (W.full c) plain z a (at' 0) j - W.ℓ j) * ((1 + wagesToClaims W c z t) / (1 + wagesToClaims W c z 0)) := by
  obtain ⟨-, h1⟩ := parts G h hk hβ hσ ha j t
  obtain ⟨h2, h3⟩ := parts G h hk hβ hσ ha j 0
  have h4 : 1 + wagesToClaims W c z 0 ≠ 0 := by linarith
  field_simp
  linear_combination (1 + wagesToClaims W c z 0) * h1 - (1 + wagesToClaims W c z t) * h3

/-- **When the part of a small owner falls (PROVED).** Take a household that starts with less than its part of the work. Its part of all claims is smaller at date `u` than at date `t` exactly
when the worth of wages to come against claims is larger at `u`. -/
theorem small_falls_iff {j : I} (hs : xN (W.full c) plain z a (at' 0) j < W.ℓ j) (t u : ℕ) :
    xN (W.full c) plain z a (at' u) j < xN (W.full c) plain z a (at' t) j ↔ wagesToClaims W c z t < wagesToClaims W c z u := by
  have h1 := share_formula G h hk hβ hσ ha j t
  have h2 := share_formula G h hk hβ hσ ha j u
  have h3 := (parts G h hk hβ hσ ha j 0).1
  have h4 : xN (W.full c) plain z a (at' u) j - xN (W.full c) plain z a (at' t) j
      = -((W.ℓ j - xN (W.full c) plain z a (at' 0) j) / (1 + wagesToClaims W c z 0) * (wagesToClaims W c z u - wagesToClaims W c z t)) := by
    have : xN (W.full c) plain z a (at' u) j - xN (W.full c) plain z a (at' t) j
      = (xN (W.full c) plain z a (at' u) j - W.ℓ j) - (xN (W.full c) plain z a (at' t) j - W.ℓ j) := by ring
    rw [this, h1, h2]; ring
  have h5 : 0 < (W.ℓ j - xN (W.full c) plain z a (at' 0) j) / (1 + wagesToClaims W c z 0) := div_pos (by linarith) (by linarith)
  constructor
  · intro h6
    have h7 : 0 < (W.ℓ j - xN (W.full c) plain z a (at' 0) j) / (1 + wagesToClaims W c z 0) * (wagesToClaims W c z u - wagesToClaims W c z t) := by linarith
    linarith [pos_of_mul_pos_right h7 h5.le]
  · intro h6
    linarith [mul_pos h5 (sub_pos.2 h6)]

end Core

/-! ## A lock that moves nothing -/

/-- **A rule held for ever does not by itself shrink the small owner's part (NEGATIVE).** Yearly numbers, a levy of 1%, votes by claims. The first household holds any part `s` of all claims
above a half and below one, and alone is decisive at every date. The levy falls on work at every date, for ever. The parts of both never move. The outcome meets every condition of `share_formula`. -/
theorem share_still_NEGATIVE : ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 1, ∃ z a, (restW K q s).VoteEq q z a ∧
    (∀ n, z n 2 = 0 ∧ 0 < (restW K q s).lam n ∧
      VotingPower.Decisive (((restW K q s).rl n).weights (xN ((restW K q s).full q) plain z a n)) ((restW K q s).rl n).quota {0}) ∧
    (∀ n, xN ((restW K q s).full q) plain z a n 0 = s ∧ xN ((restW K q s).full q) plain z a n 1 = 1 - s) ∧
    (∃ e, Givens (restW K q s) (1 / 50) 0 K K q e) ∧ Out (restW K q s) q z a K K q ∧ ∀ j n, 0 < a j n := by
  obtain ⟨K, q, hK, hq, h⟩ := any_division_witness
  refine ⟨K, q, hK, hq, fun s hs => ?_⟩
  obtain ⟨z, a, hv, h1, h2, -⟩ := h s ⟨hs.1.le, hs.2⟩
  have b := restW_base (s := s) hK hq ⟨by linarith [hs.1], hs.2.le⟩
  have ho : InfOK (restW K q s) (1 / 50) 0 := line_ok rfl rfl rfl
  have hcq : capTot (restW K q s).P = q := by show ∑ _j : Fin 1, q = q; simp
  have hk : ∀ n, kN ((restW K q s).full q) plain z n = K := fun n => by
    rcases hp : ipar n with _ | m
    · rw [CoreReads.kN_root hp]; rfl
    · obtain ⟨u, rfl⟩ := CompleteLoopTreeRangeInfinite.ich_of_par hp
      rw [CoreForgetsStart.kN_ich]; exact (h1 m).1
  have hx : ∀ n, xN ((restW K q s).full q) plain z a n 0 = s ∧ xN ((restW K q s).full q) plain z a n 1 = 1 - s := fun n => by
    have h3 : ∀ j, xN ((restW K q s).full q) plain z a n j = ain ((restW K q s).house q) j (a j) n / kN ((restW K q s).full q) plain z n := fun _ => rfl
    rw [h3, h3, hk]
    rcases hp : ipar n with _ | m
    · rw [CoreReads.ain_root hp, CoreReads.ain_root hp]
      show s * K / K = s ∧ (1 - s) * K / K = 1 - s
      rw [mul_div_cancel_right₀ _ hK.ne', mul_div_cancel_right₀ _ hK.ne']; exact ⟨rfl, rfl⟩
    · rw [CoreReads.ain_next hp, CoreReads.ain_next hp, (h2 m).1, (h2 m).2, mul_div_cancel_right₀ _ hK.ne', mul_div_cancel_right₀ _ hK.ne']; exact ⟨rfl, rfl⟩
  have hl := links_when_kept b ho rfl hcq.ge hK hv (fun n => (h1 n).1.ge) fun n => (h1 n).2.1.trans hcq.symm
  obtain ⟨f0, f1, f2⟩ := CoreForgetsStart.twin_falls hq
  refine ⟨z, a, hv, fun n => ⟨(h1 n).2.2, by show (0 : ℝ) < 1 / 100; norm_num, ?_⟩, hx, ⟨1 - CompleteLoopJoins.theta (CompleteLoopOneOutcome.twinP q),
    { base := b, ok := ho, m0_pos := hK, cT_pos := hq, start := ⟨le_rfl, le_rfl⟩, room := hcq.ge, rent_only := rfl, e_nonneg := f0, falls := f1, fast := f2 1 le_rfl }⟩,
    ⟨hv, hl, fun n => ⟨(h1 n).1.ge, (h1 n).1.le⟩, fun n => (h1 n).2.1.ge⟩, fun j n => ?_⟩
  · show 1 / 2 * ∑ i, xN ((restW K q s).full q) plain z a n i < ∑ i ∈ {0}, xN ((restW K q s).full q) plain z a n i
    rw [Fin.sum_univ_two, sum_singleton, (hx n).1, (hx n).2]; linarith [hs.1]
  · fin_cases j
    · show 0 < a 0 n; rw [(h2 n).1]; exact mul_pos (by linarith [hs.1]) hK
    · show 0 < a 1 n; rw [(h2 n).2]; exact mul_pos (by linarith [hs.2]) hK

end CoreShareFormula

#print axioms CoreShareFormula.price_ratio
#print axioms CoreShareFormula.term_le
#print axioms CoreShareFormula.worth_summable
#print axioms CoreShareFormula.worth_facts
#print axioms CoreShareFormula.bounded_zero
#print axioms CoreShareFormula.grow_alike
#print axioms CoreShareFormula.meals_fixed
#print axioms CoreShareFormula.parts
#print axioms CoreShareFormula.share_formula
#print axioms CoreShareFormula.small_falls_iff
#print axioms CoreShareFormula.share_still_NEGATIVE
