/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreJointTuple

/-!
# Firms, free entry and several sectors at the prices of the complete core

The complete core has one production side: output `A K^α L^(1-α-γ) C^γ`, with
compute rationed at capacity. The older capstones name three things they lack:
a firm that chooses its inputs, entry and exit, and several sectors. All three
follow from the core's own prices. No new equilibrium is needed.

## Results

- `no_profit` (**PROVED**): at a node of the core, let a firm of any size hire any
  capital, labour and compute at the prices in force, each paid its part of
  output. Its output is at most its costs. The core's own inputs make output equal
  to costs. So the plan in force is a best choice for a firm that takes prices as
  given, incumbents earn nothing beyond the inputs, and no entrant earns more.
- `entry_cost_keeps_out` (**PROVED**): with any cost of entry above zero, every
  entrant loses. Without one an entrant at best breaks even, so how many firms
  there are is not decided, and does not matter for the economy.
- `sectors_add_up` (**PROVED**): let sectors with unlike input shares make goods
  that final output needs in fixed value shares. The best division of capital,
  labour and compute gives the core's production function, with input shares that
  are averages. So the core covers such an economy as it stands.
- `core_no_profit` (**PROVED**): `no_profit` read at a node of the core.

## Witness and NEGATIVE

- `entry_witness`: numbers for a firm that breaks even and an entrant that loses.
- `wrong_price_NEGATIVE`: with compute sold below its clearing price, a firm makes a
  profit without bound. So the price above unit cost is needed.
- `equal_split_NEGATIVE`: sectors that get equal parts of each input make less.

## Limits

- Returns to scale are constant. With a fixed cost, or a least size, this does not
  hold; `EndogenousEntryScale` has the case where no price-taking equilibrium
  exists.
- Sectors are joined by fixed value shares. Other ways of joining them are open.
- Firms take prices as given and hold no market power.
-/

namespace CoreFirms

open Finset

/-- Output of a firm. -/
noncomputable def make (A α ω γ k l c : ℝ) : ℝ := A * (k ^ α * l ^ ω * c ^ γ)

/-- What its inputs cost, when each input is paid its part of output `Y` for the
economy's `K`, `L` and `C`. -/
noncomputable def costs (Y α ω γ K L C k l c : ℝ) : ℝ :=
  α * Y / K * k + ω * Y / L * l + γ * Y / C * c

section Firm

variable {A α ω γ K L C : ℝ}

/-- **No firm of any size makes a profit at these prices (PROVED).** Constant returns:
the shares add up to one. The economy's own inputs break even. -/
theorem no_profit (hA : 0 < A) (hα : 0 ≤ α) (hω : 0 ≤ ω) (hγ : 0 ≤ γ) (h1 : α + ω + γ = 1)
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    (∀ k l c, 0 ≤ k → 0 ≤ l → 0 ≤ c →
      make A α ω γ k l c ≤ costs (make A α ω γ K L C) α ω γ K L C k l c) ∧
    make A α ω γ K L C = costs (make A α ω γ K L C) α ω γ K L C K L C := by
  constructor
  · intro k l c hk hl hc
    have h := Real.geom_mean_le_arith_mean3_weighted hα hω hγ (div_nonneg hk hK.le)
      (div_nonneg hl hL.le) (div_nonneg hc hC.le) h1
    rw [Real.div_rpow hk hK.le, Real.div_rpow hl hL.le, Real.div_rpow hc hC.le] at h
    have hKp := Real.rpow_pos_of_pos hK α
    have hLp := Real.rpow_pos_of_pos hL ω
    have hCp := Real.rpow_pos_of_pos hC γ
    have hY : 0 < make A α ω γ K L C := mul_pos hA (mul_pos (mul_pos hKp hLp) hCp)
    have h2 := mul_le_mul_of_nonneg_left h hY.le
    have e1 : make A α ω γ K L C * (k ^ α / K ^ α * (l ^ ω / L ^ ω) * (c ^ γ / C ^ γ))
        = make A α ω γ k l c := by
      unfold make; field_simp
    rw [e1] at h2
    refine h2.trans (le_of_eq ?_)
    unfold costs; ring
  · unfold costs
    rw [div_mul_cancel₀ _ hK.ne', div_mul_cancel₀ _ hL.ne', div_mul_cancel₀ _ hC.ne',
      ← add_mul, ← add_mul, h1, one_mul]

/-- **A cost of entry keeps every entrant out (PROVED).** -/
theorem entry_cost_keeps_out (hA : 0 < A) (hα : 0 ≤ α) (hω : 0 ≤ ω) (hγ : 0 ≤ γ)
    (h1 : α + ω + γ = 1) (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) {F : ℝ} (hF : 0 < F)
    {k l c : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (hc : 0 ≤ c) :
    make A α ω γ k l c - costs (make A α ω γ K L C) α ω γ K L C k l c - F < 0 := by
  linarith [(no_profit hA hα hω hγ h1 hK hL hC).1 k l c hk hl hc]

end Firm

/-! ## Several sectors -/

section Sectors

variable {M : Type*} [Fintype M]

/-- Final output from the goods of all sectors, in value shares `θ`. -/
noncomputable def final (θ : M → ℝ) (y : M → ℝ) : ℝ := ∏ m, y m ^ θ m

/-- The most that parts of a whole give, in the geometric mean with weights `w`: no
division does better than the one by weights. -/
theorem split_le {w : M → ℝ} (hw : ∀ m, 0 < w m) {W T : ℝ} (hW : ∑ m, w m = W) (hW0 : 0 < W)
    {x : M → ℝ} (hx : ∀ m, 0 ≤ x m) (hT : ∑ m, x m ≤ T) :
    ∏ m, x m ^ w m ≤ ∏ m, (w m / W * T) ^ w m := by
  have hT0 : 0 ≤ T := (sum_nonneg fun m _ => hx m).trans hT
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun m => w m / W)
    (fun m => x m / (w m / W)) (fun m _ => (div_pos (hw m) hW0).le)
    (by rw [← sum_div, hW, div_self hW0.ne'])
    (fun m _ => div_nonneg (hx m) (div_pos (hw m) hW0).le)
  have e : ∑ m, w m / W * (x m / (w m / W)) = ∑ m, x m :=
    sum_congr rfl fun m _ => mul_div_cancel₀ _ (div_pos (hw m) hW0).ne'
  rw [e] at h
  have h2 := h.trans hT
  have hn : 0 ≤ ∏ m, (x m / (w m / W)) ^ (w m / W) :=
    prod_nonneg fun m _ => Real.rpow_nonneg (div_nonneg (hx m) (div_pos (hw m) hW0).le) _
  have h3 := Real.rpow_le_rpow hn h2 hW0.le
  rw [← Real.finsetProd_rpow _ _ fun m _ =>
    Real.rpow_nonneg (div_nonneg (hx m) (div_pos (hw m) hW0).le) _] at h3
  have e2 : ∀ m, ((x m / (w m / W)) ^ (w m / W)) ^ W = x m ^ w m / (w m / W) ^ w m := fun m => by
    rw [← Real.rpow_mul (div_nonneg (hx m) (div_pos (hw m) hW0).le), div_mul_cancel₀ _ hW0.ne',
      Real.div_rpow (hx m) (div_pos (hw m) hW0).le]
  simp only [e2] at h3
  rw [prod_div_distrib] at h3
  have hD : 0 < ∏ m, (w m / W) ^ w m :=
    prod_pos fun m _ => Real.rpow_pos_of_pos (div_pos (hw m) hW0) _
  rw [div_le_iff₀ hD] at h3
  refine h3.trans (le_of_eq ?_)
  have e3 : ∀ m, (w m / W * T) ^ w m = (w m / W) ^ w m * T ^ w m := fun m =>
    Real.mul_rpow (div_pos (hw m) hW0).le hT0
  simp only [e3]
  rw [prod_mul_distrib, mul_comm]
  congr 1
  rw [← hW]
  exact Real.rpow_sum_of_nonneg hT0 fun m _ => (hw m).le

variable (θ A α ω γ : M → ℝ)

/-- The level of the joined production function. -/
noncomputable def level : ℝ :=
  (∏ m, A m ^ θ m) * ((∏ m, (θ m * α m / ∑ i, θ i * α i) ^ (θ m * α m))
    * (∏ m, (θ m * ω m / ∑ i, θ i * ω i) ^ (θ m * ω m))
    * ∏ m, (θ m * γ m / ∑ i, θ i * γ i) ^ (θ m * γ m))

variable {θ A α ω γ}

/-- Final output, with the sectors' inputs set out by input. -/
theorem final_make (hA : ∀ m, 0 < A m) {k l c : M → ℝ} (hk : ∀ m, 0 ≤ k m) (hl : ∀ m, 0 ≤ l m)
    (hc : ∀ m, 0 ≤ c m) :
    final θ (fun m => make (A m) (α m) (ω m) (γ m) (k m) (l m) (c m))
      = (∏ m, A m ^ θ m) * ((∏ m, k m ^ (θ m * α m)) * (∏ m, l m ^ (θ m * ω m))
        * ∏ m, c m ^ (θ m * γ m)) := by
  unfold final make
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun m _ => ?_
  have a1 := Real.rpow_nonneg (hk m) (α m)
  have a2 := Real.rpow_nonneg (hl m) (ω m)
  have a3 := Real.rpow_nonneg (hc m) (γ m)
  rw [Real.mul_rpow (hA m).le (mul_nonneg (mul_nonneg a1 a2) a3),
    Real.mul_rpow (mul_nonneg a1 a2) a3, Real.mul_rpow a1 a2, ← Real.rpow_mul (hk m),
    ← Real.rpow_mul (hl m), ← Real.rpow_mul (hc m), mul_comm (α m), mul_comm (ω m), mul_comm (γ m)]

/-- **Sectors add up to one production side (PROVED).** Sectors have unlike input shares
and levels. Whatever way capital, labour and compute are divided among them, final
output is at most the core's production function at the totals, with input shares
that are the averages of the sectors'. Division by those shares reaches it. -/
theorem sectors_add_up [Nonempty M] (hθ : ∀ m, 0 < θ m) (hA : ∀ m, 0 < A m) (hα : ∀ m, 0 < α m)
    (hω : ∀ m, 0 < ω m) (hγ : ∀ m, 0 < γ m) {K L C : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hC : 0 ≤ C) :
    (∀ k l c : M → ℝ, (∀ m, 0 ≤ k m) → (∀ m, 0 ≤ l m) → (∀ m, 0 ≤ c m) →
      ∑ m, k m ≤ K → ∑ m, l m ≤ L → ∑ m, c m ≤ C →
      final θ (fun m => make (A m) (α m) (ω m) (γ m) (k m) (l m) (c m))
        ≤ make (level θ A α ω γ) (∑ m, θ m * α m) (∑ m, θ m * ω m) (∑ m, θ m * γ m) K L C) ∧
    final θ (fun m => make (A m) (α m) (ω m) (γ m) (θ m * α m / (∑ i, θ i * α i) * K)
        (θ m * ω m / (∑ i, θ i * ω i) * L) (θ m * γ m / (∑ i, θ i * γ i) * C))
      = make (level θ A α ω γ) (∑ m, θ m * α m) (∑ m, θ m * ω m) (∑ m, θ m * γ m) K L C := by
  have hs : ∀ {b : M → ℝ}, (∀ m, 0 < b m) → 0 < ∑ m, θ m * b m := fun hb =>
    sum_pos (fun m _ => mul_pos (hθ m) (hb m)) univ_nonempty
  have hpart : ∀ {b : M → ℝ} {T : ℝ}, (∀ m, 0 < b m) → 0 ≤ T →
      ∏ m, (θ m * b m / (∑ i, θ i * b i) * T) ^ (θ m * b m)
        = (∏ m, (θ m * b m / ∑ i, θ i * b i) ^ (θ m * b m)) * T ^ ∑ m, θ m * b m :=
    fun {b T} hb hT => by
      have e : ∀ m, (θ m * b m / (∑ i, θ i * b i) * T) ^ (θ m * b m)
          = (θ m * b m / ∑ i, θ i * b i) ^ (θ m * b m) * T ^ (θ m * b m) := fun m =>
        Real.mul_rpow (div_pos (mul_pos (hθ m) (hb m)) (hs hb)).le hT
      simp only [e]
      rw [prod_mul_distrib, Real.rpow_sum_of_nonneg hT fun m _ => (mul_pos (hθ m) (hb m)).le]
  have hmake : make (level θ A α ω γ) (∑ m, θ m * α m) (∑ m, θ m * ω m) (∑ m, θ m * γ m) K L C
      = (∏ m, A m ^ θ m) * ((∏ m, (θ m * α m / (∑ i, θ i * α i) * K) ^ (θ m * α m))
        * (∏ m, (θ m * ω m / (∑ i, θ i * ω i) * L) ^ (θ m * ω m))
        * ∏ m, (θ m * γ m / (∑ i, θ i * γ i) * C) ^ (θ m * γ m)) := by
    rw [hpart hα hK, hpart hω hL, hpart hγ hC]
    unfold make level; ring
  have hq : ∀ {b : M → ℝ} {T : ℝ}, (∀ m, 0 < b m) → 0 ≤ T →
      ∀ m, 0 ≤ θ m * b m / (∑ i, θ i * b i) * T := fun hb hT m =>
    mul_nonneg (div_pos (mul_pos (hθ m) (hb m)) (hs hb)).le hT
  refine ⟨fun k l c hk hl hc h1 h2 h3 => ?_, ?_⟩
  · rw [hmake, final_make hA hk hl hc]
    have p0 : 0 ≤ ∏ m, A m ^ θ m := prod_nonneg fun m _ => Real.rpow_nonneg (hA m).le _
    have pk := split_le (fun m => mul_pos (hθ m) (hα m)) rfl (hs hα) hk h1
    have pl := split_le (fun m => mul_pos (hθ m) (hω m)) rfl (hs hω) hl h2
    have pc := split_le (fun m => mul_pos (hθ m) (hγ m)) rfl (hs hγ) hc h3
    have n1 : 0 ≤ ∏ m, l m ^ (θ m * ω m) := prod_nonneg fun m _ => Real.rpow_nonneg (hl m) _
    have n2 : 0 ≤ ∏ m, c m ^ (θ m * γ m) := prod_nonneg fun m _ => Real.rpow_nonneg (hc m) _
    have n3 : 0 ≤ ∏ m, (θ m * α m / (∑ i, θ i * α i) * K) ^ (θ m * α m) :=
      prod_nonneg fun m _ => Real.rpow_nonneg (hq hα hK m) _
    have n4 : 0 ≤ ∏ m, (θ m * ω m / (∑ i, θ i * ω i) * L) ^ (θ m * ω m) :=
      prod_nonneg fun m _ => Real.rpow_nonneg (hq hω hL m) _
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul pk pl n1 n3) pc n2 (mul_nonneg n3 n4)) p0
  · rw [hmake, final_make hA (hq hα hK) (hq hω hL) (hq hγ hC)]

end Sectors

/-! ## At a node of the core -/

section Core

open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopVoteEconomy CompleteLoopVoteMarket CompleteLoopVoteTree CompleteLoopVoteNode
  CompleteLoopVoteTreeRange CompleteLoopVoteTreeChain CoreJointTuple CompleteLoopTree

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ} {lbar : ℝ}

/-- **No firm makes a profit at the core's prices (PROVED).** Take a node of the core
with labour fixed. Capital is paid its part of output, labour its part before the
levy, and compute the price of `CoreJointTuple.priceC`. A firm of any size that hires
at these prices has output of at most its costs, and all firms together break even. -/
theorem core_no_profit (b : VoteBase V.toVData lbar) (hprod : V.prod = fixedL V.P) {n : Nd}
    (h : NodeLinks V z a n) :
    (∀ k l c, 0 ≤ k → 0 ≤ l → 0 ≤ c →
      make V.P.A V.P.α (1 - V.P.α - V.P.γ) V.P.γ k l c
        ≤ V.P.α * yN V plain z n / kN V plain z n * k
          + (1 - V.P.α - V.P.γ) * yN V plain z n / V.P.Lbar * l + priceC V z n * c) ∧
    make V.P.A V.P.α (1 - V.P.α - V.P.γ) V.P.γ (kN V plain z n) V.P.Lbar (used V z n)
      = yN V plain z n := by
  have hK := h.owned.1
  have hP := b.reg
  have hu : 0 < used V z n := lt_min (b.mreg.D_pos hK) h.room
  have hD : V.prod.D (kN V plain z n) = computeAt V.P (kN V plain z n) := by rw [hprod]; rfl
  have hag : V.P.α + V.P.γ < 1 := by
    have := b.mreg.shares
    have h2 := b.mreg.ω_pos
    rw [hprod] at this h2
    simp only [fixedL] at this h2
    linarith
  have e : make V.P.A V.P.α (1 - V.P.α - V.P.γ) V.P.γ (kN V plain z n) V.P.Lbar (used V z n)
      = yN V plain z n := by
    have e1 : yN V plain z n = outC V.P (cap V z n) (kN V plain z n) := by
      unfold yN; rw [hprod]; rfl
    rw [e1]
    have hb := bse_pos hP hK
    have e2 : outC V.P (cap V z n) (kN V plain z n)
        = bse V.P (kN V plain z n) * used V z n ^ V.P.γ := by
      unfold outC used
      rw [hD, show outY V.P (kN V plain z n) = bse V.P (kN V plain z n)
        * computeAt V.P (kN V plain z n) ^ V.P.γ from rfl]
      rcases le_total (computeAt V.P (kN V plain z n)) (cap V z n) with hc | hc
      · rw [min_eq_left hc, min_eq_left]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (computeAt_pos hP hK).le hc hP.γ_pos.le) hb.le
      · rw [min_eq_right hc, min_eq_right]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.room.le hc hP.γ_pos.le) hb.le
    rw [e2]
    unfold make bse FirmOptimalComputeDemand.base; ring
  refine ⟨fun k l c hk hl hc => ?_, e⟩
  have h1 := (no_profit hP.A_pos hP.α_pos.le (by linarith : 0 ≤ 1 - V.P.α - V.P.γ) hP.γ_pos.le
    (by ring) hK hP.Lbar_pos hu).1 k l c hk hl hc
  rw [e] at h1
  have e3 : priceC V z n = V.P.γ * yN V plain z n / used V z n := by
    rw [eq_div_iff hu.ne']
    have e4 : rnN V plain z n = V.prod.γ * yN V plain z n - V.prod.uc * used V z n :=
      b.mreg.rn_eq h.room hK
    unfold priceC
    rw [add_mul, div_mul_cancel₀ _ hu.ne', e4, hprod]
    simp only [fixedL]; ring
  rw [e3]
  exact h1

end Core

/-! ## Witness and NEGATIVE -/

/-- **Witness (PROVED).** Capital, labour and compute at 16, 1 and 16, with parts of a
quarter, a half and a quarter. Output is 4, and so are the costs. An entrant with one
of each makes 1 and pays 2 and an eighth: it loses. -/
theorem entry_witness :
    make 1 (1 / 4) (1 / 2) (1 / 4) 16 1 16 = 4 ∧
      costs 4 (1 / 4) (1 / 2) (1 / 4) 16 1 16 16 1 16 = 4 ∧
      make 1 (1 / 4) (1 / 2) (1 / 4) 1 1 1 = 1 ∧
      costs 4 (1 / 4) (1 / 2) (1 / 4) 16 1 16 1 1 1 = 17 / 8 := by
  have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨?_, by norm_num [costs], by simp [make], by norm_num [costs]⟩
  unfold make; rw [h16, Real.one_rpow]; norm_num

/-- **NEGATIVE: compute below its clearing price gives profit without bound (PROVED).**
The same economy, with compute at half the price that clears its market, as when
short compute is sold at unit cost. A firm `t` times the economy's size makes `t / 2`.
So no plan is best for it, and the price above unit cost is needed. -/
theorem wrong_price_NEGATIVE (B : ℝ) : ∃ t, 0 < t ∧
    B < make 1 (1 / 4) (1 / 2) (1 / 4) (16 * t) t (16 * t)
      - (1 / 16 * (16 * t) + 2 * t + 1 / 32 * (16 * t)) := by
  refine ⟨2 * (|B| + 1), by positivity, ?_⟩
  set t := 2 * (|B| + 1) with ht
  have t0 : 0 < t := by positivity
  have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have e : make 1 (1 / 4) (1 / 2) (1 / 4) (16 * t) t (16 * t) = 4 * t := by
    unfold make
    rw [Real.mul_rpow (by norm_num) t0.le, h16]
    have : t ^ (1 / 4 : ℝ) * t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) = t := by
      rw [← Real.rpow_add t0, ← Real.rpow_add t0]; norm_num
    linear_combination 4 * this
  rw [e]
  have := le_abs_self B
  linarith

/-- Input shares of two unlike sectors: the first is heavy in capital, the second in
labour. -/
noncomputable def sA (m : Fin 2) : ℝ := if m = 0 then 1 / 2 else 1 / 4

/-- Labour shares of the two sectors. -/
noncomputable def sW (m : Fin 2) : ℝ := if m = 0 then 1 / 4 else 1 / 2

/-- **NEGATIVE: equal parts for unlike sectors make less (PROVED).** One unit of each
input, two sectors of equal weight. Equal parts give one half. Two thirds of the
capital to the sector heavy in capital, and two thirds of the labour to the other,
give more. So the division by shares in `sectors_add_up` is needed. -/
theorem equal_split_NEGATIVE :
    final (fun _ : Fin 2 => 1 / 2) (fun m => make 1 (sA m) (sW m) (1 / 4) (1 / 2) (1 / 2) (1 / 2))
      < final (fun _ : Fin 2 => 1 / 2) (fun m => make 1 (sA m) (sW m) (1 / 4)
          (if m = 0 then 2 / 3 else 1 / 3) (if m = 0 then 1 / 3 else 2 / 3) (1 / 2)) := by
  have hx : ∀ x : ℝ, 0 ≤ x → x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := fun x hx => by
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx]
  have hh : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ)
      = 1 / 2 := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
  set q := (2 / 3 : ℝ) ^ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq4 : q = (2 / 27 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hq, show (2 / 3 : ℝ) ^ (1 / 2 : ℝ) = (4 / 9 : ℝ) ^ (1 / 4 : ℝ) by
      rw [show (4 / 9 : ℝ) = (2 / 3) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num, ← Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hlt : 1 / 2 < q := by
    rw [hq4]
    calc (1 / 2 : ℝ) = (1 / 16 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (1 / 16 : ℝ) = (1 / 2) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ < _ := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have e1 : ∀ m : Fin 2, make 1 (sA m) (sW m) (1 / 4) (1 / 2) (1 / 2) (1 / 2) = 1 / 2 := by
    intro m
    fin_cases m
    · simpa [make, sA, sW] using hh
    · have : (1 / 2 : ℝ) ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ)
          = 1 / 2 := by linear_combination hh
      simpa [make, sA, sW] using this
  have e2 : ∀ m : Fin 2, make 1 (sA m) (sW m) (1 / 4)
      (if m = 0 then 2 / 3 else 1 / 3) (if m = 0 then 1 / 3 else 2 / 3) (1 / 2) = q := by
    intro m
    fin_cases m
    · simp [make, sA, sW, hq]
    · simp only [make, sA, sW, hq]
      norm_num
      ring
  simp only [e1, e2]
  unfold final
  rw [Fin.prod_univ_two, Fin.prod_univ_two, hx _ (by norm_num), hx _ hq0]
  exact hlt

end CoreFirms

#print axioms CoreFirms.no_profit
#print axioms CoreFirms.entry_cost_keeps_out
#print axioms CoreFirms.sectors_add_up
#print axioms CoreFirms.core_no_profit
#print axioms CoreFirms.entry_witness
#print axioms CoreFirms.wrong_price_NEGATIVE
#print axioms CoreFirms.equal_split_NEGATIVE
