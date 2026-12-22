/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOneChain

/-!
# CRRA households when discounts are summable

`CompleteLoopCRRADated.PathHyp` asks every one-date factor
`β R_{t+1}^{1-σ}` to stay below one bound `k < 1`. Ordinary yearly
numbers with curvature two or three break that while the household's
problem is still well posed. What the household needs is weaker: the
products of its factors over blocks of dates must be summable
(`SumHyp`). This file states the dated CRRA results of
`CompleteLoopCRRADated` and `CompleteLoopOneChain` under `SumHyp`.

- `PathHyp.toSum` (**PROVED**): the old condition implies the new one.
- `step_bellman_any` (**PROVED**): the one-date CRRA optimum at any
  positive return and patience, with no bound on `β R^{1-σ}`. It is
  `CompleteLoopCRRADated.step_bellman` after moving a constant between
  patience and the continuation value (`obj_scale`).
- `SumHyp.bellman` (**PROVED**): the dated CRRA optimum on the path.
- `plan_optimal_sum` (**PROVED**): the closed-form plan beats every
  feasible plan over any horizon up to a tail.
- `tail_tendsto_sum` (**PROVED**): the tail vanishes, because it is the
  tail of the summable series that defines the coefficient `z`.
- `summable_without_bound` (non-vacuity): a return path that breaks the
  one-date bound at its first date and meets `SumHyp`.
-/

namespace CompleteLoopCRRASummable

open Filter Topology Finset
open CRRAValueIteration CompleteLoopCRRADated CompleteLoopOneChain

/-- **The household's condition:** products of its discounted factors over
blocks of dates are summable. -/
structure SumHyp (σ β : ℝ) (R : ℕ → ℝ) : Prop where
  σ_pos : 0 < σ
  σ_ne_one : σ ≠ 1
  β_pos : 0 < β
  R_pos : ∀ t, 0 < R t
  sum : ∀ t, Summable (prodRho σ β R t)

theorem _root_.CompleteLoopCRRADated.PathHyp.toSum {σ β k : ℝ} {R : ℕ → ℝ}
    (H : PathHyp σ β R k) : SumHyp σ β R :=
  ⟨H.σ_pos, H.σ_ne_one, H.β_pos, H.R_pos, summable_prodRho H⟩

/-! ## The one-date problem with no bound on the factor -/

/-- A constant can move between patience and the continuation value. -/
theorem obj_scale {σ β R A c : ℝ} (hc : c ≠ 0) (W : ℝ) :
    obj σ (β / c) R one1 one1 (hom σ (c * A)) W = obj σ β R one1 one1 (hom σ A) W := by
  funext s
  unfold obj hom
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
  field_simp

/-- **The one-date CRRA optimum at any positive return (PROVED).** -/
theorem step_bellman_any {σ β R z1 : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hβ : 0 < β) (hR : 0 < R)
    (hz1 : 0 < z1) {W : ℝ} (hW : 0 < W) :
    IsGreatest (obj σ β R one1 one1 (hom σ (z1 ^ σ)) W '' Set.Ioo 0 1)
        (hom σ ((1 + (β * R ^ (1 - σ)) ^ (1 / σ) * z1) ^ σ) W) ∧
      0 < (β * R ^ (1 - σ)) ^ (1 / σ) * z1 / (1 + (β * R ^ (1 - σ)) ^ (1 / σ) * z1) ∧
      (β * R ^ (1 - σ)) ^ (1 / σ) * z1 / (1 + (β * R ^ (1 - σ)) ^ (1 / σ) * z1) < 1 ∧
      obj σ β R one1 one1 (hom σ (z1 ^ σ)) W
          ((β * R ^ (1 - σ)) ^ (1 / σ) * z1 / (1 + (β * R ^ (1 - σ)) ^ (1 / σ) * z1))
        = hom σ ((1 + (β * R ^ (1 - σ)) ^ (1 / σ) * z1) ^ σ) W := by
  have hk : 0 < β * R ^ (1 - σ) := mul_pos hβ (Real.rpow_pos_of_pos hR _)
  set c : ℝ := 1 + β * R ^ (1 - σ) with hcd
  have hc : 0 < c := by linarith
  have hc1 := Real.rpow_pos_of_pos hc (1 / σ)
  have hpow : (c ^ (1 / σ) * z1) ^ σ = c * z1 ^ σ := by
    rw [Real.mul_rpow hc1.le hz1.le, ← Real.rpow_mul hc.le, one_div_mul_cancel hσ.ne',
      Real.rpow_one]
  have hroot : (β / c * R ^ (1 - σ)) ^ (1 / σ) * (c ^ (1 / σ) * z1)
      = (β * R ^ (1 - σ)) ^ (1 / σ) * z1 := by
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) hc.le]
    congr 2
    field_simp
  have h := step_bellman (R := R) (z1 := c ^ (1 / σ) * z1) hσ hσ1 (div_pos hβ hc) hR
    (by rw [div_mul_eq_mul_div, div_lt_one hc]; linarith) (mul_pos hc1 hz1) hW
  rw [hpow, hroot, obj_scale hc.ne'] at h
  exact h

/-! ## The dated household -/

namespace SumHyp

variable {σ β : ℝ} {R : ℕ → ℝ}

theorem kapT_pos (H : SumHyp σ β R) (t : ℕ) : 0 < kapT σ β R t := by
  rw [kapT_eq]; exact mul_pos H.β_pos (Real.rpow_pos_of_pos (H.R_pos _) _)

theorem rho_pos (H : SumHyp σ β R) (t : ℕ) : 0 < rho σ β R t :=
  Real.rpow_pos_of_pos (H.kapT_pos t) _

theorem prodRho_nonneg (H : SumHyp σ β R) (t n : ℕ) : 0 ≤ prodRho σ β R t n :=
  prod_nonneg fun _ _ => (H.rho_pos _).le

/-- The coefficient recursion. -/
theorem z_rec (H : SumHyp σ β R) (t : ℕ) :
    z σ β R t = 1 + rho σ β R t * z σ β R (t + 1) := by
  unfold z
  rw [(H.sum t).tsum_eq_zero_add]
  simp_rw [prodRho_succ]
  rw [tsum_mul_left]
  simp [prodRho]

theorem one_le_z (H : SumHyp σ β R) (t : ℕ) : 1 ≤ z σ β R t := by
  rw [H.z_rec]
  have : 0 ≤ z σ β R (t + 1) := tsum_nonneg (H.prodRho_nonneg _)
  nlinarith [H.rho_pos t]

theorem z_pos (H : SumHyp σ β R) (t : ℕ) : 0 < z σ β R t := lt_of_lt_of_le one_pos (H.one_le_z t)

/-- The closed-form saved fraction is `1 - 1/z_t`. -/
theorem sOpt_eq (H : SumHyp σ β R) (t : ℕ) : sOpt σ β R t = 1 - 1 / z σ β R t := by
  unfold sOpt
  have hz1 := H.z_pos t
  have hr := H.z_rec t
  field_simp
  linarith

theorem sOpt_pos (H : SumHyp σ β R) (t : ℕ) : 0 < sOpt σ β R t :=
  div_pos (mul_pos (H.rho_pos t) (H.z_pos _)) (H.z_pos t)

theorem sOpt_lt_one (H : SumHyp σ β R) (t : ℕ) : sOpt σ β R t < 1 := by
  rw [H.sOpt_eq]; have := one_div_pos.mpr (H.z_pos t); linarith

/-- **The dated CRRA optimum (PROVED).** -/
theorem bellman (H : SumHyp σ β R) (t : ℕ) {W : ℝ} (hW : 0 < W) :
    IsGreatest (obj σ β (R (t + 1)) one1 one1 (hom σ (Acoef σ β R (t + 1))) W '' Set.Ioo 0 1)
        (hom σ (Acoef σ β R t) W) ∧
      obj σ β (R (t + 1)) one1 one1 (hom σ (Acoef σ β R (t + 1))) W (sOpt σ β R t)
        = hom σ (Acoef σ β R t) W := by
  have hr : (β * R (t + 1) ^ (1 - σ)) ^ (1 / σ) = rho σ β R t := by unfold rho; rw [kapT_eq]
  have h := step_bellman_any (z1 := z σ β R (t + 1)) H.σ_pos H.σ_ne_one H.β_pos (H.R_pos (t + 1))
    (H.z_pos _) hW
  rw [hr, ← H.z_rec t] at h
  exact ⟨h.1, h.2.2.2⟩

end SumHyp

/-! ## The whole plan -/

/-- **The CRRA Euler equation along the closed-form plan.** -/
theorem euler_sum {σ β : ℝ} {R Om : ℕ → ℝ} (H : SumHyp σ β R) (hOm : ∀ t, 0 < Om t)
    (hgrow : ∀ t, Om (t + 1) = sOpt σ β R t * R (t + 1) * Om t) (t : ℕ) :
    R (t + 1) * β * (Om (t + 1) / z σ β R (t + 1)) ^ (-σ) = (Om t / z σ β R t) ^ (-σ) := by
  have hR := H.R_pos (t + 1)
  have hz := H.z_pos t
  have hz1 := H.z_pos (t + 1)
  have hκ := H.kapT_pos t
  have hρ := H.rho_pos t
  have hx := div_pos (hOm t) hz
  have hσ := H.σ_pos
  have e1 : Om (t + 1) / z σ β R (t + 1) = R (t + 1) * rho σ β R t * (Om t / z σ β R t) := by
    rw [hgrow t]; unfold sOpt; field_simp
  have e2 : rho σ β R t ^ (-σ) = (kapT σ β R t)⁻¹ := by
    unfold rho
    rw [← Real.rpow_mul hκ.le, show 1 / σ * -σ = -1 by field_simp, Real.rpow_neg_one]
  have e3 : R (t + 1) ^ (1 - σ) = R (t + 1) * R (t + 1) ^ (-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]
  rw [e1, Real.mul_rpow (mul_pos hR hρ).le hx.le, Real.mul_rpow hR.le hρ.le, e2, kapT_eq, e3]
  have hRs := Real.rpow_pos_of_pos hR (-σ)
  have hβ := H.β_pos
  field_simp

/-- **Whole-plan CRRA optimality (PROVED).** No plan with the same starting
claims, claims never negative and the same budget gives more discounted
CRRA utility over the first `T` dates, up to a tail that vanishes
(`tail_tendsto_sum`). -/
theorem plan_optimal_sum {σ β : ℝ} {R Om y Fs c F : ℕ → ℝ} (H : SumHyp σ β R)
    (hOm : ∀ t, 0 < Om t)
    (hgrow : ∀ t, Om (t + 1) = sOpt σ β R t * R (t + 1) * Om t)
    (hbs : ∀ t, Om t / z σ β R t + Fs (t + 1) = R t * Fs t + y t)
    (hcap : ∀ t, R t * Fs t ≤ Om t)
    (T : ℕ) (hF0 : F 0 = Fs 0) (hFn : ∀ t, 0 ≤ F t) (hc : ∀ t, t < T → 0 < c t)
    (hb : ∀ t, t < T → c t + F (t + 1) = R t * F t + y t) :
    utilC σ β c T ≤ utilC σ β (fun t => Om t / z σ β R t) T
      + β ^ T * (Om T / z σ β R T) ^ (-σ) * Om T := by
  set cs : ℕ → ℝ := fun t => Om t / z σ β R t with hcs
  have hcsp : ∀ t, 0 < cs t := fun t => div_pos (hOm t) (H.z_pos t)
  set lam : ℕ → ℝ := fun t => β ^ t * cs t ^ (-σ) with hlam
  have hlam_pos : ∀ t, 0 ≤ lam t := fun t =>
    (mul_pos (pow_pos H.β_pos t) (Real.rpow_pos_of_pos (hcsp t) _)).le
  have hlam_succ : ∀ t, R (t + 1) * lam (t + 1) = lam t := by
    intro t
    have he := euler_sum H hOm hgrow t
    simp only [hlam, hcs]
    rw [← he, pow_succ]; ring
  set D : ℕ → ℝ := fun t => F t - Fs t with hD
  have htel : ∀ n, n ≤ T →
      (∑ t ∈ Finset.range n, lam t * (c t - cs t)) = -(R n * lam n * D n) := by
    intro n
    induction n with
    | zero => intro _; simp [hD, hF0]
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega)]
      have hbn := hb n (by omega)
      have hbs' := hbs n
      have e : c n - cs n = R n * D n - D (n + 1) := by
        simp only [hD, hcs]; linarith
      rw [e]
      have e2 : R (n + 1) * lam (n + 1) * D (n + 1) = lam n * D (n + 1) := by
        rw [hlam_succ n]
      rw [e2]
      ring
  have hgap := htel T le_rfl
  have hu : ∀ t ∈ Finset.range T, β ^ t * CrraGeneralSigma.crraUtility σ (c t)
      ≤ β ^ t * CrraGeneralSigma.crraUtility σ (cs t) + lam t * (c t - cs t) := by
    intro t ht
    have h := (CrraGeneralSigma.crra_supergradient_general H.σ_pos H.σ_ne_one (hcsp t)).2 (c t)
      (hc t (Finset.mem_range.mp ht))
    have hbt := pow_pos H.β_pos t
    have := mul_le_mul_of_nonneg_left h hbt.le
    simp only [hlam]
    nlinarith
  have hsum := Finset.sum_le_sum hu
  rw [Finset.sum_add_distrib, hgap] at hsum
  have htail : -(R T * lam T * D T) ≤ lam T * Om T := by
    simp only [hD]
    have hFT := hFn T
    have h1 : -(R T * lam T * (F T - Fs T)) ≤ lam T * (R T * Fs T) := by
      have := mul_nonneg (mul_nonneg (H.R_pos T).le (hlam_pos T)) hFT
      nlinarith
    have h2 : lam T * (R T * Fs T) ≤ lam T * Om T :=
      mul_le_mul_of_nonneg_left (hcap T) (hlam_pos T)
    linarith
  unfold utilC
  simp only [hlam, hcs] at hsum htail ⊢
  linarith

/-- The tail shrinks by the saved fraction each date. -/
theorem tail_succ_sum {σ β : ℝ} {R Om : ℕ → ℝ} (H : SumHyp σ β R) (hOm : ∀ t, 0 < Om t)
    (hgrow : ∀ t, Om (t + 1) = sOpt σ β R t * R (t + 1) * Om t) (t : ℕ) :
    β ^ (t + 1) * (Om (t + 1) / z σ β R (t + 1)) ^ (-σ) * Om (t + 1)
      = sOpt σ β R t * (β ^ t * (Om t / z σ β R t) ^ (-σ) * Om t) := by
  have he := euler_sum H hOm hgrow t
  have hg := hgrow t
  rw [pow_succ]
  linear_combination (β ^ t * β * (Om (t + 1) / z σ β R (t + 1)) ^ (-σ)) * hg
    + (sOpt σ β R t * β ^ t * Om t) * he

/-- The tail in closed form: its date-0 value times the tail of the series for `z_0`. -/
theorem tail_eq_sum {σ β : ℝ} {R Om : ℕ → ℝ} (H : SumHyp σ β R) (hOm : ∀ t, 0 < Om t)
    (hgrow : ∀ t, Om (t + 1) = sOpt σ β R t * R (t + 1) * Om t) (T : ℕ) :
    β ^ T * (Om T / z σ β R T) ^ (-σ) * Om T
      = (Om 0 / z σ β R 0) ^ (-σ) * Om 0 / z σ β R 0 * (prodRho σ β R 0 T * z σ β R T) := by
  induction T with
  | zero => have := (H.z_pos 0).ne'; simp [prodRho]; field_simp
  | succ n ih =>
    rw [tail_succ_sum H hOm hgrow n, ih]
    have h1 := (H.z_pos n).ne'
    unfold sOpt
    rw [show prodRho σ β R 0 (n + 1) = prodRho σ β R 0 n * rho σ β R n by
      unfold prodRho; rw [prod_range_succ, zero_add]]
    field_simp

/-- **The tail vanishes (PROVED).** -/
theorem tail_tendsto_sum {σ β : ℝ} {R Om : ℕ → ℝ} (H : SumHyp σ β R) (hOm : ∀ t, 0 < Om t)
    (hgrow : ∀ t, Om (t + 1) = sOpt σ β R t * R (t + 1) * Om t) :
    Tendsto (fun T => β ^ T * (Om T / z σ β R T) ^ (-σ) * Om T) atTop (𝓝 0) := by
  have e : ∀ T, prodRho σ β R 0 T * z σ β R T = ∑' n, prodRho σ β R 0 (n + T) := by
    intro T
    unfold z
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold prodRho
    rw [add_comm n T, prod_range_add]
    congr 1
    exact prod_congr rfl fun j _ => by rw [zero_add]
  have h := (tendsto_sum_nat_add (prodRho σ β R 0)).const_mul
    ((Om 0 / z σ β R 0) ^ (-σ) * Om 0 / z σ β R 0)
  rw [mul_zero] at h
  exact h.congr fun T => by rw [tail_eq_sum H hOm hgrow T, e T]

/-- With the same curvature, a more patient household saves a larger
fraction of total wealth at every date, on every return path. -/
theorem sOpt_mono_sum {σ β β' : ℝ} {R : ℕ → ℝ} (H : SumHyp σ β R) (H' : SumHyp σ β' R)
    (hb : β ≤ β') (t : ℕ) : sOpt σ β R t ≤ sOpt σ β' R t := by
  have hz : z σ β R t ≤ z σ β' R t := by
    refine (H.sum t).tsum_le_tsum (fun n => ?_) (H'.sum t)
    refine Finset.prod_le_prod₀ (fun s _ => (H.rho_pos _).le) fun s _ => ?_
    unfold rho
    rw [kapT_eq, kapT_eq]
    exact Real.rpow_le_rpow (mul_pos H.β_pos (Real.rpow_pos_of_pos (H.R_pos _) _)).le
      (mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos (H.R_pos _) _).le)
      (one_div_pos.mpr H.σ_pos).le
  rw [H.sOpt_eq, H'.sOpt_eq]
  have := one_div_le_one_div_of_le (H.z_pos t) hz
  linarith

/-! ## Non-vacuity -/

/-- Return `1/4` at date one, `1` at every other date. -/
noncomputable def dipR : ℕ → ℝ := fun t => if t = 1 then 1 / 4 else 1

/-- **Witness.** With `σ = 2` and `β = 1/4`, the return path `1/4, 1, 1, ...` has
factor `β R_1^{1-σ} = 1` at its first date, so no `k < 1` bounds it and `PathHyp`
fails. The products are still summable. -/
theorem summable_without_bound :
    (∀ k, ¬ PathHyp 2 (1 / 4) dipR k) ∧ SumHyp 2 (1 / 4) dipR := by
  have hf : ∀ t, (1 / 4 : ℝ) * dipR (t + 1) ^ (1 - 2 : ℝ) = if t = 0 then 1 else 1 / 4 := by
    intro t
    unfold dipR
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    by_cases h : t = 0
    · subst h; norm_num
    · simp [h]
  refine ⟨fun k H => ?_, by norm_num, by norm_num, by norm_num,
    fun t => by unfold dipR; split_ifs <;> norm_num, fun t => ?_⟩
  · have h := H.bound 0
    rw [hf 0] at h
    simp only [↓reduceIte] at h
    linarith [H.k_lt_one]
  · have hr : ∀ s, rho 2 (1 / 4) dipR s = if s = 0 then 1 else 1 / 2 := by
      intro s
      unfold rho
      rw [kapT_eq, hf s]
      by_cases h : s = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
    have hs : ∀ n, prodRho 2 (1 / 4) dipR t n ≤ 2 * (1 / 2) ^ n := by
      intro n
      cases n with
      | zero => simp [prodRho]
      | succ n =>
        rw [prodRho_succ]
        have h1 : prodRho 2 (1 / 4) dipR (t + 1) n = (1 / 2) ^ n := by
          unfold prodRho
          rw [prod_congr rfl fun j _ => by
            rw [hr (t + 1 + j), ite_eq_right (by omega)], prod_const, card_range]
        have h2 : rho 2 (1 / 4) dipR t ≤ 1 := by rw [hr]; split_ifs <;> norm_num
        rw [h1, pow_succ]
        have : (0 : ℝ) < (1 / 2) ^ n := by positivity
        nlinarith
    refine Summable.of_nonneg_of_le (fun n => ?_) hs
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)
    exact prod_nonneg fun j _ => by rw [hr]; split_ifs <;> norm_num

end CompleteLoopCRRASummable

#print axioms CompleteLoopCRRADated.PathHyp.toSum
#print axioms CompleteLoopCRRASummable.obj_scale
#print axioms CompleteLoopCRRASummable.step_bellman_any
#print axioms CompleteLoopCRRASummable.SumHyp.kapT_pos
#print axioms CompleteLoopCRRASummable.SumHyp.rho_pos
#print axioms CompleteLoopCRRASummable.SumHyp.prodRho_nonneg
#print axioms CompleteLoopCRRASummable.SumHyp.z_rec
#print axioms CompleteLoopCRRASummable.SumHyp.one_le_z
#print axioms CompleteLoopCRRASummable.SumHyp.z_pos
#print axioms CompleteLoopCRRASummable.SumHyp.sOpt_eq
#print axioms CompleteLoopCRRASummable.SumHyp.sOpt_pos
#print axioms CompleteLoopCRRASummable.SumHyp.sOpt_lt_one
#print axioms CompleteLoopCRRASummable.SumHyp.bellman
#print axioms CompleteLoopCRRASummable.euler_sum
#print axioms CompleteLoopCRRASummable.plan_optimal_sum
#print axioms CompleteLoopCRRASummable.tail_succ_sum
#print axioms CompleteLoopCRRASummable.tail_eq_sum
#print axioms CompleteLoopCRRASummable.tail_tendsto_sum
#print axioms CompleteLoopCRRASummable.sOpt_mono_sum
#print axioms CompleteLoopCRRASummable.summable_without_bound
