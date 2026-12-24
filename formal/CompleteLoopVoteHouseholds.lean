/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOneChain

/-!
# The household side for any path of returns and income shares

**Status: PROVED.**

The complete core keeps capital, returns and wages on one path. This file
takes the household side out of that path, so that any other economy can
use it. The two inputs are

- `R_t`, the return on claims, and
- `a_t`, the part of household resources that is paid as capital income.
  It includes undepreciated capital, so any depreciation rate is allowed.

Households have CRRA utility, their own curvature and patience, starting
claims and labour shares. The hypotheses are few (`BHyp`). The return path
keeps `β_j R_{t+1}^{1-σ_j}` at or below some `k < 1`, `0 < a_t < 1`, and
every household starts with claims or labour. There is no range for `a_t`
or for capital, and a household may start with no claims at all.

## The linear form

Let `u_t` be capital income over total wealth, where total wealth is
capital income plus the value of future wages. Let `B_t` be the
wealth-weighted saved fraction. Claims clear exactly when

  `u_t = a_t (1 - B_t + B_t u_{t+1})`.

This is linear in `u`, so its solution is a series (`usol`). The single
chain writes the same relation for `1/u_t`, where it is not linear and
needs a cap. The only fixed point left is one number, `u_0`, which sets
the starting wealth shares.

## Results

- `households_close` (**PROVED**): for every pair of paths that meet `BHyp`
  a solution exists, and on it claims start at the given shares, claims
  clear, every budget holds, goods balance, human wealth is the value of
  future net wages, and every household's whole plan beats every plan with
  the same start and budget and claims never negative, up to a tail that
  tends to zero. Household optimality is `CompleteLoopOneChain`'s
  `crra_plan_optimal` and `crra_tail_tendsto`.
- `eq_usol` (**PROVED**): given `u_0`, the rest of the path is the series.
- `one_chain_is_block` (**PROVED**): every equilibrium of the single chain
  solves this household side, with the same capital and the same claims.
- `one_chain_no_borrowing` (**PROVED**): so on the single chain a share of
  claims at least as large as the share of labour is enough. That chain's
  own start condition uses the loose bound `gmax`.
- `no_borrowing` (**PROVED**): claims are never negative with one
  curvature, labour with the most patient, and `ℓ_j (u_0 - u_t) ≤ x0_j u_0`.
  A share of claims at least as large as the share of labour is enough
  (`start_of_le`).
- `impatient_worker_borrows` (**PROVED**): a worker who saves at most a part
  `q < 1` of what another household saves has negative claims at some date.
- `households_witness` (**PROVED**, non-vacuity): a return path `1, 4, 1, …`
  and an income share that moves, with every date-zero number stated.
- `labour_with_impatient_NEGATIVE`: drop only "labour with the most
  patient" and one household ends up in debt on every solution.

## Named limits

- The paths are given here. An economy uses this file by producing `R` and
  `a` from its own technology and matching capital to `Kp`.
- `u_0` is not shown to be unique.
- Curvature one (log) is outside `PathHyp`.
- Rival plans cannot borrow. Without the conditions of `no_borrowing` a
  household's own plan may.
-/

namespace CompleteLoopVoteHouseholds

open Finset Filter Topology Set
open CompleteLoopCRRADated CompleteLoopOneChain

variable {I : Type*} [Fintype I]

/-- The data of the household side: curvature, patience, starting shares of
claims, labour shares, starting capital, and two given paths. `R t` is the
return on claims. `a t` is the part of household resources that is paid as
capital income, undepreciated capital included. -/
structure HBlock (I : Type*) where
  σ : I → ℝ
  β : I → ℝ
  x0 : I → ℝ
  ℓ : I → ℝ
  K0 : ℝ
  R : ℕ → ℝ
  a : ℕ → ℝ

/-- **The hypotheses.** The return path keeps every household's discounted
factor at or below `k < 1`. Some resources go to capital and some to
labour at every date. Every household starts with claims or labour. -/
structure BHyp (B : HBlock I) (k : ℝ) : Prop where
  path : ∀ j, PathHyp (B.σ j) (B.β j) B.R k
  a_pos : ∀ t, 0 < B.a t
  a_lt : ∀ t, B.a t < 1
  x0_nonneg : ∀ j, 0 ≤ B.x0 j
  ℓ_nonneg : ∀ j, 0 ≤ B.ℓ j
  own_or_work : ∀ j, 0 < B.x0 j + B.ℓ j
  x0_sum : ∑ j, B.x0 j = 1
  ℓ_sum : ∑ j, B.ℓ j = 1
  K0_pos : 0 < B.K0

section Defs

variable (B : HBlock I)

/-- Household `j`'s saved fraction of total wealth, `CompleteLoopCRRADated.sOpt`. -/
noncomputable def phi (j : I) (t : ℕ) : ℝ := sOpt (B.σ j) (B.β j) B.R t

/-- Starting shares of total wealth, when capital income is the part `v` of
total wealth at date zero. -/
def th0 (v : ℝ) (j : I) : ℝ := B.x0 j * v + B.ℓ j * (1 - v)

/-- Products of saved fractions. -/
noncomputable def pr (j : I) (t : ℕ) : ℝ := ∏ s ∈ range t, phi B j s

/-- The normaliser. -/
noncomputable def Mn (v : ℝ) (t : ℕ) : ℝ := ∑ j, th0 B v j * pr B j t

/-- Shares of total wealth. -/
noncomputable def th (v : ℝ) (j : I) (t : ℕ) : ℝ := th0 B v j * pr B j t / Mn B v t

/-- The wealth-weighted saved fraction. -/
noncomputable def Bt (v : ℝ) (t : ℕ) : ℝ := Mn B v (t + 1) / Mn B v t

/-- **A solution of the household side:** the path `u` of the part of total
wealth that is capital income. Total wealth is capital income plus the
value of future wages. -/
def IsBlockEq (u : ℕ → ℝ) : Prop :=
  (∀ t, 0 < u t ∧ u t < 1) ∧
    ∀ t, u t = B.a t * (1 - Bt B (u 0) t + Bt B (u 0) t * u (t + 1))

variable (u : ℕ → ℝ)

/-- Capital, the sum of the claims households choose to hold. -/
noncomputable def Kp : ℕ → ℝ
  | 0 => B.K0
  | t + 1 => Bt B (u 0) t * u (t + 1) * (B.R t * Kp t / u t)

/-- Household resources: capital income plus wages. -/
noncomputable def res (t : ℕ) : ℝ := B.R t * Kp B u t / B.a t

/-- Net wages. -/
noncomputable def wage (t : ℕ) : ℝ := (1 - B.a t) * res B u t

/-- Total wealth. -/
noncomputable def Om (t : ℕ) : ℝ := B.R t * Kp B u t / u t

/-- Human wealth. -/
noncomputable def Hw (t : ℕ) : ℝ := (1 - u t) * Om B u t

/-- Household `j`'s claims entering date `t`. -/
noncomputable def Fj (j : I) (t : ℕ) : ℝ :=
  (th B (u 0) j t * Om B u t - B.ℓ j * Hw B u t) / B.R t

/-- Household `j`'s consumption. -/
noncomputable def cj (j : I) (t : ℕ) : ℝ := (1 - phi B j t) * (th B (u 0) j t * Om B u t)

/-- Household `j`'s tail term. -/
noncomputable def tail (j : I) (T : ℕ) : ℝ :=
  B.β j ^ T * cj B u j T ^ (-B.σ j) * (th B (u 0) j T * Om B u T)

end Defs

/-! ## Saved fractions and wealth shares -/

section Shares

variable {B : HBlock I} {k : ℝ} (H : BHyp B k)
include H

theorem phi_pos (j : I) (t : ℕ) : 0 < phi B j t :=
  (dated_crra_bellman (H.path j) t one_pos).2.1

/-- One bound below one serves every household at every date. -/
theorem exists_rate [Nonempty I] : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ j t, phi B j t ≤ r := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun j => k ^ (1 / B.σ j)) univ_nonempty
  exact ⟨k ^ (1 / B.σ i), Real.rpow_nonneg (k_pos (H.path i)).le _, r_lt_one (H.path i),
    fun j t => le_trans (sOpt_le_r (H.path j) t) (hi j (mem_univ j))⟩

theorem pr_pos (j : I) (t : ℕ) : 0 < pr B j t := prod_pos fun s _ => phi_pos H j s

variable {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
include hv

theorem th0_nonneg (j : I) : 0 ≤ th0 B v j :=
  add_nonneg (mul_nonneg (H.x0_nonneg j) hv.1) (mul_nonneg (H.ℓ_nonneg j) (by linarith [hv.2]))

omit hv in
theorem th0_sum : ∑ j, th0 B v j = 1 := by
  unfold th0
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, H.x0_sum, H.ℓ_sum]; ring

theorem Mn_pos (t : ℕ) : 0 < Mn B v t := by
  have h0 := fun j => mul_nonneg (th0_nonneg H hv j) (pr_pos H j t).le
  refine lt_of_le_of_ne (sum_nonneg fun j _ => h0 j) fun he => ?_
  have hz := (sum_eq_zero_iff_of_nonneg fun j _ => h0 j).mp he.symm
  have : ∑ j, th0 B v j = 0 := sum_eq_zero fun j hj =>
    (mul_eq_zero.mp (hz j hj)).resolve_right (pr_pos H j t).ne'
  rw [th0_sum H] at this
  exact one_ne_zero this

theorem Bt_pos (t : ℕ) : 0 < Bt B v t := div_pos (Mn_pos H hv _) (Mn_pos H hv _)

theorem Bt_le {r : ℝ} (hr : ∀ j t, phi B j t ≤ r) (t : ℕ) : Bt B v t ≤ r := by
  unfold Bt
  rw [div_le_iff₀ (Mn_pos H hv t)]
  unfold Mn
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have := mul_nonneg (th0_nonneg H hv j) (pr_pos H j t).le
  calc th0 B v j * pr B j (t + 1) = phi B j t * (th0 B v j * pr B j t) := by
        unfold pr; rw [prod_range_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hr j t) this

theorem th_nonneg (j : I) (t : ℕ) : 0 ≤ th B v j t :=
  div_nonneg (mul_nonneg (th0_nonneg H hv j) (pr_pos H j t).le) (Mn_pos H hv t).le

theorem th_sum (t : ℕ) : ∑ j, th B v j t = 1 := by
  unfold th; rw [← sum_div]; exact div_self (Mn_pos H hv t).ne'

theorem th_succ (j : I) (t : ℕ) : th B v j (t + 1) * Bt B v t = th B v j t * phi B j t := by
  have h1 := (Mn_pos H hv t).ne'
  have h2 := (Mn_pos H hv (t + 1)).ne'
  unfold th Bt pr
  rw [prod_range_succ]
  field_simp

theorem Bt_eq (t : ℕ) : Bt B v t = ∑ j, th B v j t * phi B j t := by
  rw [← one_mul (Bt B v t), ← th_sum H hv (t + 1), sum_mul]
  exact sum_congr rfl fun j _ => th_succ H hv j t

omit hv in
theorem th_zero (j : I) : th B v j 0 = th0 B v j := by
  simp [th, pr, Mn, th0_sum H]

end Shares

/-! ## A solution exists -/

section Exists

variable {B : HBlock I} {k : ℝ} (H : BHyp B k)

/-- The terms of the series that solves the recursion for `u`. -/
noncomputable def ser (B : HBlock I) (v : ℝ) (t n : ℕ) : ℝ :=
  (∏ i ∈ range n, B.a (t + i) * Bt B v (t + i)) * (B.a (t + n) * (1 - Bt B v (t + n)))

/-- **The closed form:** the recursion for `u` is linear, so its solution is
a series. -/
noncomputable def usol (B : HBlock I) (v : ℝ) (t : ℕ) : ℝ := ∑' n, ser B v t n

variable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : ∀ j t, phi B j t ≤ r)
include H hr0 hr1 hr

omit hr0 hr1 in
theorem prod_bounds {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t n : ℕ) :
    0 ≤ ∏ i ∈ range n, B.a (t + i) * Bt B v (t + i) ∧
      ∏ i ∈ range n, B.a (t + i) * Bt B v (t + i) ≤ r ^ n := by
  refine ⟨prod_nonneg fun i _ => (mul_pos (H.a_pos _) (Bt_pos H hv _)).le, ?_⟩
  calc ∏ i ∈ range n, B.a (t + i) * Bt B v (t + i) ≤ ∏ _i ∈ range n, r :=
        prod_le_prod₀ (fun i _ => (mul_pos (H.a_pos _) (Bt_pos H hv _)).le) fun i _ => by
          have h1 := (H.a_lt (t + i)).le
          have h2 := Bt_pos H hv (t + i)
          have h3 := Bt_le H hv hr (t + i)
          nlinarith
    _ = r ^ n := by rw [prod_const, card_range]

omit hr0 in
theorem ser_bounds {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t n : ℕ) :
    0 ≤ ser B v t n ∧ ser B v t n ≤ r ^ n := by
  obtain ⟨h0, h1⟩ := prod_bounds H hr hv t n
  have hB := Bt_pos H hv (t + n)
  have hB1 := Bt_le H hv hr (t + n)
  have ha := H.a_pos (t + n)
  have ha1 := H.a_lt (t + n)
  have hq0 : 0 ≤ B.a (t + n) * (1 - Bt B v (t + n)) := mul_nonneg ha.le (by linarith)
  have hq1 : B.a (t + n) * (1 - Bt B v (t + n)) ≤ 1 := by nlinarith
  unfold ser
  exact ⟨mul_nonneg h0 hq0, le_trans (mul_le_of_le_one_right h0 hq1) h1⟩

theorem ser_summable {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t : ℕ) : Summable (ser B v t) :=
  Summable.of_nonneg_of_le (fun n => (ser_bounds H hr1 hr hv t n).1)
    (fun n => (ser_bounds H hr1 hr hv t n).2) (summable_geometric_of_lt_one hr0 hr1)

theorem usol_rec {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t : ℕ) :
    usol B v t = B.a t * (1 - Bt B v t + Bt B v t * usol B v (t + 1)) := by
  have hs : ∀ n, ser B v t (n + 1) = B.a t * Bt B v t * ser B v (t + 1) n := fun n => by
    unfold ser
    rw [prod_range_succ']
    have h1 : t + (n + 1) = t + 1 + n := by omega
    have h2 : ∏ i ∈ range n, B.a (t + (i + 1)) * Bt B v (t + (i + 1))
        = ∏ i ∈ range n, B.a (t + 1 + i) * Bt B v (t + 1 + i) :=
      prod_congr rfl fun i _ => by rw [show t + (i + 1) = t + 1 + i by omega]
    rw [h1, h2, add_zero]; ring
  unfold usol
  rw [(ser_summable H hr0 hr1 hr hv t).tsum_eq_zero_add]
  simp_rw [hs]
  rw [tsum_mul_left]
  simp only [ser, prod_range_zero, add_zero, one_mul]
  ring

omit hr0 in
theorem usol_mem {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t : ℕ) : usol B v t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun n => (ser_bounds H hr1 hr hv t n).1, ?_⟩
  refine Real.tsum_le_of_sum_range_le (fun n => (ser_bounds H hr1 hr hv t n).1) fun n => ?_
  have key : ∑ i ∈ range n, ser B v t i ≤ 1 - ∏ i ∈ range n, B.a (t + i) * Bt B v (t + i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, prod_range_succ]
      have h0 := (prod_bounds H hr hv t n).1
      have ha1 := (H.a_lt (t + n)).le
      unfold ser at ih ⊢
      nlinarith [mul_le_mul_of_nonneg_left ha1 h0]
  linarith [(prod_bounds H hr hv t n).1]

theorem usol_strict {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t : ℕ) :
    0 < usol B v t ∧ usol B v t < 1 := by
  have hB := Bt_pos H hv t
  have hB1 := Bt_le H hv hr t
  have hu := usol_mem H hr1 hr hv (t + 1)
  have ha := H.a_pos t
  have ha1 := H.a_lt t
  rw [usol_rec H hr0 hr1 hr hv t]
  have h1 : 0 < 1 - Bt B v t + Bt B v t * usol B v (t + 1) := by
    have := mul_nonneg hB.le hu.1; linarith
  have h2 : 1 - Bt B v t + Bt B v t * usol B v (t + 1) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hu.2 hB.le; linarith
  exact ⟨mul_pos ha h1, by nlinarith⟩

omit hr0 hr1 hr in
theorem Bt_continuousOn (t : ℕ) : ContinuousOn (fun v => Bt B v t) (Icc 0 1) := by
  have hM : ∀ t, Continuous fun v => Mn B v t := fun t => by
    unfold Mn th0; fun_prop
  exact (hM (t + 1)).continuousOn.div (hM t).continuousOn fun v hv => (Mn_pos H hv t).ne'

theorem usol_continuousOn : ContinuousOn (fun v => usol B v 0) (Icc 0 1) := by
  refine continuousOn_tsum (u := fun n => r ^ n) (fun n => ?_)
    (summable_geometric_of_lt_one hr0 hr1) fun n v hv => ?_
  · unfold ser
    refine (continuousOn_finsetProd _ fun i _ => ?_).mul ?_
    · exact continuousOn_const.mul (Bt_continuousOn H _)
    · exact continuousOn_const.mul (continuousOn_const.sub (Bt_continuousOn H _))
  · rw [Real.norm_of_nonneg (ser_bounds H hr1 hr hv 0 n).1]
    exact (ser_bounds H hr1 hr hv 0 n).2

end Exists

/-- **The household side has a solution (PROVED)** for every return path and
income-share path that meet the hypotheses. The recursion for `u` is
linear, so only the date-zero value is a fixed point, on `[0,1]`. -/
theorem block_exists [Nonempty I] {B : HBlock I} {k : ℝ} (H : BHyp B k) :
    ∃ u, IsBlockEq B u := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_rate H
  obtain ⟨v, hv, hfix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (usol_continuousOn H hr0 hr1 hr) zero_le_one fun v hv => usol_mem H hr1 hr hv 0
  have hf : usol B v 0 = v := hfix
  refine ⟨usol B v, fun t => usol_strict H hr0 hr1 hr hv t, fun t => ?_⟩
  rw [hf]
  exact usol_rec H hr0 hr1 hr hv t

/-! ## What holds on every solution -/

section Props

variable {B : HBlock I} {k : ℝ} (H : BHyp B k) {u : ℕ → ℝ} (hu : IsBlockEq B u)
include H hu

omit H in
theorem u0_mem : u 0 ∈ Icc (0 : ℝ) 1 := ⟨(hu.1 0).1.le, (hu.1 0).2.le⟩

omit hu in
theorem R_pos [Nonempty I] (t : ℕ) : 0 < B.R t := (H.path (Classical.arbitrary I)).R_pos t

variable [Nonempty I]

theorem Kp_pos : ∀ t, 0 < Kp B u t
  | 0 => H.K0_pos
  | t + 1 => mul_pos (mul_pos (Bt_pos H (u0_mem hu) t) (hu.1 (t + 1)).1)
      (div_pos (mul_pos (R_pos H t) (Kp_pos t)) (hu.1 t).1)

theorem Om_pos (t : ℕ) : 0 < Om B u t :=
  div_pos (mul_pos (R_pos H t) (Kp_pos H hu t)) (hu.1 t).1

theorem Hw_nonneg (t : ℕ) : 0 ≤ Hw B u t :=
  mul_nonneg (by linarith [(hu.1 t).2]) (Om_pos H hu t).le

theorem res_pos (t : ℕ) : 0 < res B u t :=
  div_pos (mul_pos (R_pos H t) (Kp_pos H hu t)) (H.a_pos t)

theorem wage_pos (t : ℕ) : 0 < wage B u t :=
  mul_pos (by linarith [H.a_lt t]) (res_pos H hu t)

omit H [Nonempty I] in
/-- Total wealth grows at the return times the wealth-weighted saved fraction. -/
theorem Om_succ (t : ℕ) : Om B u (t + 1) = B.R (t + 1) * Bt B (u 0) t * Om B u t := by
  have := (hu.1 (t + 1)).1.ne'
  show B.R (t + 1) * (Bt B (u 0) t * u (t + 1) * (B.R t * Kp B u t / u t)) / u (t + 1) = _
  unfold Om
  field_simp

omit [Nonempty I] in
/-- Resources are the part `1 - B_t + B_t u_{t+1}` of total wealth. -/
theorem res_eq (t : ℕ) :
    res B u t = (1 - Bt B (u 0) t + Bt B (u 0) t * u (t + 1)) * Om B u t := by
  have h1 := (hu.1 t).1.ne'
  have h2 := (H.a_pos t).ne'
  have h3 : 1 - Bt B (u 0) t + Bt B (u 0) t * u (t + 1) = u t / B.a t := by
    rw [eq_div_iff h2, hu.2 t]; ring
  rw [h3]; unfold res Om; field_simp

omit H hu [Nonempty I] in
theorem Kp_succ (t : ℕ) : Kp B u (t + 1) = Bt B (u 0) t * u (t + 1) * Om B u t := rfl

omit hu [Nonempty I] in
/-- Capital income is the part `a_t` of resources. -/
theorem capital_income (t : ℕ) : B.R t * Kp B u t = B.a t * res B u t := by
  have := (H.a_pos t).ne'
  unfold res; field_simp

/-- **Human wealth is wages now plus human wealth next, discounted.** -/
theorem Hw_rec (t : ℕ) : Hw B u t = wage B u t + (B.R (t + 1))⁻¹ * Hw B u (t + 1) := by
  have h1 := (hu.1 t).1.ne'
  have hR := (R_pos H (t + 1)).ne'
  have e1 : wage B u t = res B u t - u t * Om B u t := by
    unfold wage
    rw [sub_mul, one_mul, ← capital_income H t]
    unfold Om; field_simp
  unfold Hw
  rw [e1, res_eq H hu t, Om_succ hu t]
  field_simp
  ring

/-- **Human wealth is the value of all future net wages (PROVED).** -/
theorem Hw_hasSum (t : ℕ) :
    HasSum (fun n => (∏ i ∈ range n, (B.R (t + 1 + i))⁻¹) * wage B u (t + n)) (Hw B u t) := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_rate H
  set P : ℕ → ℝ := fun n => ∏ i ∈ range n, (B.R (t + 1 + i))⁻¹ with hP
  have hP0 : ∀ n, 0 ≤ P n := fun n => prod_nonneg fun i _ => (inv_pos.mpr (R_pos H _)).le
  have hPs : ∀ n, P (n + 1) = P n * (B.R (t + n + 1))⁻¹ := fun n => by
    simp only [hP, prod_range_succ]; rw [show t + 1 + n = t + n + 1 by omega]
  have hsplit : ∀ N, Hw B u t = (∑ n ∈ range N, P n * wage B u (t + n)) + P N * Hw B u (t + N) := by
    intro N
    induction N with
    | zero => simp [hP]
    | succ N ih =>
      rw [sum_range_succ, hPs, ih, Hw_rec H hu (t + N), show t + (N + 1) = t + N + 1 by omega]
      ring
  have htail : ∀ N, P N * Om B u (t + N) ≤ r ^ N * Om B u t := by
    intro N
    induction N with
    | zero => simp [hP]
    | succ N ih =>
      have hR := (R_pos H (t + N + 1)).ne'
      have h0 := mul_nonneg (hP0 N) (Om_pos H hu (t + N)).le
      rw [hPs, show t + (N + 1) = t + N + 1 by omega, Om_succ hu (t + N)]
      calc P N * (B.R (t + N + 1))⁻¹ * (B.R (t + N + 1) * Bt B (u 0) (t + N) * Om B u (t + N))
          = Bt B (u 0) (t + N) * (P N * Om B u (t + N)) := by field_simp
        _ ≤ r * (r ^ N * Om B u t) :=
            mul_le_mul (Bt_le H (u0_mem hu) hr _) ih h0 hr0
        _ = _ := by ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => mul_nonneg (hP0 n) (wage_pos H hu _).le]
  have hlim : Tendsto (fun N => P N * Hw B u (t + N)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => mul_nonneg (hP0 N) (Hw_nonneg H hu _)) (fun N => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (Om B u t))
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (hP0 N)) (htail N)
    unfold Hw
    nlinarith [Om_pos H hu (t + N), (hu.1 (t + N)).1]
  have : Tendsto (fun N => Hw B u t - P N * Hw B u (t + N)) atTop (𝓝 (Hw B u t - 0)) :=
    tendsto_const_nhds.sub hlim
  rw [sub_zero] at this
  refine this.congr fun N => ?_
  have := hsplit N
  linarith

omit [Nonempty I] in
/-- Each household's total wealth grows at its saved fraction times the return. -/
theorem Omj_succ (j : I) (t : ℕ) :
    th B (u 0) j (t + 1) * Om B u (t + 1)
      = phi B j t * B.R (t + 1) * (th B (u 0) j t * Om B u t) := by
  rw [Om_succ hu t]
  linear_combination (B.R (t + 1) * Om B u t) * th_succ H (u0_mem hu) j t

omit hu in
theorem R_Fj (j : I) (t : ℕ) :
    B.R t * Fj B u j t = th B (u 0) j t * Om B u t - B.ℓ j * Hw B u t := by
  have := (R_pos H t).ne'
  unfold Fj; field_simp

/-- **The budget (PROVED):** consumption plus next claims is the return on
claims plus the household's wages. -/
theorem budget (j : I) (t : ℕ) :
    cj B u j t + Fj B u j (t + 1) = B.R t * Fj B u j t + B.ℓ j * wage B u t := by
  have hR := (R_pos H (t + 1)).ne'
  have hF : Fj B u j (t + 1) = phi B j t * (th B (u 0) j t * Om B u t)
      - B.ℓ j * ((B.R (t + 1))⁻¹ * Hw B u (t + 1)) := by
    unfold Fj; rw [Omj_succ H hu j t]; field_simp
  have := Hw_rec H hu t
  rw [hF, R_Fj H j t]
  unfold cj
  linear_combination B.ℓ j * this

/-- **Claims start at `x0_j K0` (PROVED).** -/
theorem Fj_zero (j : I) : Fj B u j 0 = B.x0 j * B.K0 := by
  have hR := (R_pos H 0).ne'
  have h1 := (hu.1 0).1.ne'
  unfold Fj Hw Om
  rw [th_zero H]
  show (th0 B (u 0) j * (B.R 0 * B.K0 / u 0) - B.ℓ j * ((1 - u 0) * (B.R 0 * B.K0 / u 0)))
    / B.R 0 = _
  unfold th0
  field_simp
  ring

/-- **Claims clear (PROVED):** they add up to capital. -/
theorem claims_clear (t : ℕ) : ∑ j, Fj B u j t = Kp B u t := by
  have hR := (R_pos H t).ne'
  have h1 := (hu.1 t).1.ne'
  unfold Fj
  rw [← sum_div, sum_sub_distrib, ← sum_mul, ← sum_mul, th_sum H (u0_mem hu), H.ℓ_sum]
  unfold Hw Om
  field_simp
  ring

omit [Nonempty I] in
/-- **Goods balance (PROVED):** consumption plus next capital is resources. -/
theorem goods (t : ℕ) : (∑ j, cj B u j t) + Kp B u (t + 1) = res B u t := by
  have : ∑ j, cj B u j t = (1 - Bt B (u 0) t) * Om B u t := by
    unfold cj
    rw [Bt_eq H (u0_mem hu) t, sub_mul, one_mul, sum_mul]
    calc ∑ j, (1 - phi B j t) * (th B (u 0) j t * Om B u t)
        = (∑ j, th B (u 0) j t) * Om B u t - ∑ j, th B (u 0) j t * phi B j t * Om B u t := by
          rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [th_sum H (u0_mem hu), one_mul]
  rw [this, res_eq H hu t, Kp_succ t]
  ring

omit [Nonempty I] in
theorem th_pos (j : I) (t : ℕ) : 0 < th B (u 0) j t := by
  refine div_pos (mul_pos ?_ (pr_pos H j t)) (Mn_pos H (u0_mem hu) t)
  unfold th0
  obtain ⟨h0, h1⟩ := hu.1 0
  have hx := H.x0_nonneg j
  have hl := H.ℓ_nonneg j
  rcases hx.eq_or_lt with h | h
  · have := H.own_or_work j
    rw [← h] at this ⊢
    have : 0 < B.ℓ j * (1 - u 0) := mul_pos (by linarith) (by linarith)
    linarith
  · have := mul_pos h h0
    have := mul_nonneg hl (by linarith : 0 ≤ 1 - u 0)
    linarith

theorem Omj_pos (j : I) (t : ℕ) : 0 < th B (u 0) j t * Om B u t :=
  mul_pos (th_pos H hu j t) (Om_pos H hu t)

omit hu [Nonempty I] in
theorem cj_eq (j : I) (t : ℕ) :
    cj B u j t = th B (u 0) j t * Om B u t / z (B.σ j) (B.β j) B.R t := by
  unfold cj phi
  rw [sOpt_eq (H.path j)]
  ring

theorem cj_pos (j : I) (t : ℕ) : 0 < cj B u j t := by
  rw [cj_eq H]; exact div_pos (Omj_pos H hu j t) (z_pos (H.path j) t)

/-- **Every household's whole plan is best (PROVED)** among plans with the
same start and budget and claims never negative, over any horizon, up to a
tail that tends to zero. From `CompleteLoopOneChain.crra_plan_optimal`. -/
theorem plan_optimal (j : I) (T : ℕ) (c F : ℕ → ℝ) (hF0 : F 0 = B.x0 j * B.K0)
    (hFn : ∀ t, 0 ≤ F t) (hc : ∀ t, t < T → 0 < c t)
    (hb : ∀ t, t < T → c t + F (t + 1) = B.R t * F t + B.ℓ j * wage B u t) :
    utilC (B.σ j) (B.β j) c T ≤ utilC (B.σ j) (B.β j) (cj B u j) T + tail B u j T := by
  have hce : cj B u j = fun t => th B (u 0) j t * Om B u t / z (B.σ j) (B.β j) B.R t :=
    funext fun t => cj_eq H j t
  have h := crra_plan_optimal (Fs := Fj B u j) (y := fun t => B.ℓ j * wage B u t) (H.path j)
    (Omj_pos H hu j) (fun t => Omj_succ H hu j t)
    (fun t => by rw [← cj_eq H j t]; exact budget H hu j t)
    (fun t => by
      rw [R_Fj H]; linarith [mul_nonneg (H.ℓ_nonneg j) (Hw_nonneg H hu t)])
    T (by rw [hF0, Fj_zero H hu]) hFn hc hb
  rw [hce]
  unfold tail
  rw [cj_eq H j T]
  exact h

theorem tail_tendsto (j : I) : Tendsto (tail B u j) atTop (𝓝 0) := by
  refine (crra_tail_tendsto (H.path j) (Omj_pos H hu j) fun t => Omj_succ H hu j t).congr
    fun T => ?_
  unfold tail
  rw [cj_eq H j T]

/-! ## Who borrows -/

/-- Claims are never negative exactly when the household's share of total
wealth covers its labour share of human wealth. -/
theorem Fj_nonneg_iff (j : I) (t : ℕ) :
    0 ≤ Fj B u j t ↔ B.ℓ j * (1 - u t) ≤ th B (u 0) j t := by
  have hO := Om_pos H hu t
  have e : th B (u 0) j t * Om B u t - B.ℓ j * Hw B u t
      = (th B (u 0) j t - B.ℓ j * (1 - u t)) * Om B u t := by unfold Hw; ring
  unfold Fj
  rw [e, le_div_iff₀ (R_pos H t), zero_mul, ← sub_nonneg (a := th B (u 0) j t)]
  exact ⟨fun h => nonneg_of_mul_nonneg_left h hO, fun h => mul_nonneg h hO.le⟩

omit [Nonempty I] in
/-- The weighted saved fraction is at most the highest one. -/
theorem Bt_le_max (j : I) (t : ℕ) (hj : ∀ i, phi B i t ≤ phi B j t) :
    Bt B (u 0) t ≤ phi B j t := by
  rw [Bt_eq H (u0_mem hu) t]
  calc ∑ i, th B (u 0) i t * phi B i t ≤ ∑ i, th B (u 0) i t * phi B j t :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hj i) (th_nonneg H (u0_mem hu) i t)
    _ = phi B j t := by rw [← sum_mul, th_sum H (u0_mem hu), one_mul]

omit [Nonempty I] in
/-- The wealth share of a household with the highest saved fraction never falls. -/
theorem th_mono (j : I) (hj : ∀ t i, phi B i t ≤ phi B j t) : ∀ t, th B (u 0) j 0 ≤ th B (u 0) j t
  | 0 => le_rfl
  | t + 1 => by
      refine le_trans (th_mono j hj t) ?_
      have hB := Bt_pos H (u0_mem hu) t
      have hle := Bt_le_max H hu j t (hj t)
      refine le_of_mul_le_mul_right ?_ hB
      rw [th_succ H (u0_mem hu) j t]
      exact mul_le_mul_of_nonneg_left hle (th_pos H hu j t).le

/-- **No household borrows (PROVED)** when all share one curvature, labour
sits with the most patient, and each household with labour starts with
claims enough for the rise in human wealth, `ℓ_j (u_0 - u_t) ≤ x0_j u_0`. A
household whose share of claims is at least its share of labour meets the
last condition on every path (`start_of_le`). -/
theorem no_borrowing (hσ : ∀ i j, B.σ i = B.σ j)
    (hPL : ∀ j, 0 < B.ℓ j → ∀ i, B.β i ≤ B.β j)
    (hstart : ∀ j, 0 < B.ℓ j → ∀ t, B.ℓ j * (u 0 - u t) ≤ B.x0 j * u 0) (j : I) (t : ℕ) :
    0 ≤ Fj B u j t := by
  rw [Fj_nonneg_iff H hu]
  rcases (H.ℓ_nonneg j).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact (th_pos H hu j t).le
  · have hphi : ∀ t i, phi B i t ≤ phi B j t := fun t i => by
      have Hi := H.path i
      unfold phi
      rw [hσ i j] at Hi ⊢
      exact sOpt_mono Hi (H.path j) (hPL j hpos i) t
    refine le_trans ?_ (th_mono H hu j hphi t)
    rw [th_zero H]
    unfold th0
    linarith [hstart j hpos t]

omit [Nonempty I] in
theorem start_of_le (j : I) (hj : B.ℓ j ≤ B.x0 j) (t : ℕ) :
    B.ℓ j * (u 0 - u t) ≤ B.x0 j * u 0 := by
  have h1 := mul_nonneg (H.ℓ_nonneg j) (hu.1 t).1.le
  have h2 := mul_le_mul_of_nonneg_right hj (hu.1 0).1.le
  linarith

/-- **An impatient worker ends up in debt (PROVED).** If household `j` works
and saves at most the part `q < 1` of what household `i` saves, and wages
keep at least the part `1 - ahi` of resources, then `j`'s claims are
negative at some date. -/
theorem impatient_worker_borrows {i j : I} {q ahi : ℝ} (hℓ : 0 < B.ℓ j) (hq0 : 0 ≤ q)
    (hq : q < 1) (hφ : ∀ t, phi B j t ≤ q * phi B i t) (hahi : ahi < 1) (ha : ∀ t, B.a t ≤ ahi) :
    ∃ t, Fj B u j t < 0 := by
  have hv := u0_mem hu
  have hratio : ∀ t, th B (u 0) j t * th B (u 0) i 0 ≤ q ^ t * (th B (u 0) j 0 * th B (u 0) i t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hB := Bt_pos H hv t
      refine le_of_mul_le_mul_right ?_ hB
      have e1 := th_succ H hv j t
      have e2 := th_succ H hv i t
      have hi := phi_pos H i t
      calc th B (u 0) j (t + 1) * th B (u 0) i 0 * Bt B (u 0) t
          = (th B (u 0) j t * th B (u 0) i 0) * phi B j t := by linear_combination th B (u 0) i 0 * e1
        _ ≤ (th B (u 0) j t * th B (u 0) i 0) * (q * phi B i t) :=
            mul_le_mul_of_nonneg_left (hφ t) (mul_pos (th_pos H hu j t) (th_pos H hu i 0)).le
        _ ≤ (q ^ t * (th B (u 0) j 0 * th B (u 0) i t)) * (q * phi B i t) :=
            mul_le_mul_of_nonneg_right ih (mul_nonneg hq0 hi.le)
        _ = q ^ (t + 1) * (th B (u 0) j 0 * th B (u 0) i (t + 1)) * Bt B (u 0) t := by
            linear_combination -(q ^ t * q * th B (u 0) j 0) * e2
  have hc : 0 < B.ℓ j * (1 - ahi) * th B (u 0) i 0 :=
    mul_pos (mul_pos hℓ (by linarith)) (th_pos H hu i 0)
  obtain ⟨t, ht⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).eventually
    (gt_mem_nhds hc)).exists
  refine ⟨t, ?_⟩
  by_contra hcon
  rw [not_lt, Fj_nonneg_iff H hu] at hcon
  have hle1 : ∀ i t, th B (u 0) i t ≤ 1 := fun i t => by
    rw [← th_sum H hv t]
    exact single_le_sum (f := fun i => th B (u 0) i t) (fun i _ => (th_pos H hu i t).le) (mem_univ i)
  have hut : u t ≤ ahi := by
    have h1 := Bt_pos H hv t
    have h2 := mul_le_mul_of_nonneg_left (hu.1 (t + 1)).2.le h1.le
    have : u t ≤ B.a t := by
      rw [hu.2 t]; exact mul_le_of_le_one_right (H.a_pos t).le (by linarith)
    exact this.trans (ha t)
  have h3 : B.ℓ j * (1 - ahi) ≤ th B (u 0) j t :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hℓ.le) hcon
  have h4 := mul_le_mul_of_nonneg_right h3 (th_pos H hu i 0).le
  have h5 : th B (u 0) j 0 * th B (u 0) i t ≤ 1 :=
    (mul_le_of_le_one_right (th_pos H hu j 0).le (hle1 i t)).trans (hle1 j 0)
  have h6 := mul_le_mul_of_nonneg_left h5 (pow_nonneg hq0 t)
  linarith [hratio t]

/-- **Given its starting value, the path is the series (PROVED).** Any
solution is `usol` at its own date-zero value, so nothing else is free. -/
theorem eq_usol (t : ℕ) : u t = usol B (u 0) t := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_rate H
  have hv := u0_mem hu
  have key : ∀ n t, |u t - usol B (u 0) t| ≤ r ^ n := by
    intro n
    induction n with
    | zero =>
      intro t
      have h1 := hu.1 t
      have h2 := usol_mem H hr1 hr hv t
      rw [pow_zero, abs_le]
      constructor <;> linarith [h2.1, h2.2, h1.1, h1.2]
    | succ n ih =>
      intro t
      have e : u t - usol B (u 0) t
          = B.a t * Bt B (u 0) t * (u (t + 1) - usol B (u 0) (t + 1)) := by
        rw [hu.2 t, usol_rec H hr0 hr1 hr hv t]; ring
      have hB := Bt_pos H hv t
      have hab := mul_pos (H.a_pos t) hB
      have habr : B.a t * Bt B (u 0) t ≤ r :=
        (mul_le_of_le_one_left hB.le (H.a_lt t).le).trans (Bt_le H hv hr t)
      rw [e, abs_mul, abs_of_pos hab, pow_succ, mul_comm (r ^ n)]
      exact mul_le_mul habr (ih _) (abs_nonneg _) hr0
  have h0 : |u t - usol B (u 0) t| ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) fun n => key n t
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

end Props

/-! ## The headline -/

/-- Everything the household side delivers. -/
def BlockProps (B : HBlock I) (u : ℕ → ℝ) : Prop :=
  -- claims start at the given shares
  (∀ j, Fj B u j 0 = B.x0 j * B.K0) ∧
  (∀ t, 0 < Kp B u t ∧ 0 < wage B u t ∧
    -- the given share of resources is capital income
    B.R t * Kp B u t = B.a t * res B u t ∧
    -- claims clear, and goods balance
    ∑ j, Fj B u j t = Kp B u t ∧ (∑ j, cj B u j t) + Kp B u (t + 1) = res B u t ∧
    -- human wealth is the value of future net wages
    HasSum (fun n => (∏ i ∈ range n, (B.R (t + 1 + i))⁻¹) * wage B u (t + n)) (Hw B u t)) ∧
  -- every household consumes and meets its budget
  (∀ j t, 0 < cj B u j t ∧
    cj B u j t + Fj B u j (t + 1) = B.R t * Fj B u j t + B.ℓ j * wage B u t) ∧
  -- every whole plan is best, up to a tail that vanishes
  ∀ j, Tendsto (tail B u j) atTop (𝓝 0) ∧
    ∀ T (c F : ℕ → ℝ), F 0 = Fj B u j 0 → (∀ t, 0 ≤ F t) → (∀ t, t < T → 0 < c t) →
      (∀ t, t < T → c t + F (t + 1) = B.R t * F t + B.ℓ j * wage B u t) →
      utilC (B.σ j) (B.β j) c T ≤ utilC (B.σ j) (B.β j) (cj B u j) T + tail B u j T

theorem block_props [Nonempty I] {B : HBlock I} {k : ℝ} (H : BHyp B k) {u : ℕ → ℝ}
    (hu : IsBlockEq B u) : BlockProps B u :=
  ⟨Fj_zero H hu, fun t => ⟨Kp_pos H hu t, wage_pos H hu t, capital_income H t,
      claims_clear H hu t, goods H hu t, Hw_hasSum H hu t⟩,
    fun j t => ⟨cj_pos H hu j t, budget H hu j t⟩,
    fun j => ⟨tail_tendsto H hu j, fun T c F h0 h1 h2 h3 =>
      plan_optimal H hu j T c F (by rw [h0, Fj_zero H hu]) h1 h2 h3⟩⟩

/-- **The household side closes (PROVED)** on every path of returns and of
capital's share of resources that meets `BHyp`. -/
theorem households_close [Nonempty I] {B : HBlock I} {k : ℝ} (H : BHyp B k) :
    ∃ u, IsBlockEq B u ∧ BlockProps B u := by
  obtain ⟨u, hu⟩ := block_exists H
  exact ⟨u, hu, block_props H hu⟩

/-! ## The single chain is one case -/

section Chain

variable {κ J : Type*} [Fintype κ] [Fintype J]

/-- The household side of `CompleteLoopOneChain` on its capital path `L`. -/
noncomputable def ofChain (E : Econ I κ J) (L : ℕ → ℝ) : HBlock I where
  σ := E.σ
  β := E.P.β
  x0 := E.P.x0
  ℓ := E.ℓ
  K0 := E.P.K0
  R := RL1 E L
  a := aL E L

/-- Capital income over total wealth on the chain. -/
noncomputable def uL (E : Econ I κ J) (L : ℕ → ℝ) (t : ℕ) : ℝ := 1 / (1 + hI E L t)

/-- **The single chain solves this household side (PROVED)**, with the same
capital and the same claims. -/
theorem one_chain_is_block [Nonempty I] {E : Econ I κ J} {m M ρlo k lbar : ℝ}
    (H : OHyp E m M ρlo k lbar) {L : ℕ → ℝ} (hEq : IsOneEq E L m M)
    (hh : ∀ t, 0 ≤ hI E L t ∧ 1 + hI E L t ≤ gmax E) :
    BHyp (ofChain E L) k ∧ IsBlockEq (ofChain E L) (uL E L) ∧
      (∀ t, Kp (ofChain E L) (uL E L) t = L t) ∧
      ∀ j t, Fj (ofChain E L) (uL E L) j t = FjL E L j t := by
  have ha := aL_pos H hEq
  have ha1 : ∀ t, aL E L t < 1 := fun t => aR_lt_one H t (Lp H hEq t)
  have hB : BHyp (ofChain E L) k :=
    { path := fun j => CompleteLoopCRRAGeneric.pathHyp_of H.r hEq.2.1 j
      a_pos := ha
      a_lt := ha1
      x0_nonneg := fun j => (H.r.base.reg.x0_pos j).le
      ℓ_nonneg := H.ℓ_nonneg
      own_or_work := fun j => add_pos_of_pos_of_nonneg (H.r.base.reg.x0_pos j) (H.ℓ_nonneg j)
      x0_sum := H.r.base.reg.x0_sum
      ℓ_sum := H.ℓ_sum
      K0_pos := by show 0 < E.P.K0; rw [← hEq.1]; exact Lp H hEq 0 }
  have hpos : ∀ t, 0 < hI E L t := fun t => by
    rw [hI_rec hEq t]
    have h1 : 0 < cI E L t := by
      unfold cI; rw [sub_pos, lt_div_iff₀ (ha t), one_mul]; exact ha1 t
    have h2 : 0 ≤ qI E L t := by
      unfold qI sS
      exact div_nonneg (div_nonneg (Lp H hEq _).le (fL_pos H hEq t).le) (ha t).le
    linarith [mul_nonneg h2 (hh (t + 1)).1]
  have hu01 : ∀ t, 0 < uL E L t ∧ uL E L t < 1 := fun t => by
    unfold uL
    have := hpos t
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hth0 : ∀ j, th0 (ofChain E L) (uL E L 0) j = th0L E L j := fun j => by
    have : 1 + hI E L 0 ≠ 0 := by linarith [hpos 0]
    show E.P.x0 j * uL E L 0 + E.ℓ j * (1 - uL E L 0) = _
    unfold uL th0L
    field_simp
    ring
  have hMn : ∀ t, Mn (ofChain E L) (uL E L 0) t = MnL E L t := fun t =>
    sum_congr rfl fun j _ => by rw [hth0]; rfl
  have hth : ∀ j t, th (ofChain E L) (uL E L 0) j t = thL E L j t := fun j t => by
    unfold th thL; rw [hth0, hMn]; rfl
  have hBt : ∀ t, Bt (ofChain E L) (uL E L 0) t = BtL E L t := fun t => by
    rw [Bt_eq hB ⟨(hu01 0).1.le, (hu01 0).2.le⟩ t]
    exact sum_congr rfl fun j _ => by rw [hth]; rfl
  have hBt1 : ∀ t, BtL E L t < 1 := fun t => by
    obtain ⟨r, -, hr1, hr⟩ := exists_rate hB
    rw [← hBt t]
    exact (Bt_le hB ⟨(hu01 0).1.le, (hu01 0).2.le⟩ hr t).trans_lt hr1
  have hden : ∀ t, 0 < 1 + (1 - BtL E L t) * hI E L (t + 1) := fun t => by
    have := mul_pos (sub_pos.mpr (hBt1 t)) (hpos (t + 1)); linarith
  have hrec : ∀ t, uL E L t = aL E L t * (1 - BtL E L t + BtL E L t * uL E L (t + 1)) := fun t => by
    have hg := g_rec H hEq t
    rw [rate_eq H hEq t] at hg
    have h1 := hpos t
    have h2 := hpos (t + 1)
    have hd := (hden t).ne'
    have h3 : 1 + hI E L (t + 1) ≠ 0 := by linarith
    have h4 : 1 + hI E L t ≠ 0 := by linarith
    have e : 1 + BtL E L t / (1 + (1 - BtL E L t) * hI E L (t + 1)) * hI E L (t + 1)
        = (1 + hI E L (t + 1)) / (1 + (1 - BtL E L t) * hI E L (t + 1)) := by
      field_simp; ring
    rw [e, eq_div_iff hd] at hg
    unfold uL
    rw [div_eq_iff h4]
    field_simp
    linarith
  have hu : IsBlockEq (ofChain E L) (uL E L) := ⟨hu01, fun t => by rw [hBt]; exact hrec t⟩
  have hK : ∀ t, Kp (ofChain E L) (uL E L) t = L t := by
    intro t
    induction t with
    | zero => exact hEq.1.symm
    | succ t ih =>
      show Bt (ofChain E L) (uL E L 0) t * uL E L (t + 1)
        * (RL1 E L t * Kp (ofChain E L) (uL E L) t / uL E L t) = L (t + 1)
      rw [ih, hBt, RL1_mul H hEq, capI_eq H hEq, hEq.2.2.1 t]
      have h1 := hpos t
      have h2 := hpos (t + 1)
      have hd := (hden t).ne'
      have hut := (hu01 t).1.ne'
      have h3 : 1 + hI E L (t + 1) ≠ 0 := by linarith
      have hr := hrec t
      have e : (1 - BtL E L t + BtL E L t * uL E L (t + 1))
          = (1 + (1 - BtL E L t) * hI E L (t + 1)) * uL E L (t + 1) := by
        unfold uL; field_simp; ring
      rw [e] at hr
      rw [mul_div_assoc', div_eq_iff hut, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hd]
      linear_combination (-(BtL E L t * fL E L t)) * hr
  refine ⟨hB, hu, hK, fun j t => ?_⟩
  have hO : Om (ofChain E L) (uL E L) t = OmL E L t := by
    have h4 : 1 + hI E L t ≠ 0 := by linarith [hpos t]
    show RL1 E L t * Kp (ofChain E L) (uL E L) t / uL E L t = _
    rw [hK, RL1_mul H hEq, capI_eq H hEq]
    unfold uL OmL
    field_simp
  have hHw : Hw (ofChain E L) (uL E L) t = HhL E L t := by
    have h4 : 1 + hI E L t ≠ 0 := by linarith [hpos t]
    unfold Hw
    rw [hO]
    unfold uL OmL HhL
    field_simp
    ring
  unfold Fj FjL
  rw [hth, hO, hHw]
  rfl

/-- **No borrowing on the single chain from a plain start (PROVED).** One
curvature, labour with the most patient, and each household with labour
starts with a share of claims at least as large as its share of labour. The
bound `gmax`, which is loose at ordinary patience, is not used. -/
theorem one_chain_no_borrowing [Nonempty I] {E : Econ I κ J} {m M ρlo k lbar : ℝ}
    (H : OHyp E m M ρlo k lbar) {L : ℕ → ℝ} (hEq : IsOneEq E L m M)
    (hh : ∀ t, 0 ≤ hI E L t ∧ 1 + hI E L t ≤ gmax E) (hσ : ∀ i j, E.σ i = E.σ j)
    (hPL : CompleteLoopHouseholds.PatientLabour E.P E.ℓ)
    (hstart : ∀ j, 0 < E.ℓ j → E.ℓ j ≤ E.P.x0 j) (j : I) (t : ℕ) : 0 ≤ FjL E L j t := by
  obtain ⟨hB, hu, -, hF⟩ := one_chain_is_block H hEq hh
  rw [← hF]
  exact no_borrowing hB hu hσ hPL (fun j hj t => start_of_le hB hu j (hstart j hj) t) j t

end Chain

/-! ## Non-vacuity: a return that jumps, and one worker -/

/-- Patience `1/4` and `1/9`. -/
noncomputable def wβ : Fin 2 → ℝ := ![1 / 4, 1 / 9]

theorem wpath (j : Fin 2) : PathHyp 2 (wβ j) negR (1 / 4) where
  σ_pos := by norm_num
  σ_ne_one := by norm_num
  β_pos := by fin_cases j <;> norm_num [wβ]
  R_pos := negHyp.R_pos
  k_lt_one := by norm_num
  bound := fun t => by
    have h := negHyp.bound t
    have hp := Real.rpow_pos_of_pos (negHyp.R_pos (t + 1)) (1 - 2)
    have : wβ j ≤ 1 / 4 := by fin_cases j <;> norm_num [wβ]
    exact (mul_le_mul_of_nonneg_right this hp.le).trans h

theorem rho9 (t : ℕ) : rho 2 (1 / 9) negR t = if t = 0 then 1 / 6 else 1 / 3 := by
  have h := neg_rho t
  have e : rho 2 (1 / 9) negR t = 2 / 3 * rho 2 (1 / 4) negR t := by
    unfold rho
    rw [kapT_eq, kapT_eq, show (1 / 9 : ℝ) * negR (t + 1) ^ (1 - 2 : ℝ)
      = (2 / 3) ^ (2 : ℝ) * (1 / 4 * negR (t + 1) ^ (1 - 2 : ℝ)) by
        rw [Real.rpow_two]; ring,
      Real.mul_rpow (by positivity)
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos (negHyp.R_pos _) _)).le,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [e, h]; split_ifs <;> norm_num

theorem z9_succ (t : ℕ) : z 2 (1 / 9) negR (t + 1) = 3 / 2 := by
  unfold z prodRho
  have : ∀ n, ∏ j ∈ range n, rho 2 (1 / 9) negR (t + 1 + j) = (1 / 3) ^ n := fun n => by
    rw [prod_congr rfl fun j _ => by rw [rho9, ite_eq_right (by omega : t + 1 + j ≠ 0)],
      prod_const, card_range]
  simp only [this]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- Saved fractions: `1/3` then `1/2` for the patient household, `1/5` then
`1/3` for the other. -/
theorem wphi (t : ℕ) :
    sOpt 2 (1 / 4) negR t = (if t = 0 then 1 / 3 else 1 / 2) ∧
      sOpt 2 (1 / 9) negR t = (if t = 0 then 1 / 5 else 1 / 3) := by
  have h9 := wpath 1
  rw [show wβ 1 = 1 / 9 by simp [wβ]] at h9
  cases t with
  | zero =>
    have hz : z 2 (1 / 9) negR 0 = 5 / 4 := by
      rw [z_rec h9, z9_succ, rho9]; norm_num
    unfold sOpt
    rw [neg_z_succ, neg_z0, neg_rho0, z9_succ, hz, rho9]
    norm_num
  | succ t =>
    unfold sOpt
    rw [neg_z_succ, neg_z_succ, neg_rho_succ, z9_succ, z9_succ, rho9]
    norm_num

/-- Two households on the return path `1, 4, 1, 1, …`. -/
noncomputable def mk2 (x0 ℓ : Fin 2 → ℝ) (a : ℕ → ℝ) : HBlock (Fin 2) :=
  ⟨fun _ => 2, wβ, x0, ℓ, 1, negR, a⟩

/-- Equal claims, and the patient household does all the work. -/
noncomputable def wBase : HBlock (Fin 2) := mk2 ![1 / 2, 1 / 2] ![1, 0] 0

/-- The income share that keeps human wealth equal to capital income. -/
noncomputable def wa (t : ℕ) : ℝ := 1 / (2 - Bt wBase (1 / 2) t)

/-- The witness. -/
noncomputable def wB : HBlock (Fin 2) := mk2 ![1 / 2, 1 / 2] ![1, 0] wa

theorem mk2_hyp {x0 ℓ : Fin 2 → ℝ} {a : ℕ → ℝ} (ha : ∀ t, 0 < a t ∧ a t < 1)
    (hx : ∀ j, 0 < x0 j) (hℓ : ∀ j, 0 ≤ ℓ j) (hxs : ∑ j, x0 j = 1) (hℓs : ∑ j, ℓ j = 1) :
    BHyp (mk2 x0 ℓ a) (1 / 4) :=
  ⟨wpath, fun t => (ha t).1, fun t => (ha t).2, fun j => (hx j).le, hℓ,
    fun j => add_pos_of_pos_of_nonneg (hx j) (hℓ j), hxs, hℓs, one_pos⟩

theorem wBt (t : ℕ) : 0 < Bt wBase (1 / 2) t ∧ Bt wBase (1 / 2) t < 1 := by
  -- the share does not depend on the income path, so any admissible one gives the bound
  have H : BHyp (mk2 ![1 / 2, 1 / 2] ![1, 0] fun _ => 1 / 2) (1 / 4) :=
    mk2_hyp (fun _ => by norm_num) (fun j => by fin_cases j <;> norm_num)
      (fun j => by fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_two])
      (by norm_num [Fin.sum_univ_two])
  have hv : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨r, -, hr1, hr⟩ := exists_rate H
  exact ⟨Bt_pos H hv t, (Bt_le H hv hr t).trans_lt hr1⟩

theorem wB_hyp : BHyp wB (1 / 4) :=
  mk2_hyp (fun t => by
      obtain ⟨h0, h1⟩ := wBt t
      unfold wa
      exact ⟨by apply div_pos one_pos; linarith, by rw [div_lt_one (by linarith)]; linarith⟩)
    (fun j => by fin_cases j <;> norm_num) (fun j => by fin_cases j <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two])

theorem wB_eq : IsBlockEq wB fun _ => 1 / 2 := by
  refine ⟨fun _ => by norm_num, fun t => ?_⟩
  obtain ⟨h0, h1⟩ := wBt t
  show (1 / 2 : ℝ) = 1 / (2 - Bt wBase (1 / 2) t)
    * (1 - Bt wBase (1 / 2) t + Bt wBase (1 / 2) t * (1 / 2))
  have : 2 - Bt wBase (1 / 2) t ≠ 0 := by linarith
  field_simp
  ring

/-- **Non-vacuity (PROVED).** The return jumps from `1` to `4` and back.
Capital income is `10/17` of resources at date zero and moves after. The
two households start with half of the claims each, and the patient one does
all the work. The household side closes, nobody ever borrows, and at date
zero the worker consumes `1`, the owner `2/5`, and next capital is `3/10`,
of which the worker holds `1/5` and the owner `1/10`. -/
theorem households_witness :
    BHyp wB (1 / 4) ∧ IsBlockEq wB (fun _ => 1 / 2) ∧ BlockProps wB (fun _ => 1 / 2) ∧
      (∀ j t, 0 ≤ Fj wB (fun _ => 1 / 2) j t) ∧
      wB.a 0 = 10 / 17 ∧ res wB (fun _ => 1 / 2) 0 = 17 / 10 ∧
      cj wB (fun _ => 1 / 2) 0 0 = 1 ∧ cj wB (fun _ => 1 / 2) 1 0 = 2 / 5 ∧
      Kp wB (fun _ => 1 / 2) 1 = 3 / 10 ∧
      Fj wB (fun _ => 1 / 2) 0 1 = 1 / 5 ∧ Fj wB (fun _ => 1 / 2) 1 1 = 1 / 10 := by
  have H := wB_hyp
  have hu := wB_eq
  have hp0 : phi wB 0 0 = 1 / 3 := by
    show sOpt 2 (wβ 0) negR 0 = _
    rw [show wβ 0 = 1 / 4 by simp [wβ], (wphi 0).1]; simp
  have hp1 : phi wB 1 0 = 1 / 5 := by
    show sOpt 2 (wβ 1) negR 0 = _
    rw [show wβ 1 = 1 / 9 by simp [wβ], (wphi 0).2]; simp
  have ht0 : th wB (1 / 2) 0 0 = 3 / 4 := by
    rw [th_zero H]; show (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 * (1 / 2) + (![1, 0] : Fin 2 → ℝ) 0 * _ = _
    norm_num
  have ht1 : th wB (1 / 2) 1 0 = 1 / 4 := by
    rw [th_zero H]; show (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 * (1 / 2) + (![1, 0] : Fin 2 → ℝ) 1 * _ = _
    norm_num
  have hB0 : Bt wB (1 / 2) 0 = 3 / 10 := by
    rw [Bt_eq H (by norm_num), Fin.sum_univ_two, hp0, hp1, ht0, ht1]; norm_num
  have ha0 : wB.a 0 = 10 / 17 := by
    show 1 / (2 - Bt wB (1 / 2) 0) = _
    rw [hB0]; norm_num
  have hR0 : wB.R 0 = 1 := by show negR 0 = 1; simp [negR]
  have hR1 : wB.R 1 = 4 := negR_one
  have hO : Om wB (fun _ => 1 / 2) 0 = 2 := by
    show wB.R 0 * 1 / (1 / 2) = _
    rw [hR0]; norm_num
  have hr : res wB (fun _ => 1 / 2) 0 = 17 / 10 := by
    show wB.R 0 * 1 / wB.a 0 = _
    rw [hR0, ha0]; norm_num
  have hc0 : cj wB (fun _ => 1 / 2) 0 0 = 1 := by unfold cj; rw [hp0, hO, ht0]; norm_num
  have hc1 : cj wB (fun _ => 1 / 2) 1 0 = 2 / 5 := by unfold cj; rw [hp1, hO, ht1]; norm_num
  have hK1 : Kp wB (fun _ => 1 / 2) 1 = 3 / 10 := by
    rw [Kp_succ (B := wB) (u := fun _ => 1 / 2) 0, hO, hB0]; norm_num
  have hw : wage wB (fun _ => 1 / 2) 0 = 7 / 10 := by unfold wage; rw [hr, ha0]; norm_num
  have hF : ∀ j, Fj wB (fun _ => 1 / 2) j 1
      = 1 / 2 + wB.ℓ j * (7 / 10) - cj wB (fun _ => 1 / 2) j 0 := fun j => by
    have := budget H hu j 0
    rw [hw, hR0, Fj_zero H hu, show wB.x0 j * wB.K0 = 1 / 2 by
      show (![1 / 2, 1 / 2] : Fin 2 → ℝ) j * 1 = _; fin_cases j <;> norm_num] at this
    linarith
  refine ⟨H, hu, block_props H hu, ?_, ha0, hr, hc0, hc1, hK1, ?_, ?_⟩
  · refine no_borrowing H hu (fun _ _ => rfl) (fun j hj i => ?_) fun j hj t => ?_
    · fin_cases j
      · fin_cases i <;> norm_num [wB, mk2, wβ]
      · norm_num [wB, mk2] at hj
    · have := mul_nonneg (H.x0_nonneg j) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simpa using this
  · rw [hF, hc0]; show 1 / 2 + (![1, 0] : Fin 2 → ℝ) 0 * _ - _ = _; norm_num
  · rw [hF, hc1]; show 1 / 2 + (![1, 0] : Fin 2 → ℝ) 1 * _ - _ = _; norm_num

/-! ## NEGATIVE: labour away from the most patient -/

/-- The two households split claims and labour equally, and capital income is
half of resources. -/
noncomputable def nB : HBlock (Fin 2) := mk2 ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] fun _ => 1 / 2

/-- **NEGATIVE: drop only "labour sits with the most patient" in
`no_borrowing`.** Curvature is shared, and both households start with as
large a share of claims as of labour, so the start condition holds on
every solution. A solution exists, and on every solution the less patient
household ends up with negative claims. -/
theorem labour_with_impatient_NEGATIVE :
    BHyp nB (1 / 4) ∧ (∀ i j, nB.σ i = nB.σ j) ∧
      (∃ u, IsBlockEq nB u) ∧
      (∀ u, IsBlockEq nB u → ∀ j t, nB.ℓ j * (u 0 - u t) ≤ nB.x0 j * u 0) ∧
      ¬ (∀ j, 0 < nB.ℓ j → ∀ i, nB.β i ≤ nB.β j) ∧
      ∀ u, IsBlockEq nB u → ∃ t, Fj nB u 1 t < 0 := by
  have H : BHyp nB (1 / 4) :=
    mk2_hyp (fun _ => by norm_num) (fun j => by fin_cases j <;> norm_num)
      (fun j => by fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_two])
      (by norm_num [Fin.sum_univ_two])
  refine ⟨H, fun _ _ => rfl, block_exists H, fun u hu j t => start_of_le H hu j le_rfl t,
    fun h => ?_, fun u hu => ?_⟩
  · have := h 1 (by norm_num [nB, mk2]) 0
    norm_num [nB, mk2, wβ] at this
  · refine impatient_worker_borrows H hu (i := 0) (j := 1) (q := 2 / 3) (ahi := 1 / 2)
      (by norm_num [nB, mk2]) (by norm_num) (by norm_num) (fun t => ?_) (by norm_num)
      fun _ => le_rfl
    show sOpt 2 (wβ 1) negR t ≤ 2 / 3 * sOpt 2 (wβ 0) negR t
    rw [show wβ 1 = 1 / 9 by simp [wβ], show wβ 0 = 1 / 4 by simp [wβ], (wphi t).1, (wphi t).2]
    split_ifs <;> norm_num

end CompleteLoopVoteHouseholds

#print axioms CompleteLoopVoteHouseholds.phi_pos
#print axioms CompleteLoopVoteHouseholds.exists_rate
#print axioms CompleteLoopVoteHouseholds.pr_pos
#print axioms CompleteLoopVoteHouseholds.th0_nonneg
#print axioms CompleteLoopVoteHouseholds.th0_sum
#print axioms CompleteLoopVoteHouseholds.Mn_pos
#print axioms CompleteLoopVoteHouseholds.Bt_pos
#print axioms CompleteLoopVoteHouseholds.Bt_le
#print axioms CompleteLoopVoteHouseholds.th_nonneg
#print axioms CompleteLoopVoteHouseholds.th_sum
#print axioms CompleteLoopVoteHouseholds.th_succ
#print axioms CompleteLoopVoteHouseholds.Bt_eq
#print axioms CompleteLoopVoteHouseholds.th_zero
#print axioms CompleteLoopVoteHouseholds.prod_bounds
#print axioms CompleteLoopVoteHouseholds.ser_bounds
#print axioms CompleteLoopVoteHouseholds.ser_summable
#print axioms CompleteLoopVoteHouseholds.usol_rec
#print axioms CompleteLoopVoteHouseholds.usol_mem
#print axioms CompleteLoopVoteHouseholds.usol_strict
#print axioms CompleteLoopVoteHouseholds.Bt_continuousOn
#print axioms CompleteLoopVoteHouseholds.usol_continuousOn
#print axioms CompleteLoopVoteHouseholds.block_exists
#print axioms CompleteLoopVoteHouseholds.u0_mem
#print axioms CompleteLoopVoteHouseholds.R_pos
#print axioms CompleteLoopVoteHouseholds.Kp_pos
#print axioms CompleteLoopVoteHouseholds.Om_pos
#print axioms CompleteLoopVoteHouseholds.Hw_nonneg
#print axioms CompleteLoopVoteHouseholds.res_pos
#print axioms CompleteLoopVoteHouseholds.wage_pos
#print axioms CompleteLoopVoteHouseholds.Om_succ
#print axioms CompleteLoopVoteHouseholds.res_eq
#print axioms CompleteLoopVoteHouseholds.Kp_succ
#print axioms CompleteLoopVoteHouseholds.capital_income
#print axioms CompleteLoopVoteHouseholds.Hw_rec
#print axioms CompleteLoopVoteHouseholds.Hw_hasSum
#print axioms CompleteLoopVoteHouseholds.Omj_succ
#print axioms CompleteLoopVoteHouseholds.R_Fj
#print axioms CompleteLoopVoteHouseholds.budget
#print axioms CompleteLoopVoteHouseholds.Fj_zero
#print axioms CompleteLoopVoteHouseholds.claims_clear
#print axioms CompleteLoopVoteHouseholds.goods
#print axioms CompleteLoopVoteHouseholds.th_pos
#print axioms CompleteLoopVoteHouseholds.Omj_pos
#print axioms CompleteLoopVoteHouseholds.cj_eq
#print axioms CompleteLoopVoteHouseholds.cj_pos
#print axioms CompleteLoopVoteHouseholds.plan_optimal
#print axioms CompleteLoopVoteHouseholds.tail_tendsto
#print axioms CompleteLoopVoteHouseholds.Fj_nonneg_iff
#print axioms CompleteLoopVoteHouseholds.Bt_le_max
#print axioms CompleteLoopVoteHouseholds.th_mono
#print axioms CompleteLoopVoteHouseholds.no_borrowing
#print axioms CompleteLoopVoteHouseholds.start_of_le
#print axioms CompleteLoopVoteHouseholds.impatient_worker_borrows
#print axioms CompleteLoopVoteHouseholds.eq_usol
#print axioms CompleteLoopVoteHouseholds.block_props
#print axioms CompleteLoopVoteHouseholds.households_close
#print axioms CompleteLoopVoteHouseholds.one_chain_is_block
#print axioms CompleteLoopVoteHouseholds.one_chain_no_borrowing
#print axioms CompleteLoopVoteHouseholds.wpath
#print axioms CompleteLoopVoteHouseholds.rho9
#print axioms CompleteLoopVoteHouseholds.z9_succ
#print axioms CompleteLoopVoteHouseholds.wphi
#print axioms CompleteLoopVoteHouseholds.mk2_hyp
#print axioms CompleteLoopVoteHouseholds.wBt
#print axioms CompleteLoopVoteHouseholds.wB_hyp
#print axioms CompleteLoopVoteHouseholds.wB_eq
#print axioms CompleteLoopVoteHouseholds.households_witness
#print axioms CompleteLoopVoteHouseholds.labour_with_impatient_NEGATIVE
