/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RamseyConcave

/-!
# Euler plus transversality is enough for optimality, with partial depreciation (Stage 980)

**Status: PROVED.**

Resources `f(K) = A K^α + (1-δ)K` (Stage 979), log utility, discount `0 < β < 1`. A path of
capital `k` from `K_0` gives consumption `c_t = f(k_t) - k_{t+1}`.

Take a candidate path `k^p` with positive capital and consumption that satisfies the Euler
equation `c^p_{t+1} = β R(k^p_{t+1}) c^p_t`. Take any other path `k` from the same `K_0` with
positive capital and consumption.

* `gain_bound`: the discounted utility gain of `k` over `k^p` up to `T` is at most
  `-β^T (k_{T+1} - k^p_{T+1}) / c^p_T`.
* `gain_le_tail`: so it is at most `β^T k^p_{T+1} / c^p_T`.
* `optimal`: if also `β^T k^p_{T+1} / c^p_T → 0` (transversality) and both utility sums
  converge, no other path does better.

This is the sufficiency half of the Ramsey problem with partial depreciation. Unlike Stage 947
(full depreciation), it does not need a closed-form path.

**Not claimed here.** That an Euler path with transversality exists from every `K_0`.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace RamseySufficient
open ModifiedGoldenRule DepreciationGolden TransitionOptimal RamseyConcave

def cons (α A δ : ℝ) (k : ℕ → ℝ) (t : ℕ) : ℝ := fK α A δ (k t) - k (t + 1)

theorem gain_bound (α A β δ K0 : ℝ) (kp kk : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hkp0 : kp 0 = K0) (hkk0 : kk 0 = K0) (hkp : ∀ t, 0 < kp t)
    (hkk : ∀ t, 0 < kk t) (hcp : ∀ t, 0 < cons α A δ kp t) (hcc : ∀ t, 0 < cons α A δ kk t)
    (heu : ∀ t, cons α A δ kp (t + 1) = β * rgross α A δ (kp (t + 1)) * cons α A δ kp t)
    (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t *
        (Real.log (cons α A δ kk t) - Real.log (cons α A δ kp t)) ≤
      -(β ^ T * (kk (T + 1) - kp (T + 1)) / cons α A δ kp T) := by
  induction T with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul]
    have hl := log_diff_le _ _ (hcc 0) (hcp 0)
    have key : cons α A δ kk 0 - cons α A δ kp 0 = -(kk 1 - kp 1) := by
      show fK α A δ (kk 0) - kk 1 - (fK α A δ (kp 0) - kp 1) = _
      rw [hkk0, hkp0]; ring
    rw [key, neg_div] at hl
    exact hl
  | succ T ih =>
    rw [sum_range_succ]
    have hx := hcp T
    have hy := hcp (T + 1)
    have hbp : 0 ≤ β ^ (T + 1) := pow_nonneg hβ.le _
    have hR : 0 < rgross α A δ (kp (T + 1)) := by
      by_contra hneg
      have h0 := not_lt.1 hneg
      have : β * rgross α A δ (kp (T + 1)) * cons α A δ kp T ≤ 0 := by
        nlinarith [mul_pos hβ hx]
      rw [← heu T] at this
      linarith
    have hconc := fK_concave α A δ (kk (T + 1)) (kp (T + 1)) hα hα1 hA (hkk _) (hkp _)
    have hdiff : cons α A δ kk (T + 1) - cons α A δ kp (T + 1) ≤
        rgross α A δ (kp (T + 1)) * (kk (T + 1) - kp (T + 1)) -
          (kk (T + 1 + 1) - kp (T + 1 + 1)) := by
      unfold cons; linarith
    have hl := log_diff_le _ _ (hcc (T + 1)) hy
    have h1 : β ^ (T + 1) * (Real.log (cons α A δ kk (T + 1)) -
        Real.log (cons α A δ kp (T + 1))) ≤
        β ^ (T + 1) * ((rgross α A δ (kp (T + 1)) * (kk (T + 1) - kp (T + 1)) -
          (kk (T + 1 + 1) - kp (T + 1 + 1))) / cons α A δ kp (T + 1)) :=
      mul_le_mul_of_nonneg_left (hl.trans (div_le_div_of_nonneg_right hdiff hy.le)) hbp
    have h2 : β ^ (T + 1) * ((rgross α A δ (kp (T + 1)) * (kk (T + 1) - kp (T + 1)) -
          (kk (T + 1 + 1) - kp (T + 1 + 1))) / cons α A δ kp (T + 1)) =
        β ^ T * (kk (T + 1) - kp (T + 1)) / cons α A δ kp T -
          β ^ (T + 1) * (kk (T + 1 + 1) - kp (T + 1 + 1)) / cons α A δ kp (T + 1) := by
      have h3 := hR.ne'
      have h4 := hx.ne'
      have h5 := hβ.ne'
      rw [heu T]
      field_simp
      ring
    linarith

theorem gain_le_tail (α A β δ K0 : ℝ) (kp kk : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hkp0 : kp 0 = K0) (hkk0 : kk 0 = K0) (hkp : ∀ t, 0 < kp t)
    (hkk : ∀ t, 0 < kk t) (hcp : ∀ t, 0 < cons α A δ kp t) (hcc : ∀ t, 0 < cons α A δ kk t)
    (heu : ∀ t, cons α A δ kp (t + 1) = β * rgross α A δ (kp (t + 1)) * cons α A δ kp t)
    (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t *
        (Real.log (cons α A δ kk t) - Real.log (cons α A δ kp t)) ≤
      β ^ T * kp (T + 1) / cons α A δ kp T := by
  have hg := gain_bound α A β δ K0 kp kk hα hα1 hA hβ hkp0 hkk0 hkp hkk hcp hcc heu T
  have hpos : 0 ≤ β ^ T * kk (T + 1) / cons α A δ kp T :=
    div_nonneg (mul_nonneg (pow_nonneg hβ.le _) (hkk _).le) (hcp T).le
  have e : -(β ^ T * (kk (T + 1) - kp (T + 1)) / cons α A δ kp T) =
      β ^ T * kp (T + 1) / cons α A δ kp T - β ^ T * kk (T + 1) / cons α A δ kp T := by ring
  linarith

theorem optimal (α A β δ K0 : ℝ) (kp kk : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hkp0 : kp 0 = K0) (hkk0 : kk 0 = K0) (hkp : ∀ t, 0 < kp t)
    (hkk : ∀ t, 0 < kk t) (hcp : ∀ t, 0 < cons α A δ kp t) (hcc : ∀ t, 0 < cons α A δ kk t)
    (heu : ∀ t, cons α A δ kp (t + 1) = β * rgross α A δ (kp (t + 1)) * cons α A δ kp t)
    (htvc : Tendsto (fun T : ℕ => β ^ T * kp (T + 1) / cons α A δ kp T) atTop (𝓝 0))
    (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (cons α A δ kp t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (cons α A δ kk t)) atTop (𝓝 U')) :
    U' ≤ U := by
  have hD : Tendsto (fun T : ℕ => ∑ t ∈ range (T + 1), β ^ t *
      (Real.log (cons α A δ kk t) - Real.log (cons α A δ kp t))) atTop (𝓝 (U' - U)) := by
    have h := (hU'.comp (tendsto_add_atTop_nat 1)).sub (hU.comp (tendsto_add_atTop_nat 1))
    refine h.congr (fun T => ?_)
    simp only [Function.comp, ← sum_sub_distrib, mul_sub]
  have := le_of_tendsto_of_tendsto' hD htvc
    (fun T => gain_le_tail α A β δ K0 kp kk hα hα1 hA hβ hkp0 hkk0 hkp hkk hcp hcc heu T)
  linarith

/-- Concrete witness for `optimal`, applied by name at `α = 1 / 2`, `A = 2`,
`β = 1 / 2`, `δ = 0`, `K0 = 1`, with candidate and comparison path both the
constant path `1`. Consumption is constantly `2`, the Euler equation holds
since `β R(1) = 1`, transversality holds, and both utility sums equal
`log 2 / (1 - β)`. -/
theorem optimal_witness :
    Real.log 2 * (1 - 1 / 2)⁻¹ ≤ Real.log 2 * (1 - 1 / 2)⁻¹ := by
  have hcons : ∀ t : ℕ, cons (1 / 2) 2 0 (fun _ : ℕ => (1 : ℝ)) t = 2 := by
    intro t
    unfold cons RamseyConcave.fK
    show 2 * (1 : ℝ) ^ (1 / 2 : ℝ) + (1 - 0) * 1 - 1 = 2
    rw [Real.one_rpow]
    norm_num
  have heu : ∀ t : ℕ, cons (1 / 2) 2 0 (fun _ : ℕ => (1 : ℝ)) (t + 1) =
      (1 / 2) * rgross (1 / 2) 2 0 ((fun _ : ℕ => (1 : ℝ)) (t + 1)) *
        cons (1 / 2) 2 0 (fun _ : ℕ => (1 : ℝ)) t := by
    intro t
    rw [hcons (t + 1), hcons t]
    show (2 : ℝ) = (1 / 2) * rgross (1 / 2) 2 0 1 * 2
    unfold DepreciationGolden.rgross ModifiedGoldenRule.mpk
    rw [Real.one_rpow]
    norm_num
  have htvc : Tendsto (fun T : ℕ => (1 / 2 : ℝ) ^ T *
      (fun _ : ℕ => (1 : ℝ)) (T + 1) /
        cons (1 / 2) 2 0 (fun _ : ℕ => (1 : ℝ)) T) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const (1 / 2 : ℝ)
    rw [zero_mul] at h
    refine h.congr (fun T => ?_)
    rw [hcons T]
    show (1 / 2 : ℝ) ^ T * (1 / 2) = (1 / 2) ^ T * 1 / 2
    ring
  have hU : Tendsto (fun n => ∑ t ∈ range n, (1 / 2 : ℝ) ^ t *
      Real.log (cons (1 / 2) 2 0 (fun _ : ℕ => (1 : ℝ)) t)) atTop
      (𝓝 (Real.log 2 * (1 - 1 / 2)⁻¹)) := by
    have h := ((hasSum_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
      (Real.log 2)).tendsto_sum_nat
    refine h.congr (fun n => sum_congr rfl (fun t _ => ?_))
    rw [hcons t]
    ring
  exact optimal (1 / 2) 2 (1 / 2) 0 1 (fun _ : ℕ => (1 : ℝ))
    (fun _ : ℕ => (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl (fun _ : ℕ => by norm_num)
    (fun _ : ℕ => by norm_num)
    (fun t : ℕ => by rw [hcons t]; norm_num)
    (fun t : ℕ => by rw [hcons t]; norm_num) heu htvc _ _ hU hU

/-- The comparison path: start at `1`, then `1 / 4` for ever. -/
def kk980 (t : ℕ) : ℝ := if t = 0 then 1 else 1 / 4

/-- `(1 / 4) ^ (1 / 2) = 1 / 2`. -/
theorem quarter_rpow_half : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Witness for `optimal` comparing two different paths, applied by name at the same
parameters as `optimal_witness`: the candidate is the constant path `1` (consumption `2`),
the comparison path drops to `1 / 4` after date `0` (consumption `11 / 4`, then `1` for
ever). Every hypothesis is discharged, and the comparison's discounted log utility
`log (11 / 4)` is below the candidate's `2 log 2`. -/
theorem optimal_witness_two_paths :
    Real.log (11 / 4) ≤ Real.log 2 * (1 - 1 / 2)⁻¹ := by
  have hcons : ∀ t : ℕ, cons (1 / 2) 2 0 (fun _ : ℕ => (1 : ℝ)) t = 2 := by
    intro t
    unfold cons RamseyConcave.fK
    show 2 * (1 : ℝ) ^ (1 / 2 : ℝ) + (1 - 0) * 1 - 1 = 2
    rw [Real.one_rpow]
    norm_num
  have hkk0 : cons (1 / 2) 2 0 kk980 0 = 11 / 4 := by
    unfold cons RamseyConcave.fK kk980
    norm_num
  have hkk : ∀ t : ℕ, cons (1 / 2) 2 0 kk980 (t + 1) = 1 := by
    intro t
    unfold cons RamseyConcave.fK kk980
    simp only [Nat.add_one_ne_zero, ite_false]
    rw [quarter_rpow_half]
    norm_num
  have heu : ∀ t : ℕ, cons (1 / 2) 2 0 (fun _ : ℕ => (1 : ℝ)) (t + 1) =
      (1 / 2) * rgross (1 / 2) 2 0 ((fun _ : ℕ => (1 : ℝ)) (t + 1)) *
        cons (1 / 2) 2 0 (fun _ : ℕ => (1 : ℝ)) t := by
    intro t
    rw [hcons (t + 1), hcons t]
    show (2 : ℝ) = (1 / 2) * rgross (1 / 2) 2 0 1 * 2
    unfold DepreciationGolden.rgross ModifiedGoldenRule.mpk
    rw [Real.one_rpow]
    norm_num
  have htvc : Tendsto (fun T : ℕ => (1 / 2 : ℝ) ^ T *
      (fun _ : ℕ => (1 : ℝ)) (T + 1) /
        cons (1 / 2) 2 0 (fun _ : ℕ => (1 : ℝ)) T) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const (1 / 2 : ℝ)
    rw [zero_mul] at h
    refine h.congr (fun T => ?_)
    rw [hcons T]
    show (1 / 2 : ℝ) ^ T * (1 / 2) = (1 / 2) ^ T * 1 / 2
    ring
  have hU : Tendsto (fun n => ∑ t ∈ range n, (1 / 2 : ℝ) ^ t *
      Real.log (cons (1 / 2) 2 0 (fun _ : ℕ => (1 : ℝ)) t)) atTop
      (𝓝 (Real.log 2 * (1 - 1 / 2)⁻¹)) := by
    have h := ((hasSum_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
      (Real.log 2)).tendsto_sum_nat
    refine h.congr (fun n => sum_congr rfl (fun t _ => ?_))
    rw [hcons t]
    ring
  have hU' : Tendsto (fun n => ∑ t ∈ range n, (1 / 2 : ℝ) ^ t *
      Real.log (cons (1 / 2) 2 0 kk980 t)) atTop (𝓝 (Real.log (11 / 4))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Finset.sum_range_succ']
    simp only [hkk, hkk0, Real.log_one, mul_zero, Finset.sum_const_zero, pow_zero, one_mul,
      zero_add]
  exact optimal (1 / 2) 2 (1 / 2) 0 1 (fun _ : ℕ => (1 : ℝ)) kk980
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl (by simp [kk980]) (fun _ : ℕ => by norm_num)
    (fun t : ℕ => by unfold kk980; split_ifs <;> norm_num)
    (fun t : ℕ => by rw [hcons t]; norm_num)
    (fun t : ℕ => by cases t with
      | zero => rw [hkk0]; norm_num
      | succ t => rw [hkk t]; norm_num) heu htvc _ _ hU hU'

/-- NEGATIVE for `optimal`, dropping the single named hypothesis `hcc`
(positive consumption on the comparison path) in the same model
`α = 1 / 2`, `A = 2`, `β = 1 / 2`, `δ = 0`, `K0 = 1` with the same
candidate path as `optimal_witness`. The comparison path starts at `1`
and then stays at `9`; it is positive and its utility sum converges to
`log 6 / (1 - β)`, above the candidate value `log 2 / (1 - β)`, but its
first consumption is `f(1) - 9 = -6`, so `hcc` fails and the `optimal`
conclusion fails without it. -/
theorem optimal_NEGATIVE :
    ¬ ∀ (kk : ℕ → ℝ) (U' : ℝ), kk 0 = 1 → (∀ t : ℕ, 0 < kk t) →
      Tendsto (fun n => ∑ t ∈ range n, (1 / 2 : ℝ) ^ t *
        Real.log (cons (1 / 2) 2 0 kk t)) atTop (𝓝 U') →
      U' ≤ Real.log 2 * (1 - 1 / 2)⁻¹ := by
  intro h
  have hsqrt9 : (9 : ℝ) ^ ((1 : ℝ) / 2) = 3 := by
    rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlogcons : ∀ t : ℕ, Real.log (cons (1 / 2) 2 0
      (fun t : ℕ => match t with | 0 => (1 : ℝ) | _ + 1 => 9) t) =
      Real.log 6 := by
    intro t
    cases t with
    | zero =>
      have hc : cons (1 / 2) 2 0
          (fun t : ℕ => match t with | 0 => (1 : ℝ) | _ + 1 => 9) 0 = -6 := by
        unfold cons RamseyConcave.fK
        show 2 * (1 : ℝ) ^ (1 / 2 : ℝ) + (1 - 0) * 1 - 9 = -6
        rw [Real.one_rpow]
        norm_num
      rw [hc, Real.log_neg_eq_log]
    | succ s =>
      have hc : cons (1 / 2) 2 0
          (fun t : ℕ => match t with | 0 => (1 : ℝ) | _ + 1 => 9) (s + 1) =
          6 := by
        unfold cons RamseyConcave.fK
        show 2 * (9 : ℝ) ^ (1 / 2 : ℝ) + (1 - 0) * 9 - 9 = 6
        rw [hsqrt9]
        norm_num
      rw [hc]
  have hkk : ∀ t : ℕ, 0 <
      (fun t : ℕ => match t with | 0 => (1 : ℝ) | _ + 1 => 9) t := by
    intro t
    cases t with
    | zero => show (0 : ℝ) < 1; norm_num
    | succ s => show (0 : ℝ) < 9; norm_num
  have hU' : Tendsto (fun n => ∑ t ∈ range n, (1 / 2 : ℝ) ^ t *
      Real.log (cons (1 / 2) 2 0
        (fun t : ℕ => match t with | 0 => (1 : ℝ) | _ + 1 => 9) t)) atTop
      (𝓝 (Real.log 6 * (1 - 1 / 2)⁻¹)) := by
    have hsum := ((hasSum_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
      (Real.log 6)).tendsto_sum_nat
    refine hsum.congr (fun n => sum_congr rfl (fun t _ => ?_))
    rw [hlogcons t]
    ring
  have hle := h (fun t : ℕ => match t with | 0 => (1 : ℝ) | _ + 1 => 9)
    (Real.log 6 * (1 - 1 / 2)⁻¹) rfl hkk hU'
  have hinv : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  rw [hinv] at hle
  have hlog : Real.log 2 < Real.log 6 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end RamseySufficient

#print axioms RamseySufficient.gain_bound
#print axioms RamseySufficient.gain_le_tail
#print axioms RamseySufficient.optimal
#print axioms RamseySufficient.optimal_witness
#print axioms RamseySufficient.quarter_rpow_half
#print axioms RamseySufficient.optimal_witness_two_paths
#print axioms RamseySufficient.optimal_NEGATIVE
