/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RamseyFinite
import RamseyConcave

/-!

**Status: PROVED.**
# The finite-horizon optimum is unique under strictly concave utility (Stage 998)

Setting of Stage 995: resources `f(K) = A K^α + (1-δ)K`, plans `k_0, ..., k_T` from `K_0`
with `0 ≤ k_{t+1} ≤ f(k_t)`, consumption `c_t = f(k_t) - k_{t+1}`, and value
`Σ_{t<T} β^t u(c_t)`. Here `0 ≤ α ≤ 1`, `0 ≤ A`, `K_0 ≥ 0` and `β > 0`. Utility `u` is
strictly concave and nondecreasing on `[0, ∞)`. No condition on `δ` is needed.

* `fK_mid`: `f` is midpoint concave on `[0, ∞)`: `(f(a) + f(b))/2 ≤ f((a+b)/2)`.
* `feasible_nonneg`: every capital stock of a feasible plan is nonnegative.
* `midpoint_feasible`: the average of two feasible plans is feasible.
* `mid_cons_ge`: at every date the average plan consumes at least the average of the two
  consumptions.
* `cons_unique`: two optimal plans have the same consumption at every date.
* `plan_unique`: two optimal plans are equal.

The argument: if two optimal plans consumed differently at some date, their average would be
feasible and, by strict concavity of `u`, would have a value above the common optimal value.

**Not claimed here.** Uniqueness when `u` is only concave, or when `β = 0`. Uniqueness for log
utility, which Stage 995 does not cover. Any uniqueness result for the infinite-horizon
problem.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace RamseyUnique
open RamseyConcave RamseyFinite

/-- The average of two plans. -/
def mid {T : ℕ} (k k' : Fin (T + 1) → ℝ) : Fin (T + 1) → ℝ := fun i => (k i + k' i) / 2

/-- Consumption of a plan at date `t`. -/
def fcons (α A δ : ℝ) {T : ℕ} (k : Fin (T + 1) → ℝ) (t : Fin T) : ℝ :=
  fK α A δ (k t.castSucc) - k t.succ

theorem fK_mid (α A δ a b : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : (fK α A δ a + fK α A δ b) / 2 ≤ fK α A δ ((a + b) / 2) := by
  have hc : (1 / 2 : ℝ) * a ^ α + (1 / 2 : ℝ) * b ^ α ≤
      ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ α :=
    (Real.concaveOn_rpow hα0 hα1).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb) (by norm_num)
      (by norm_num) (by norm_num)
  have e : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  rw [e] at hc
  have h := mul_le_mul_of_nonneg_left hc hA
  have e1 : A * ((1 / 2 : ℝ) * a ^ α + (1 / 2 : ℝ) * b ^ α) =
      (A * a ^ α + A * b ^ α) / 2 := by ring
  rw [e1] at h
  unfold fK
  linarith

theorem feasible_nonneg (α A δ K0 : ℝ) (T : ℕ) (hK0 : 0 ≤ K0) (k : Fin (T + 1) → ℝ)
    (hk : k ∈ feasible α A δ K0 T) (i : Fin (T + 1)) : 0 ≤ k i := by
  obtain ⟨hk0, hkt⟩ := (mem_feasible α A δ K0 T k).1 hk
  induction i using Fin.induction with
  | zero =>
    rw [hk0]
    exact hK0
  | succ t _ => exact (hkt t).1

theorem midpoint_feasible (α A δ K0 : ℝ) (T : ℕ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hA : 0 ≤ A)
    (hK0 : 0 ≤ K0) (k k' : Fin (T + 1) → ℝ) (hk : k ∈ feasible α A δ K0 T)
    (hk' : k' ∈ feasible α A δ K0 T) : mid k k' ∈ feasible α A δ K0 T := by
  obtain ⟨hk0, hkt⟩ := (mem_feasible α A δ K0 T k).1 hk
  obtain ⟨hk0', hkt'⟩ := (mem_feasible α A δ K0 T k').1 hk'
  refine (mem_feasible α A δ K0 T _).2 ⟨?_, fun t => ?_⟩
  · show (k 0 + k' 0) / 2 = K0
    rw [hk0, hk0']
    ring
  · have ha := feasible_nonneg α A δ K0 T hK0 k hk t.castSucc
    have hb := feasible_nonneg α A δ K0 T hK0 k' hk' t.castSucc
    have hf := fK_mid α A δ (k t.castSucc) (k' t.castSucc) hα0 hα1 hA ha hb
    have h1 := hkt t
    have h2 := hkt' t
    show 0 ≤ (k t.succ + k' t.succ) / 2 ∧
      (k t.succ + k' t.succ) / 2 ≤ fK α A δ ((k t.castSucc + k' t.castSucc) / 2)
    constructor
    · linarith
    · linarith

theorem mid_cons_ge (α A δ K0 : ℝ) (T : ℕ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hA : 0 ≤ A)
    (hK0 : 0 ≤ K0) (k k' : Fin (T + 1) → ℝ) (hk : k ∈ feasible α A δ K0 T)
    (hk' : k' ∈ feasible α A δ K0 T) (t : Fin T) :
    (fcons α A δ k t + fcons α A δ k' t) / 2 ≤ fcons α A δ (mid k k') t := by
  have ha := feasible_nonneg α A δ K0 T hK0 k hk t.castSucc
  have hb := feasible_nonneg α A δ K0 T hK0 k' hk' t.castSucc
  have hf := fK_mid α A δ (k t.castSucc) (k' t.castSucc) hα0 hα1 hA ha hb
  show (fK α A δ (k t.castSucc) - k t.succ + (fK α A δ (k' t.castSucc) - k' t.succ)) / 2 ≤
    fK α A δ ((k t.castSucc + k' t.castSucc) / 2) - (k t.succ + k' t.succ) / 2
  linarith

theorem cons_unique (α A δ β K0 : ℝ) (T : ℕ) (u : ℝ → ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hA : 0 ≤ A) (hK0 : 0 ≤ K0) (hβ : 0 < β) (hu : StrictConcaveOn ℝ (Set.Ici 0) u)
    (hmono : MonotoneOn u (Set.Ici 0)) (k k' : Fin (T + 1) → ℝ)
    (hk : k ∈ feasible α A δ K0 T) (hk' : k' ∈ feasible α A δ K0 T)
    (hopt : ∀ m ∈ feasible α A δ K0 T, value α A δ β u T m ≤ value α A δ β u T k)
    (hopt' : ∀ m ∈ feasible α A δ K0 T, value α A δ β u T m ≤ value α A δ β u T k')
    (t : Fin T) : fcons α A δ k t = fcons α A δ k' t := by
  obtain ⟨_, hkt⟩ := (mem_feasible α A δ K0 T k).1 hk
  obtain ⟨_, hkt'⟩ := (mem_feasible α A δ K0 T k').1 hk'
  have hc0 : ∀ i : Fin T, 0 ≤ fcons α A δ k i := fun i => by
    unfold fcons
    linarith [(hkt i).2]
  have hc0' : ∀ i : Fin T, 0 ≤ fcons α A δ k' i := fun i => by
    unfold fcons
    linarith [(hkt' i).2]
  have hcm : ∀ i : Fin T, (1 / 2 : ℝ) * fcons α A δ k i + (1 / 2 : ℝ) * fcons α A δ k' i ≤
      fcons α A δ (mid k k') i := fun i => by
    have := mid_cons_ge α A δ K0 T hα0 hα1 hA hK0 k k' hk hk' i
    linarith
  have hmid0 : ∀ i : Fin T,
      0 ≤ (1 / 2 : ℝ) * fcons α A δ k i + (1 / 2 : ℝ) * fcons α A δ k' i := fun i => by
    have h1 := hc0 i
    have h2 := hc0' i
    linarith
  have hmono' : ∀ i : Fin T,
      u ((1 / 2 : ℝ) * fcons α A δ k i + (1 / 2 : ℝ) * fcons α A δ k' i) ≤
        u (fcons α A δ (mid k k') i) := fun i =>
    hmono (Set.mem_Ici.2 (hmid0 i)) (Set.mem_Ici.2 ((hmid0 i).trans (hcm i))) (hcm i)
  have key : ∀ i : Fin T,
      u (fcons α A δ k i) + u (fcons α A δ k' i) ≤ 2 * u (fcons α A δ (mid k k') i) :=
    fun i => by
    have h1 : (1 / 2 : ℝ) * u (fcons α A δ k i) + (1 / 2 : ℝ) * u (fcons α A δ k' i) ≤
        u ((1 / 2 : ℝ) * fcons α A δ k i + (1 / 2 : ℝ) * fcons α A δ k' i) :=
      hu.concaveOn.2 (Set.mem_Ici.2 (hc0 i)) (Set.mem_Ici.2 (hc0' i)) (by norm_num)
        (by norm_num) (by norm_num)
    have h2 := hmono' i
    linarith
  by_contra hne
  have hstrict : u (fcons α A δ k t) + u (fcons α A δ k' t) <
      2 * u (fcons α A δ (mid k k') t) := by
    have h1 : (1 / 2 : ℝ) * u (fcons α A δ k t) + (1 / 2 : ℝ) * u (fcons α A δ k' t) <
        u ((1 / 2 : ℝ) * fcons α A δ k t + (1 / 2 : ℝ) * fcons α A δ k' t) :=
      hu.2 (Set.mem_Ici.2 (hc0 t)) (Set.mem_Ici.2 (hc0' t)) hne (by norm_num)
        (by norm_num) (by norm_num)
    have h2 := hmono' t
    linarith
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin T)),
      β ^ (i : ℕ) * u (fcons α A δ k i) + β ^ (i : ℕ) * u (fcons α A δ k' i) ≤
        2 * (β ^ (i : ℕ) * u (fcons α A δ (mid k k') i)) := fun i _ => by
    have h := mul_le_mul_of_nonneg_left (key i) (pow_nonneg hβ.le (i : ℕ))
    have e1 : β ^ (i : ℕ) * (u (fcons α A δ k i) + u (fcons α A δ k' i)) =
        β ^ (i : ℕ) * u (fcons α A δ k i) + β ^ (i : ℕ) * u (fcons α A δ k' i) := by ring
    have e2 : β ^ (i : ℕ) * (2 * u (fcons α A δ (mid k k') i)) =
        2 * (β ^ (i : ℕ) * u (fcons α A δ (mid k k') i)) := by ring
    rw [e1, e2] at h
    exact h
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin T)),
      β ^ (i : ℕ) * u (fcons α A δ k i) + β ^ (i : ℕ) * u (fcons α A δ k' i) <
        2 * (β ^ (i : ℕ) * u (fcons α A δ (mid k k') i)) := by
    refine ⟨t, Finset.mem_univ t, ?_⟩
    have h := mul_lt_mul_of_pos_left hstrict (pow_pos hβ (t : ℕ))
    have e1 : β ^ (t : ℕ) * (u (fcons α A δ k t) + u (fcons α A δ k' t)) =
        β ^ (t : ℕ) * u (fcons α A δ k t) + β ^ (t : ℕ) * u (fcons α A δ k' t) := by ring
    have e2 : β ^ (t : ℕ) * (2 * u (fcons α A δ (mid k k') t)) =
        2 * (β ^ (t : ℕ) * u (fcons α A δ (mid k k') t)) := by ring
    rw [e1, e2] at h
    exact h
  have hsum := Finset.sum_lt_sum hle hex
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hv : value α A δ β u T k + value α A δ β u T k' <
      2 * value α A δ β u T (mid k k') := hsum
  have hm := hopt (mid k k') (midpoint_feasible α A δ K0 T hα0 hα1 hA hK0 k k' hk hk')
  have h1 := hopt' k hk
  linarith

theorem plan_unique (α A δ β K0 : ℝ) (T : ℕ) (u : ℝ → ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hA : 0 ≤ A) (hK0 : 0 ≤ K0) (hβ : 0 < β) (hu : StrictConcaveOn ℝ (Set.Ici 0) u)
    (hmono : MonotoneOn u (Set.Ici 0)) (k k' : Fin (T + 1) → ℝ)
    (hk : k ∈ feasible α A δ K0 T) (hk' : k' ∈ feasible α A δ K0 T)
    (hopt : ∀ m ∈ feasible α A δ K0 T, value α A δ β u T m ≤ value α A δ β u T k)
    (hopt' : ∀ m ∈ feasible α A δ K0 T, value α A δ β u T m ≤ value α A δ β u T k') :
    k = k' := by
  have hc := cons_unique α A δ β K0 T u hα0 hα1 hA hK0 hβ hu hmono k k' hk hk' hopt hopt'
  obtain ⟨hk0, _⟩ := (mem_feasible α A δ K0 T k).1 hk
  obtain ⟨hk0', _⟩ := (mem_feasible α A δ K0 T k').1 hk'
  funext i
  induction i using Fin.induction with
  | zero => rw [hk0, hk0']
  | succ t ih =>
    have h := hc t
    unfold fcons at h
    rw [ih] at h
    linarith

/-- Concrete witness for `plan_unique`, applied by name at `α = 0`,
`A = 1`, `δ = 1`, `β = 1 / 2`, `K0 = 1`, horizon `T = 2` and utility
`u c = c ^ (1 / 2)`, strictly concave and nondecreasing on `[0, ∞)`.
Resources are constantly `f(K) = 1`, so the value of a plan `m` is
`(1 - m 1) ^ (1 / 2) + (1 / 2) * (1 - m 2) ^ (1 / 2)` and `![1, 0, 0]`
is optimal. Every optimal plan equals `![1, 0, 0]`. -/
theorem plan_unique_witness :
    ∀ k' : Fin 3 → ℝ, k' ∈ feasible 0 1 1 1 2 →
      (∀ m ∈ feasible 0 1 1 1 2,
        value 0 1 1 (1 / 2) (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 m ≤
          value 0 1 1 (1 / 2) (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 k') →
      k' = ![1, 0, 0] := by
  have hfK : ∀ x : ℝ, fK 0 1 1 x = 1 := by
    intro x
    unfold fK
    rw [Real.rpow_zero]
    ring
  have hv : ∀ m : Fin 3 → ℝ,
      value 0 1 1 (1 / 2) (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 m =
        (1 - m 1) ^ ((1 : ℝ) / 2) + (1 / 2) * (1 - m 2) ^ ((1 : ℝ) / 2) := by
    intro m
    unfold value
    rw [Fin.sum_univ_two]
    show (1 / 2 : ℝ) ^ ((0 : Fin 2) : ℕ) *
        (fun c : ℝ => c ^ ((1 : ℝ) / 2)) (fK 0 1 1 (m 0) - m 1) +
      (1 / 2 : ℝ) ^ ((1 : Fin 2) : ℕ) *
        (fun c : ℝ => c ^ ((1 : ℝ) / 2)) (fK 0 1 1 (m 1) - m 2) = _
    rw [hfK (m 0), hfK (m 1)]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  have hk : ![1, 0, 0] ∈ feasible 0 1 1 1 2 := by
    refine (mem_feasible 0 1 1 1 2 _).2 ⟨by norm_num, fun t => ?_⟩
    fin_cases t
    · norm_num [hfK]
    · norm_num [hfK]
  have hopt : ∀ m ∈ feasible 0 1 1 1 2,
      value 0 1 1 (1 / 2) (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 m ≤
        value 0 1 1 (1 / 2) (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 ![1, 0, 0] := by
    intro m hm
    obtain ⟨_hm0, hmt⟩ := (mem_feasible 0 1 1 1 2 m).1 hm
    have hb1 : m 1 ≤ fK 0 1 1 (m 0) := (hmt 0).2
    rw [hfK] at hb1
    have hb2 : m 2 ≤ fK 0 1 1 (m 1) := (hmt 1).2
    rw [hfK] at hb2
    have h1nn : 0 ≤ m 1 := (hmt 0).1
    have h2nn : 0 ≤ m 2 := (hmt 1).1
    have hr1 : (1 - m 1) ^ ((1 : ℝ) / 2) ≤ 1 := by
      have h := Real.rpow_le_rpow (by linarith [hb1] : (0 : ℝ) ≤ 1 - m 1)
        (by linarith [h1nn] : 1 - m 1 ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [Real.one_rpow] at h
    have hr2 : (1 - m 2) ^ ((1 : ℝ) / 2) ≤ 1 := by
      have h := Real.rpow_le_rpow (by linarith [hb2] : (0 : ℝ) ≤ 1 - m 2)
        (by linarith [h2nn] : 1 - m 2 ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [Real.one_rpow] at h
    have e1 : (![1, 0, 0] : Fin 3 → ℝ) (1 : Fin 3) = (0 : ℝ) := by norm_num
    have e2 : (![1, 0, 0] : Fin 3 → ℝ) (2 : Fin 3) = (0 : ℝ) := by norm_num
    rw [hv m, hv ![1, 0, 0], e1, e2, sub_zero, Real.one_rpow]
    linarith [hr1, hr2]
  have hu : StrictConcaveOn ℝ (Set.Ici 0)
      (fun c : ℝ => c ^ ((1 : ℝ) / 2)) :=
    Real.strictConcaveOn_rpow (by norm_num) (by norm_num)
  have hmono : MonotoneOn (fun c : ℝ => c ^ ((1 : ℝ) / 2)) (Set.Ici 0) :=
    fun a ha b _hb hab => Real.rpow_le_rpow ha hab (by norm_num)
  intro k' hk' hopt'
  exact (plan_unique 0 1 1 (1 / 2) 1 2 _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hu hmono ![1, 0, 0] k'
    hk hk' hopt hopt').symm

/-- NEGATIVE for `plan_unique`, dropping the single named hypothesis
`hβ` (`0 < β`) in the same model `α = 0`, `A = 1`, `δ = 1`, `K0 = 1`,
`T = 2`, `u c = c ^ (1 / 2)`, but with `β = 0`. The value of a plan
`m` is then only its first term `(1 - m 1) ^ (1 / 2)`, so both
`![1, 0, 0]` and `![1, 0, 1]` are feasible and optimal, yet they are
different plans. Every other hypothesis of `plan_unique` holds,
including strict concavity and monotonicity of `u` as in
`plan_unique_witness`. -/
theorem plan_unique_NEGATIVE :
    ![1, 0, 0] ∈ feasible 0 1 1 1 2 ∧
    ![1, 0, 1] ∈ feasible 0 1 1 1 2 ∧
    (∀ m ∈ feasible 0 1 1 1 2,
      value 0 1 1 0 (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 m ≤
        value 0 1 1 0 (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 ![1, 0, 0]) ∧
    (∀ m ∈ feasible 0 1 1 1 2,
      value 0 1 1 0 (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 m ≤
        value 0 1 1 0 (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 ![1, 0, 1]) ∧
    ![1, 0, 0] ≠ ![1, 0, 1] := by
  have hfK : ∀ x : ℝ, fK 0 1 1 x = 1 := by
    intro x
    unfold fK
    rw [Real.rpow_zero]
    ring
  have hv : ∀ m : Fin 3 → ℝ,
      value 0 1 1 0 (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 m =
        (1 - m 1) ^ ((1 : ℝ) / 2) := by
    intro m
    unfold value
    rw [Fin.sum_univ_two]
    show (0 : ℝ) ^ ((0 : Fin 2) : ℕ) *
        (fun c : ℝ => c ^ ((1 : ℝ) / 2)) (fK 0 1 1 (m 0) - m 1) +
      (0 : ℝ) ^ ((1 : Fin 2) : ℕ) *
        (fun c : ℝ => c ^ ((1 : ℝ) / 2)) (fK 0 1 1 (m 1) - m 2) = _
    rw [hfK (m 0), hfK (m 1)]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
      zero_mul, add_zero]
  have hk : ![1, 0, 0] ∈ feasible 0 1 1 1 2 := by
    refine (mem_feasible 0 1 1 1 2 _).2 ⟨by norm_num, fun t => ?_⟩
    fin_cases t
    · norm_num [hfK]
    · norm_num [hfK]
  have hk' : ![1, 0, 1] ∈ feasible 0 1 1 1 2 := by
    refine (mem_feasible 0 1 1 1 2 _).2 ⟨by norm_num, fun t => ?_⟩
    fin_cases t
    · norm_num [hfK]
    · norm_num [hfK]
  have key : ∀ m ∈ feasible 0 1 1 1 2,
      value 0 1 1 0 (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 m ≤ 1 := by
    intro m hm
    obtain ⟨_hm0, hmt⟩ := (mem_feasible 0 1 1 1 2 m).1 hm
    have hb1 : m 1 ≤ fK 0 1 1 (m 0) := (hmt 0).2
    rw [hfK] at hb1
    have h1nn : 0 ≤ m 1 := (hmt 0).1
    have hr1 : (1 - m 1) ^ ((1 : ℝ) / 2) ≤ 1 := by
      have h := Real.rpow_le_rpow (by linarith [hb1] : (0 : ℝ) ≤ 1 - m 1)
        (by linarith [h1nn] : 1 - m 1 ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [Real.one_rpow] at h
    rw [hv m]
    exact hr1
  have hopt : ∀ m ∈ feasible 0 1 1 1 2,
      value 0 1 1 0 (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 m ≤
        value 0 1 1 0 (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 ![1, 0, 0] := by
    intro m hm
    have e1 : (![1, 0, 0] : Fin 3 → ℝ) (1 : Fin 3) = (0 : ℝ) := by norm_num
    rw [hv ![1, 0, 0], e1, sub_zero, Real.one_rpow]
    exact key m hm
  have hopt' : ∀ m ∈ feasible 0 1 1 1 2,
      value 0 1 1 0 (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 m ≤
        value 0 1 1 0 (fun c : ℝ => c ^ ((1 : ℝ) / 2)) 2 ![1, 0, 1] := by
    intro m hm
    have e1 : (![1, 0, 1] : Fin 3 → ℝ) (1 : Fin 3) = (0 : ℝ) := by norm_num
    rw [hv ![1, 0, 1], e1, sub_zero, Real.one_rpow]
    exact key m hm
  refine ⟨hk, hk', hopt, hopt', fun h => ?_⟩
  have h2 := congrFun h 2
  norm_num at h2

end RamseyUnique

#print axioms RamseyUnique.fK_mid
#print axioms RamseyUnique.feasible_nonneg
#print axioms RamseyUnique.midpoint_feasible
#print axioms RamseyUnique.mid_cons_ge
#print axioms RamseyUnique.cons_unique
#print axioms RamseyUnique.plan_unique
#print axioms RamseyUnique.plan_unique_witness
#print axioms RamseyUnique.plan_unique_NEGATIVE
