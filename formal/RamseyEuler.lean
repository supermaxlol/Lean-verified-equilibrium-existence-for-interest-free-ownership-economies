/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RamseyFinite

/-!
# The Euler equation is necessary at an interior date of a finite-horizon optimum (Stage 997)

**Status: PROVED.**

Setting of Stage 995: resources `f(K) = A K^α + (1-δ)K`, plans `k_0, ..., k_T` from `K_0`
with `0 ≤ k_{t+1} ≤ f(k_t)`, consumption `c_t = f(k_t) - k_{t+1}`, and value
`Σ_{t<T} β^t u(c_t)`. Take two consecutive dates `s` and `s' = s + 1` below the horizon. The
capital stock `k_{s+1}` appears in two terms of the value only: it lowers `c_s` and raises
`c_{s+1}` through `f(k_{s+1})`.

* `fK_hasDerivAt`: for `K > 0` the slope of `f` at `K` is the gross return
  `R(K) = 1 - δ + α A K^(α-1)` of Stage 979.
* `value_update`: replacing `k_{s+1}` by `x` changes the value only through the two terms at
  dates `s` and `s+1`.
* `update_feasible`: the replaced plan is feasible when `0 ≤ x ≤ f(k_s)` and
  `k_{s+2} ≤ f(x)`.
* `euler`: let a plan be optimal, with `0 < k_{s+1} < f(k_s)` and `k_{s+2} < f(k_{s+1})`. Let
  `u` have derivative `u'` at `c_s` and at `c_{s+1}`, and let `0 ≤ α` and `β > 0`. Then
  `u'(c_s) = β u'(c_{s+1}) R(k_{s+1})`.

The proof moves `k_{s+1}` alone. Near its optimal value the moved plan stays feasible, so the
value, seen as a function of `k_{s+1}`, has a local maximum there, and its derivative is zero.

**Not claimed here.** Any condition at a corner, where `k_{s+1} = 0`, `k_{s+1} = f(k_s)` or
`k_{s+2} = f(k_{s+1})`. At `K = 0` with `0 < α < 1` the slope of `f` is infinite, and
Mathlib's value of `0^(α-1)` does not represent it, so no one-sided inequality is stated. Any
condition on the last date, which Stage 995 settles by `terminal_zero`. Any claim that the
Euler equation with these conditions is sufficient for optimality in the finite-horizon
problem.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace RamseyEuler
open ModifiedGoldenRule DepreciationGolden RamseyConcave RamseyFinite

/-- The two terms of the value that depend on `k_{s+1}`, as a function of its value `x`. -/
def pair (α A δ β : ℝ) (u : ℝ → ℝ) (T : ℕ) (k : Fin (T + 1) → ℝ) (s s' : Fin T) (x : ℝ) :
    ℝ :=
  β ^ (s : ℕ) * u (fK α A δ (k s.castSucc) - x) + β ^ (s' : ℕ) * u (fK α A δ x - k s'.succ)

theorem fK_hasDerivAt (α A δ K : ℝ) (hK : 0 < K) :
    HasDerivAt (fK α A δ) (rgross α A δ K) K := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ α) (α * K ^ (α - 1)) K :=
    Real.hasDerivAt_rpow_const (Or.inl hK.ne')
  have h2 : HasDerivAt (fun x : ℝ => A * x ^ α + (1 - δ) * x)
      (A * (α * K ^ (α - 1)) + (1 - δ) * 1) K :=
    (h1.const_mul A).add ((hasDerivAt_id' K).const_mul (1 - δ))
  have e : A * (α * K ^ (α - 1)) + (1 - δ) * 1 = rgross α A δ K := by
    unfold rgross mpk
    ring
  rw [e] at h2
  exact h2

theorem value_update (α A δ β : ℝ) (u : ℝ → ℝ) (T : ℕ) (k : Fin (T + 1) → ℝ) (s s' : Fin T)
    (hss : s.succ = s'.castSucc) (x : ℝ) :
    value α A δ β u T (Function.update k s.succ x) =
      value α A δ β u T k - pair α A δ β u T k s s' (k s.succ) +
        pair α A δ β u T k s s' x := by
  have hval : (s' : ℕ) = (s : ℕ) + 1 := by
    have h1 := congrArg Fin.val hss
    simp only [Fin.val_succ, Fin.val_castSucc] at h1
    omega
  have hne : s ≠ s' := fun h => by
    have h1 := congrArg Fin.val h
    omega
  have hA1 : s.castSucc ≠ s.succ := fun h => by
    have h1 := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at h1
    omega
  have hA2 : s'.succ ≠ s.succ := fun h => by
    have h1 := congrArg Fin.val h
    simp only [Fin.val_succ] at h1
    omega
  have hsum : value α A δ β u T (Function.update k s.succ x) - value α A δ β u T k =
      (β ^ (s : ℕ) * u (fK α A δ (Function.update k s.succ x s.castSucc) -
          Function.update k s.succ x s.succ) -
        β ^ (s : ℕ) * u (fK α A δ (k s.castSucc) - k s.succ)) +
      (β ^ (s' : ℕ) * u (fK α A δ (Function.update k s.succ x s'.castSucc) -
          Function.update k s.succ x s'.succ) -
        β ^ (s' : ℕ) * u (fK α A δ (k s'.castSucc) - k s'.succ)) := by
    unfold value
    rw [← Finset.sum_sub_distrib]
    refine Fintype.sum_eq_add s s' hne fun t ht => ?_
    have hc : t.castSucc ≠ s.succ := fun h => by
      apply ht.2
      apply Fin.ext
      have h1 := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_castSucc] at h1
      omega
    have hs : t.succ ≠ s.succ := fun h => by
      apply ht.1
      apply Fin.ext
      have h1 := congrArg Fin.val h
      simp only [Fin.val_succ] at h1
      omega
    rw [Function.update_of_ne hc, Function.update_of_ne hs, sub_self]
  have hm1 : Function.update k s.succ x s.castSucc = k s.castSucc :=
    Function.update_of_ne hA1 x k
  have hm2 : Function.update k s.succ x s.succ = x := Function.update_self s.succ x k
  have hm3 : Function.update k s.succ x s'.castSucc = x := by
    rw [← hss]
    exact Function.update_self s.succ x k
  have hm4 : Function.update k s.succ x s'.succ = k s'.succ :=
    Function.update_of_ne hA2 x k
  rw [hm1, hm2, hm3, hm4, ← hss] at hsum
  unfold pair
  linarith

theorem update_feasible (α A δ K0 : ℝ) (T : ℕ) (k : Fin (T + 1) → ℝ)
    (hk : k ∈ feasible α A δ K0 T) (s s' : Fin T) (hss : s.succ = s'.castSucc) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ fK α A δ (k s.castSucc)) (hx2 : k s'.succ ≤ fK α A δ x) :
    Function.update k s.succ x ∈ feasible α A δ K0 T := by
  obtain ⟨hk0, hkt⟩ := (mem_feasible α A δ K0 T k).1 hk
  have hA1 : s.castSucc ≠ s.succ := fun h => by
    have h1 := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at h1
    omega
  have hval : (s' : ℕ) = (s : ℕ) + 1 := by
    have h1 := congrArg Fin.val hss
    simp only [Fin.val_succ, Fin.val_castSucc] at h1
    omega
  have hA2 : s'.succ ≠ s.succ := fun h => by
    have h1 := congrArg Fin.val h
    simp only [Fin.val_succ] at h1
    omega
  refine (mem_feasible α A δ K0 T _).2 ⟨?_, fun t => ?_⟩
  · rw [Function.update_of_ne (Fin.succ_ne_zero s).symm]
    exact hk0
  · by_cases h1 : t = s
    · rw [h1, Function.update_self, Function.update_of_ne hA1]
      exact ⟨hx0, hx1⟩
    · by_cases h2 : t = s'
      · rw [h2, ← hss, Function.update_self, Function.update_of_ne hA2]
        exact ⟨(hkt s').1, hx2⟩
      · have hc : t.castSucc ≠ s.succ := fun h => by
          apply h2
          apply Fin.ext
          have h3 := congrArg Fin.val h
          simp only [Fin.val_succ, Fin.val_castSucc] at h3
          omega
        have hs : t.succ ≠ s.succ := fun h => by
          apply h1
          apply Fin.ext
          have h3 := congrArg Fin.val h
          simp only [Fin.val_succ] at h3
          omega
        rw [Function.update_of_ne hc, Function.update_of_ne hs]
        exact hkt t

theorem euler (α A δ β K0 : ℝ) (T : ℕ) (u u' : ℝ → ℝ) (hα : 0 ≤ α) (hβ : 0 < β)
    (k : Fin (T + 1) → ℝ) (hk : k ∈ feasible α A δ K0 T)
    (hopt : ∀ k' ∈ feasible α A δ K0 T, value α A δ β u T k' ≤ value α A δ β u T k)
    (s s' : Fin T) (hss : s.succ = s'.castSucc) (hpos : 0 < k s.succ)
    (hlt : k s.succ < fK α A δ (k s.castSucc)) (hslack : k s'.succ < fK α A δ (k s.succ))
    (hu1 : HasDerivAt u (u' (fK α A δ (k s.castSucc) - k s.succ))
      (fK α A δ (k s.castSucc) - k s.succ))
    (hu2 : HasDerivAt u (u' (fK α A δ (k s'.castSucc) - k s'.succ))
      (fK α A δ (k s'.castSucc) - k s'.succ)) :
    u' (fK α A δ (k s.castSucc) - k s.succ) =
      β * u' (fK α A δ (k s'.castSucc) - k s'.succ) * rgross α A δ (k s'.castSucc) := by
  have hval : (s' : ℕ) = (s : ℕ) + 1 := by
    have h1 := congrArg Fin.val hss
    simp only [Fin.val_succ, Fin.val_castSucc] at h1
    omega
  rw [← hss] at hu2 ⊢
  have hcont := fK_continuous α A δ hα
  have hopen : IsOpen ({x : ℝ | 0 < x} ∩ ({x : ℝ | x < fK α A δ (k s.castSucc)} ∩
      {x : ℝ | k s'.succ < fK α A δ x})) :=
    (isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt continuous_id continuous_const).inter (isOpen_lt continuous_const hcont))
  have hmem : ({x : ℝ | 0 < x} ∩ ({x : ℝ | x < fK α A δ (k s.castSucc)} ∩
      {x : ℝ | k s'.succ < fK α A δ x})) ∈ 𝓝 (k s.succ) :=
    hopen.mem_nhds ⟨hpos, hlt, hslack⟩
  have hloc : IsLocalMax (fun x => value α A δ β u T k -
      pair α A δ β u T k s s' (k s.succ) + pair α A δ β u T k s s' x) (k s.succ) := by
    refine Filter.eventually_of_mem hmem fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := hx
    have hf := update_feasible α A δ K0 T k hk s s' hss x h1.le h2.le h3.le
    have hv := value_update α A δ β u T k s s' hss x
    have hle := hopt _ hf
    show value α A δ β u T k - pair α A δ β u T k s s' (k s.succ) +
        pair α A δ β u T k s s' x ≤ value α A δ β u T k -
          pair α A δ β u T k s s' (k s.succ) + pair α A δ β u T k s s' (k s.succ)
    linarith
  have hin1 : HasDerivAt (fun x : ℝ => fK α A δ (k s.castSucc) - x) (-1) (k s.succ) :=
    (hasDerivAt_id' (k s.succ)).const_sub _
  have hc1 : HasDerivAt (fun x : ℝ => u (fK α A δ (k s.castSucc) - x))
      (u' (fK α A δ (k s.castSucc) - k s.succ) * -1) (k s.succ) :=
    hu1.comp (k s.succ) hin1
  have hin2 : HasDerivAt (fun x : ℝ => fK α A δ x - k s'.succ) (rgross α A δ (k s.succ))
      (k s.succ) :=
    (fK_hasDerivAt α A δ (k s.succ) hpos).sub_const _
  have hc2 : HasDerivAt (fun x : ℝ => u (fK α A δ x - k s'.succ))
      (u' (fK α A δ (k s.succ) - k s'.succ) * rgross α A δ (k s.succ)) (k s.succ) :=
    hu2.comp (k s.succ) hin2
  have hd : HasDerivAt (fun x => value α A δ β u T k -
      pair α A δ β u T k s s' (k s.succ) + pair α A δ β u T k s s' x)
      (β ^ (s : ℕ) * (u' (fK α A δ (k s.castSucc) - k s.succ) * -1) +
        β ^ (s' : ℕ) * (u' (fK α A δ (k s.succ) - k s'.succ) * rgross α A δ (k s.succ)))
      (k s.succ) :=
    ((hc1.const_mul (β ^ (s : ℕ))).add (hc2.const_mul (β ^ (s' : ℕ)))).const_add _
  have h0 := hloc.hasDerivAt_eq_zero hd
  rw [hval] at h0
  have hb : β ^ (s : ℕ) ≠ 0 := (pow_pos hβ _).ne'
  have hfac : β ^ (s : ℕ) * (β * u' (fK α A δ (k s.succ) - k s'.succ) *
      rgross α A δ (k s.succ) - u' (fK α A δ (k s.castSucc) - k s.succ)) = 0 := by
    linear_combination h0
  rcases mul_eq_zero.1 hfac with h | h
  · exact absurd h hb
  · linarith

/-- Concrete witness for `euler`, applied by name at `α = 0`, `A = 1`,
`δ = 1 / 2`, `β = 2`, `K0 = 2`, horizon `T = 2`, utility `u = id` with
`u' = fun _ => 1`, plan `![2, 1, 0]` and dates `s = 0`, `s' = 1`.
Resources are `f(K) = 1 + K / 2`, so the value of a plan `m` from
`K0 = 2` is `4 - 2 * m 2` and `![2, 1, 0]` is optimal; it is interior
at date `1` since `0 < 1 < f(2) = 2` and `0 < f(1) = 3 / 2`. The Euler
equation `1 = 2 * 1 * R(1)` holds. -/
theorem euler_witness : (1 : ℝ) = 2 * 1 * rgross 0 1 (1 / 2) ((![2, 1, 0] : Fin 3 → ℝ) 1) := by
  have hfK : ∀ x : ℝ, fK 0 1 (1 / 2) x = 1 + x / 2 := by
    intro x
    unfold fK
    rw [Real.rpow_zero]
    ring
  have hv : ∀ m : Fin 3 → ℝ, value 0 1 (1 / 2) 2 id 2 m =
      (1 + m 0 / 2 - m 1) + 2 * (1 + m 1 / 2 - m 2) := by
    intro m
    unfold value
    rw [Fin.sum_univ_two]
    show (2 : ℝ) ^ ((0 : Fin 2) : ℕ) * id (fK 0 1 (1 / 2) (m 0) - m 1) +
        (2 : ℝ) ^ ((1 : Fin 2) : ℕ) * id (fK 0 1 (1 / 2) (m 1) - m 2) = _
    rw [hfK (m 0), hfK (m 1)]
    simp only [id_eq, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  have hk : ![2, 1, 0] ∈ feasible 0 1 (1 / 2) 2 2 := by
    refine (mem_feasible 0 1 (1 / 2) 2 2 _).2 ⟨by norm_num, fun t => ?_⟩
    fin_cases t
    · norm_num [hfK]
    · norm_num [hfK]
  have hopt : ∀ k' ∈ feasible 0 1 (1 / 2) 2 2,
      value 0 1 (1 / 2) 2 id 2 k' ≤ value 0 1 (1 / 2) 2 id 2 ![2, 1, 0] := by
    intro k' hk'
    obtain ⟨hk0, hkt⟩ := (mem_feasible 0 1 (1 / 2) 2 2 k').1 hk'
    have h2 : 0 ≤ k' 2 := (hkt 1).1
    have e0 : (![2, 1, 0] : Fin 3 → ℝ) (0 : Fin 3) = 2 := by norm_num
    have e1 : (![2, 1, 0] : Fin 3 → ℝ) (1 : Fin 3) = 1 := by norm_num
    have e2 : (![2, 1, 0] : Fin 3 → ℝ) (2 : Fin 3) = 0 := by norm_num
    rw [hv k', hv ![2, 1, 0], hk0, e0, e1, e2]
    linarith [h2]
  have hpos : 0 < (![2, 1, 0] : Fin 3 → ℝ) (0 : Fin 2).succ := by norm_num
  have hlt : ![2, 1, 0] (0 : Fin 2).succ <
      fK 0 1 (1 / 2) (![2, 1, 0] (0 : Fin 2).castSucc) := by norm_num [hfK]
  have hslack : ![2, 1, 0] (1 : Fin 2).succ <
      fK 0 1 (1 / 2) (![2, 1, 0] (0 : Fin 2).succ) := by norm_num [hfK]
  have hu1 : HasDerivAt id
      ((fun _ : ℝ => 1) (fK 0 1 (1 / 2) (![2, 1, 0] (0 : Fin 2).castSucc) -
        ![2, 1, 0] (0 : Fin 2).succ))
      (fK 0 1 (1 / 2) (![2, 1, 0] (0 : Fin 2).castSucc) -
        ![2, 1, 0] (0 : Fin 2).succ) :=
    hasDerivAt_id' _
  have hu2 : HasDerivAt id
      ((fun _ : ℝ => 1) (fK 0 1 (1 / 2) (![2, 1, 0] (1 : Fin 2).castSucc) -
        ![2, 1, 0] (1 : Fin 2).succ))
      (fK 0 1 (1 / 2) (![2, 1, 0] (1 : Fin 2).castSucc) -
        ![2, 1, 0] (1 : Fin 2).succ) :=
    hasDerivAt_id' _
  exact euler 0 1 (1 / 2) 2 2 2 id (fun _ : ℝ => 1) (by norm_num)
    (by norm_num) ![2, 1, 0] hk hopt 0 1 rfl hpos hlt hslack hu1 hu2

/-- NEGATIVE for `euler`, dropping the single named hypothesis `hlt`
(`k_{s+1} < f(k_s)`, interiority at the earlier date) in the same
production and utility model `α = 0`, `A = 1`, `δ = 1 / 2`, `K0 = 2`,
`T = 2`, `u = id`, `u' = fun _ => 1`, `s = 0`, `s' = 1`, but with
`β = 4` and the corner plan `![2, 2, 0]`. That plan is feasible and
optimal, since the value of a plan `m` from `K0 = 2` is
`6 + m 1 - 4 * m 2` with `m 1 ≤ f(2) = 2` and `m 2 ≥ 0`; it satisfies
`hpos` and `hslack`, and `α ≥ 0`, `β > 0` and both derivative
hypotheses hold as in `euler_witness`. But `hlt` fails, since
`k_1 = 2 = f(k_0)`, and the Euler conclusion fails:
`1 ≠ 4 * 1 * R(2) = 2`. -/
theorem euler_NEGATIVE :
    ![2, 2, 0] ∈ feasible 0 1 (1 / 2) 2 2 ∧
    (∀ k' ∈ feasible 0 1 (1 / 2) 2 2,
      value 0 1 (1 / 2) 4 id 2 k' ≤ value 0 1 (1 / 2) 4 id 2 ![2, 2, 0]) ∧
    0 < (![2, 2, 0] : Fin 3 → ℝ) (0 : Fin 2).succ ∧
    ![2, 2, 0] (1 : Fin 2).succ <
      fK 0 1 (1 / 2) (![2, 2, 0] (0 : Fin 2).succ) ∧
    ¬ ![2, 2, 0] (0 : Fin 2).succ <
      fK 0 1 (1 / 2) (![2, 2, 0] (0 : Fin 2).castSucc) ∧
    ¬ ((1 : ℝ) = 4 * 1 * rgross 0 1 (1 / 2) ((![2, 2, 0] : Fin 3 → ℝ) 1)) := by
  have hfK : ∀ x : ℝ, fK 0 1 (1 / 2) x = 1 + x / 2 := by
    intro x
    unfold fK
    rw [Real.rpow_zero]
    ring
  have hv : ∀ m : Fin 3 → ℝ, value 0 1 (1 / 2) 4 id 2 m =
      (1 + m 0 / 2 - m 1) + 4 * (1 + m 1 / 2 - m 2) := by
    intro m
    unfold value
    rw [Fin.sum_univ_two]
    show (4 : ℝ) ^ ((0 : Fin 2) : ℕ) * id (fK 0 1 (1 / 2) (m 0) - m 1) +
        (4 : ℝ) ^ ((1 : Fin 2) : ℕ) * id (fK 0 1 (1 / 2) (m 1) - m 2) = _
    rw [hfK (m 0), hfK (m 1)]
    simp only [id_eq, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  have hk : ![2, 2, 0] ∈ feasible 0 1 (1 / 2) 2 2 := by
    refine (mem_feasible 0 1 (1 / 2) 2 2 _).2 ⟨by norm_num, fun t => ?_⟩
    fin_cases t
    · norm_num [hfK]
    · norm_num [hfK]
  have hopt : ∀ k' ∈ feasible 0 1 (1 / 2) 2 2,
      value 0 1 (1 / 2) 4 id 2 k' ≤ value 0 1 (1 / 2) 4 id 2 ![2, 2, 0] := by
    intro k' hk'
    obtain ⟨hk0, hkt⟩ := (mem_feasible 0 1 (1 / 2) 2 2 k').1 hk'
    have hb1 : k' 1 ≤ fK 0 1 (1 / 2) (k' 0) := (hkt 0).2
    rw [hk0, hfK] at hb1
    have h2 : 0 ≤ k' 2 := (hkt 1).1
    have e0 : (![2, 2, 0] : Fin 3 → ℝ) (0 : Fin 3) = 2 := by norm_num
    have e1 : (![2, 2, 0] : Fin 3 → ℝ) (1 : Fin 3) = 2 := by norm_num
    have e2 : (![2, 2, 0] : Fin 3 → ℝ) (2 : Fin 3) = 0 := by norm_num
    rw [hv k', hv ![2, 2, 0], hk0, e0, e1, e2]
    linarith [hb1, h2]
  have hrg : rgross 0 1 (1 / 2) ((![2, 2, 0] : Fin 3 → ℝ) 1) = 1 / 2 := by
    have e1 : (![2, 2, 0] : Fin 3 → ℝ) (1 : Fin 3) = 2 := by norm_num
    rw [e1]
    unfold rgross mpk
    norm_num
  refine ⟨hk, hopt, by norm_num, by norm_num [hfK], by norm_num [hfK], ?_⟩
  rw [hrg]
  norm_num

end RamseyEuler

#print axioms RamseyEuler.fK_hasDerivAt
#print axioms RamseyEuler.value_update
#print axioms RamseyEuler.update_feasible
#print axioms RamseyEuler.euler
#print axioms RamseyEuler.euler_witness
#print axioms RamseyEuler.euler_NEGATIVE
