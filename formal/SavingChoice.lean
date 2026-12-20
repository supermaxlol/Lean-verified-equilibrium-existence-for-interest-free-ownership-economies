import OverlapUniqueness

/-! Stage 493: the saving rate is a household choice.

A household with resources `y > 0` consumes `c > 0` now and buys units `v ≥ 0` at prices `q`, with
`c + q·v ≤ y`. It values `log c + γ Σ_s π_s log W_s(v)`, where `γ > 0` weights the wealth it carries
into the next period.

(i) `joint_optimal`: consuming `y/(1+γ)` and holding a `Kelly` portfolio of size `γ y/(1+γ)` is
    optimal among all affordable plans, whatever the prices and payoffs.
(ii) `joint_unique`: every affordable plan that does as well has the same consumption and the same
     wealth in every state.

So the saving rate `γ/(1+γ)` of stage 491 is derived from preferences when wealth carried forward is
what the household values. The household does not foresee later transfers: with wealth valued
through future pooling or founders' surplus, the saving rate would not be constant. -/
noncomputable section
open scoped BigOperators

namespace SavingChoice
open OverlapUniqueness

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- Value of consuming `c` and carrying the portfolio `v`. -/
def U (γ : ℝ) (π : Sx → ℝ) (R : Sx → J → ℝ) (c : ℝ) (v : J → ℝ) : ℝ :=
  Real.log c + γ * EU π R v

/-- The gap to the candidate plan, split into nonnegative terms. -/
theorem gap {γ y c : ℝ} (hγ : 0 < γ) (hy : 0 < y) {π : Sx → ℝ} {R : Sx → J → ℝ}
    {q u v : J → ℝ} (hk : Kelly π R (γ * y / (1 + γ)) q u)
    (hπ1 : ∑ s, π s = 1) (hc : 0 < c)
    (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) (hb : c + ∑ j, q j * v j ≤ y) :
    (c / (y / (1 + γ)) - 1 - Real.log (c / (y / (1 + γ))))
      + γ * ∑ s, π s * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s))
      ≤ U γ π R (y / (1 + γ)) u - U γ π R c v := by
  have hg : 0 < 1 + γ := by linarith
  have hS : 0 < γ * y / (1 + γ) := div_pos (mul_pos hγ hy) hg
  have hcs : 0 < y / (1 + γ) := div_pos hy hg
  have h1 := spend_bound hk hS hv
  have hE : ∑ s, π s * Real.log (W R v s / W R u s) = EU π R v - EU π R u := by
    unfold EU
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.log_div (hWv s).ne' (hk.wpos s).ne', mul_sub]
  have hsum : ∑ s, π s * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s))
      = ∑ s, π s * (W R v s / W R u s) - 1 - (EU π R v - EU π R u) := by
    rw [← hE]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hπ1]
  have hbud : c / (y / (1 + γ)) + γ * ((∑ j, q j * v j) / (γ * y / (1 + γ))) ≤ 1 + γ := by
    have e : c / (y / (1 + γ)) + γ * ((∑ j, q j * v j) / (γ * y / (1 + γ)))
        = (1 + γ) * ((c + ∑ j, q j * v j) / y) := by
      field_simp
    rw [e]
    have : (c + ∑ j, q j * v j) / y ≤ 1 := (div_le_one hy).2 hb
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hγ.le
  rw [hsum, Real.log_div hc.ne' hcs.ne']
  unfold U
  nlinarith

theorem log_gap {x : ℝ} (hx : 0 < x) : 0 ≤ x - 1 - Real.log x := by
  linarith [Real.log_le_sub_one_of_pos hx]

/-- (i) The candidate plan is optimal. -/
theorem joint_optimal {γ y c : ℝ} (hγ : 0 < γ) (hy : 0 < y) {π : Sx → ℝ} {R : Sx → J → ℝ}
    {q u v : J → ℝ} (hk : Kelly π R (γ * y / (1 + γ)) q u) (hπ : ∀ s, 0 ≤ π s)
    (hπ1 : ∑ s, π s = 1) (hc : 0 < c)
    (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) (hb : c + ∑ j, q j * v j ≤ y) :
    U γ π R c v ≤ U γ π R (y / (1 + γ)) u := by
  have h := gap hγ hy hk hπ1 hc hv hWv hb
  have h1 : 0 ≤ c / (y / (1 + γ)) - 1 - Real.log (c / (y / (1 + γ))) :=
    log_gap (div_pos hc (div_pos hy (by linarith)))
  have h2 : 0 ≤ ∑ s, π s * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s)) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hπ s) (log_gap (div_pos (hWv s) (hk.wpos s)))
  linarith [mul_nonneg hγ.le h2]

/-- The candidate plan is affordable. -/
theorem joint_affordable {γ y : ℝ} (hγ : 0 < γ) {π : Sx → ℝ} {R : Sx → J → ℝ}
    {q u : J → ℝ} (hk : Kelly π R (γ * y / (1 + γ)) q u) :
    y / (1 + γ) + ∑ j, q j * u j = y := by
  have hg : 1 + γ ≠ 0 := by linarith
  rw [hk.budget]; field_simp

theorem eq_one_of_log_gap {x : ℝ} (hx : 0 < x) (h : x - 1 - Real.log x = 0) : x = 1 := by
  by_contra hne
  linarith [Real.log_lt_sub_one_of_pos hx hne]

/-- (ii) Any plan that does as well has the same consumption and state wealth. -/
theorem joint_unique {γ y c : ℝ} (hγ : 0 < γ) (hy : 0 < y) {π : Sx → ℝ} {R : Sx → J → ℝ}
    {q u v : J → ℝ} (hk : Kelly π R (γ * y / (1 + γ)) q u) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) (hc : 0 < c)
    (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) (hb : c + ∑ j, q j * v j ≤ y)
    (hge : U γ π R (y / (1 + γ)) u ≤ U γ π R c v) :
    c = y / (1 + γ) ∧ ∀ s, W R v s = W R u s := by
  have h := gap hγ hy hk hπ1 hc hv hWv hb
  have hcs : 0 < y / (1 + γ) := div_pos hy (by linarith)
  have h1 : 0 ≤ c / (y / (1 + γ)) - 1 - Real.log (c / (y / (1 + γ))) := log_gap (div_pos hc hcs)
  have ht : ∀ s ∈ Finset.univ,
      0 ≤ π s * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s)) := fun s _ =>
    mul_nonneg (hπ s).le (log_gap (div_pos (hWv s) (hk.wpos s)))
  have h2 := Finset.sum_nonneg ht
  have h3 := mul_nonneg hγ.le h2
  constructor
  · have := eq_one_of_log_gap (div_pos hc hcs) (by linarith)
    rwa [div_eq_one_iff_eq hcs.ne'] at this
  · intro s
    have hz : ∑ s, π s * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s)) = 0 := by
      have : γ * ∑ s, π s * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s)) = 0 := by
        linarith
      exact (mul_eq_zero.1 this).resolve_left hγ.ne'
    have hs := (Finset.sum_eq_zero_iff_of_nonneg ht).1 hz s (Finset.mem_univ s)
    have := eq_one_of_log_gap (div_pos (hWv s) (hk.wpos s))
      ((mul_eq_zero.1 hs).resolve_left (hπ s).ne')
    rwa [div_eq_one_iff_eq (hk.wpos s).ne'] at this


/-- Witness for `joint_optimal`: one state, one issue paying `1`, beliefs
`![1]`, `γ = 1`, resources `y = 2`, price and candidate holding `![1]`
(a `Kelly` portfolio of size `1 * 2 / (1 + 1) = 1`, checked directly),
alternative consumption `1 / 2` with holding `![1]`. Every hypothesis is
checked and `joint_optimal` is applied. -/
theorem joint_optimal_witness :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      Kelly (![1] : Fin 1 → ℝ) (![![1]] : Fin 1 → Fin 1 → ℝ)
        (1 * 2 / (1 + 1)) (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) ∧
      (∀ s, 0 ≤ (![1] : Fin 1 → ℝ) s) ∧
      (∑ s, (![1] : Fin 1 → ℝ) s = 1) ∧ (0 : ℝ) < 1 / 2 ∧
      (∀ j, 0 ≤ (![1] : Fin 1 → ℝ) j) ∧
      (∀ s, 0 < W (![![1]] : Fin 1 → Fin 1 → ℝ) (![1] : Fin 1 → ℝ) s) ∧
      (1 / 2 + ∑ j, (![1] : Fin 1 → ℝ) j * (![1] : Fin 1 → ℝ) j ≤ 2) ∧
      U 1 (![1] : Fin 1 → ℝ) (![![1]] : Fin 1 → Fin 1 → ℝ) (1 / 2)
          (![1] : Fin 1 → ℝ)
        ≤ U 1 (![1] : Fin 1 → ℝ) (![![1]] : Fin 1 → Fin 1 → ℝ)
          (2 / (1 + 1)) (![1] : Fin 1 → ℝ) := by
  have hk : Kelly (![1] : Fin 1 → ℝ) (![![1]] : Fin 1 → Fin 1 → ℝ)
      (1 * 2 / (1 + 1)) (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) :=
    ⟨fun j => by fin_cases j <;> norm_num,
      by norm_num [Fin.sum_univ_one],
      fun s => by fin_cases s <;> norm_num [W, Fin.sum_univ_one],
      fun j => by fin_cases j <;> norm_num [resv, W, Fin.sum_univ_one],
      fun j _ => by fin_cases j <;> norm_num [resv, W, Fin.sum_univ_one]⟩
  exact ⟨by norm_num, by norm_num, hk,
    fun s => by fin_cases s <;> norm_num,
    by norm_num [Fin.sum_univ_one], by norm_num,
    fun j => by fin_cases j <;> norm_num,
    fun s => by fin_cases s <;> norm_num [W, Fin.sum_univ_one],
    by norm_num [Fin.sum_univ_one],
    joint_optimal (γ := 1) (y := 2) (c := 1 / 2)
      (π := (![1] : Fin 1 → ℝ)) (R := (![![1]] : Fin 1 → Fin 1 → ℝ))
      (q := (![1] : Fin 1 → ℝ)) (u := (![1] : Fin 1 → ℝ))
      (v := (![1] : Fin 1 → ℝ)) (by norm_num) (by norm_num) hk
      (fun s => by fin_cases s <;> norm_num)
      (by norm_num [Fin.sum_univ_one]) (by norm_num)
      (fun j => by fin_cases j <;> norm_num)
      (fun s => by fin_cases s <;> norm_num [W, Fin.sum_univ_one])
      (by norm_num [Fin.sum_univ_one])⟩

/-- NEGATIVE for `joint_optimal`: same one-state, one-issue model, `γ = 1`,
`y = 2` and the same checked `Kelly` candidate, but the named hypothesis
`hb` (the budget `c + q·v ≤ y`) is dropped at `c = 2`, `v = ![1]`, so
`2 + 1 ≤ 2` fails while every other hypothesis still holds. Then
`U = log 2 > 0 = U` at the candidate, so the optimality conclusion fails. -/
theorem joint_optimal_NEGATIVE :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      Kelly (![1] : Fin 1 → ℝ) (![![1]] : Fin 1 → Fin 1 → ℝ)
        (1 * 2 / (1 + 1)) (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) ∧
      (∀ s, 0 ≤ (![1] : Fin 1 → ℝ) s) ∧
      (∑ s, (![1] : Fin 1 → ℝ) s = 1) ∧ (0 : ℝ) < 2 ∧
      (∀ j, 0 ≤ (![1] : Fin 1 → ℝ) j) ∧
      (∀ s, 0 < W (![![1]] : Fin 1 → Fin 1 → ℝ) (![1] : Fin 1 → ℝ) s) ∧
      ¬ (2 + ∑ j, (![1] : Fin 1 → ℝ) j * (![1] : Fin 1 → ℝ) j ≤ 2) ∧
      ¬ U 1 (![1] : Fin 1 → ℝ) (![![1]] : Fin 1 → Fin 1 → ℝ) 2
          (![1] : Fin 1 → ℝ)
        ≤ U 1 (![1] : Fin 1 → ℝ) (![![1]] : Fin 1 → Fin 1 → ℝ)
          (2 / (1 + 1)) (![1] : Fin 1 → ℝ) := by
  have hk : Kelly (![1] : Fin 1 → ℝ) (![![1]] : Fin 1 → Fin 1 → ℝ)
      (1 * 2 / (1 + 1)) (![1] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) :=
    ⟨fun j => by fin_cases j <;> norm_num,
      by norm_num [Fin.sum_univ_one],
      fun s => by fin_cases s <;> norm_num [W, Fin.sum_univ_one],
      fun j => by fin_cases j <;> norm_num [resv, W, Fin.sum_univ_one],
      fun j _ => by fin_cases j <;> norm_num [resv, W, Fin.sum_univ_one]⟩
  refine ⟨by norm_num, by norm_num, hk,
    fun s => by fin_cases s <;> norm_num,
    by norm_num [Fin.sum_univ_one], by norm_num,
    fun j => by fin_cases j <;> norm_num,
    fun s => by fin_cases s <;> norm_num [W, Fin.sum_univ_one],
    by norm_num [Fin.sum_univ_one], fun h => ?_⟩
  have h2 : U 1 (![1] : Fin 1 → ℝ) (![![1]] : Fin 1 → Fin 1 → ℝ) 2
      (![1] : Fin 1 → ℝ) = Real.log 2 := by
    simp [U, EU, W, Fin.sum_univ_one]
  have h1 : U 1 (![1] : Fin 1 → ℝ) (![![1]] : Fin 1 → Fin 1 → ℝ)
      (2 / (1 + 1)) (![1] : Fin 1 → ℝ) = 0 := by
    simp [U, EU, W, Fin.sum_univ_one]
  rw [h2, h1] at h
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith

end SavingChoice

end

#print axioms SavingChoice.joint_optimal
#print axioms SavingChoice.joint_affordable
#print axioms SavingChoice.joint_unique
#print axioms SavingChoice.joint_optimal_witness
#print axioms SavingChoice.joint_optimal_NEGATIVE
