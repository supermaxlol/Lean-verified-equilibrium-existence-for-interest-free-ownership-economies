import ForeseenSurplus

/-! Stage 785: uniqueness of the foreseen-surplus step WITHOUT the monotone ratio (ledger item 9).

Stages 656/665 prove the step of 654 unique when the lump-sum-to-return ratio `r(A) = c(A)/a(A)` does not fall as
the anticipated aggregate `A` rises. Under increasing returns to pooling `a` rises with `A`, so `r` can fall and
665 left uniqueness open. This stage settles the one-state (no idiosyncratic risk) case exactly.

(i)   `sav_opt`, `sav_mem`: with one state, 654's problem `log(y − x) + γ log(a x + c)` over `[0, y)` is solved by
      `sav = max 0 ((γ y − c/a)/(1 + γ))` (closed form; `f_eq_V` identifies it with 654's `V`).
(ii)  `savr_slope`: if the ratio falls at most at rate `k` (`r B − r A ≥ −k (B − A)`), saving rises at most at
      rate `k/(1 + γ)`.
(iii) `step_unique`: if `Σ_h k_h/(1 + γ_h) < 1`, the step is unique. The ratio may FALL (increasing returns),
      as long as it falls slowly enough. With `k_h = 0` this is 656/665.
(iv)  `continuum` (NEGATIVE): the bound is sharp. With one household, `γ = 1`, `y = 2`, `c = 1` and
      `a(A) = 1/(2 − 2A)` (strictly increasing returns, `a_strictMono`), EVERY `A ∈ (0, 1)` is a step. Here
      `k/(1 + γ) = 1` exactly.

Not claimed: the multi-state case with increasing returns (the slope bound on saving then needs a bound on how
the optimum moves with `a` and `c` state by state).

Status: PARTIAL. -/
noncomputable section
open Set Finset

namespace StepSlope

/-- One-state objective of 654. -/
def f (γ a c y x : ℝ) : ℝ := Real.log (y - x) + γ * Real.log (a * x + c)

theorem f_eq_V (γ a c y x : ℝ) :
    ForeseenSurplus.V γ (fun _ : Unit => (1 : ℝ)) (fun _ => a) (fun _ => c) y x = f γ a c y x := by
  simp [ForeseenSurplus.V, f]

/-- Saving as a function of the ratio `r = c/a`. -/
def savr (γ r y : ℝ) : ℝ := max 0 ((γ * y - r) / (1 + γ))

/-- The closed-form optimum. -/
def sav (γ a c y : ℝ) : ℝ := savr γ (c / a) y

theorem sav_mem {γ a c y : ℝ} (hγ : 0 ≤ γ) (ha : 0 < a) (hc : 0 < c) (hy : 0 < y) :
    sav γ a c y ∈ Ico (0 : ℝ) y := by
  have h1 : 0 < 1 + γ := by linarith
  have hr : 0 < c / a := div_pos hc ha
  refine ⟨le_max_left _ _, max_lt hy ?_⟩
  rw [div_lt_iff₀ h1]; nlinarith

/-- (i) The closed form is optimal. -/
theorem sav_opt {γ a c y : ℝ} (hγ : 0 ≤ γ) (ha : 0 < a) (hc : 0 < c) (hy : 0 < y) :
    ∀ x' ∈ Ico (0 : ℝ) y, f γ a c y x' ≤ f γ a c y (sav γ a c y) := by
  intro x' hx'
  have hm := sav_mem hγ ha hc hy
  set x := sav γ a c y with hxdef
  have hp : 0 < y - x := sub_pos.2 hm.2
  have hq : 0 < a * x + c := by nlinarith [hm.1]
  have hp' : 0 < y - x' := sub_pos.2 hx'.2
  have hq' : 0 < a * x' + c := by nlinarith [hx'.1]
  have h1 : Real.log (y - x') - Real.log (y - x) ≤ (y - x') / (y - x) - 1 := by
    rw [← Real.log_div hp'.ne' hp.ne']; exact Real.log_le_sub_one_of_pos (div_pos hp' hp)
  have h2 : Real.log (a * x' + c) - Real.log (a * x + c) ≤ (a * x' + c) / (a * x + c) - 1 := by
    rw [← Real.log_div hq'.ne' hq.ne']; exact Real.log_le_sub_one_of_pos (div_pos hq' hq)
  -- sign of the first-order term
  have hsign : (x' - x) * (γ * a * (y - x) - (a * x + c)) ≤ 0 := by
    have h1γ : 0 < 1 + γ := by linarith
    rcases le_total 0 ((γ * y - c / a) / (1 + γ)) with hz | hz
    · have hx : x = (γ * y - c / a) / (1 + γ) := by
        rw [hxdef]; unfold sav savr; exact max_eq_right hz
      have : γ * a * (y - x) - (a * x + c) = 0 := by
        rw [hx]; field_simp; ring
      rw [this, mul_zero]
    · have hx : x = 0 := by rw [hxdef]; unfold sav savr; exact max_eq_left hz
      have hneg : γ * y - c / a ≤ 0 := by
        have := (div_nonpos_iff.1 hz)
        rcases this with ⟨_, h⟩ | ⟨h, _⟩
        · linarith
        · exact h
      have : γ * a * y - c ≤ 0 := by
        have e : γ * a * y - c = a * (γ * y - c / a) := by field_simp
        rw [e]; exact mul_nonpos_of_nonneg_of_nonpos ha.le hneg
      rw [hx]; simp only [sub_zero, mul_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos hx'.1 this
  have hkey : (y - x') / (y - x) - 1 + γ * ((a * x' + c) / (a * x + c) - 1) ≤ 0 := by
    have e : ((y - x') / (y - x) - 1 + γ * ((a * x' + c) / (a * x + c) - 1)) * ((y - x) * (a * x + c))
        = (x' - x) * (γ * a * (y - x) - (a * x + c)) := by
      have n1 : y - x ≠ 0 := hp.ne'
      have n2 : a * x + c ≠ 0 := hq.ne'
      have d1 : (y - x') / (y - x) * (y - x) = y - x' := div_mul_cancel₀ _ n1
      have d2 : (a * x' + c) / (a * x + c) * (a * x + c) = a * x' + c := div_mul_cancel₀ _ n2
      linear_combination (a * x + c) * d1 + γ * (y - x) * d2
    by_contra hcon
    have := mul_pos (not_le.mp hcon) (mul_pos hp hq)
    linarith
  unfold f
  nlinarith [mul_le_mul_of_nonneg_left h2 hγ]

/-- (ii) A slowly falling ratio moves saving slowly. -/
theorem savr_slope {γ y k A B : ℝ} {r : ℝ → ℝ} (hγ : 0 ≤ γ) (hk : 0 ≤ k) (hAB : A ≤ B)
    (hr : r A - r B ≤ k * (B - A)) :
    savr γ (r B) y - savr γ (r A) y ≤ k / (1 + γ) * (B - A) := by
  have h1 : 0 < 1 + γ := by linarith
  have hd : 0 ≤ k / (1 + γ) * (B - A) := mul_nonneg (div_nonneg hk h1.le) (sub_nonneg.2 hAB)
  have hu : (γ * y - r B) / (1 + γ) ≤ (γ * y - r A) / (1 + γ) + k / (1 + γ) * (B - A) := by
    rw [div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right h1]; linarith
  unfold savr
  have : max 0 ((γ * y - r B) / (1 + γ)) ≤ max 0 ((γ * y - r A) / (1 + γ)) + k / (1 + γ) * (B - A) :=
    max_le (by linarith [le_max_left 0 ((γ * y - r A) / (1 + γ))])
      (hu.trans (by linarith [le_max_right 0 ((γ * y - r A) / (1 + γ))]))
  linarith

/-- A map that grows strictly slower than the identity has at most one fixed point. -/
theorem fixed_unique {F : ℝ → ℝ} (hF : ∀ A B, A < B → F B - F A < B - A) {A B : ℝ}
    (hA : F A = A) (hB : F B = B) : A = B := by
  rcases lt_trichotomy A B with h | h | h
  · have := hF A B h; linarith
  · exact h
  · have := hF B A h; linarith

/-- (iii) The step is unique when ratios fall slowly enough: `Σ k_h/(1+γ_h) < 1`. -/
theorem step_unique {Hh : Type*} [Fintype Hh] {γ y k : Hh → ℝ} {r : Hh → ℝ → ℝ}
    (hγ : ∀ h, 0 ≤ γ h) (hk : ∀ h, 0 ≤ k h) (hK : ∑ h, k h / (1 + γ h) < 1)
    (hr : ∀ h A B, A ≤ B → r h A - r h B ≤ k h * (B - A)) {A B : ℝ}
    (hA : ∑ h, savr (γ h) (r h A) (y h) = A) (hB : ∑ h, savr (γ h) (r h B) (y h) = B) : A = B := by
  refine fixed_unique (F := fun A => ∑ h, savr (γ h) (r h A) (y h)) (fun A B hAB => ?_) hA hB
  have hs : ∑ h, savr (γ h) (r h B) (y h) - ∑ h, savr (γ h) (r h A) (y h)
      ≤ ∑ h, k h / (1 + γ h) * (B - A) := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun h _ => savr_slope (hγ h) (hk h) hAB.le (hr h A B hAB.le)
  rw [← sum_mul] at hs
  have := mul_lt_mul_of_pos_right hK (sub_pos.2 hAB)
  show ∑ h, savr (γ h) (r h B) (y h) - ∑ h, savr (γ h) (r h A) (y h) < B - A
  linarith

/-- (iv) Increasing returns: `a(A) = 1/(2 − 2A)` rises strictly on `A < 1`. -/
theorem a_strictMono : StrictMonoOn (fun A : ℝ => 1 / (2 - 2 * A)) (Iio 1) := by
  intro A hA B hB hAB
  simp only [Set.mem_Iio] at hA hB
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- (iv) NEGATIVE: with these increasing returns every `A ∈ (0, 1)` is a step (a continuum of steps). -/
theorem continuum {A : ℝ} (hA : A ∈ Ioo (0 : ℝ) 1) : sav 1 (1 / (2 - 2 * A)) 1 2 = A := by
  have h2 : (2 - 2 * A) ≠ 0 := by linarith [hA.2]
  unfold sav savr
  rw [one_div_one_div]
  rw [show (1 * 2 - (2 - 2 * A)) / (1 + 1 : ℝ) = A by ring]
  exact max_eq_right hA.1.le

/-- (iv) ... and it is the household's optimum, so each such `A` is self-confirming. -/
theorem continuum_opt {A : ℝ} (hA : A ∈ Ioo (0 : ℝ) 1) :
    ∀ x' ∈ Ico (0 : ℝ) 2, f 1 (1 / (2 - 2 * A)) 1 2 x' ≤ f 1 (1 / (2 - 2 * A)) 1 2 A := by
  have ha : 0 < 1 / (2 - 2 * A) := one_div_pos.2 (by linarith [hA.2])
  have := sav_opt (γ := 1) (c := 1) (y := 2) zero_le_one ha one_pos two_pos
  rwa [continuum hA] at this

#print axioms StepSlope.f_eq_V
#print axioms StepSlope.sav_mem
#print axioms StepSlope.sav_opt
#print axioms StepSlope.savr_slope
#print axioms StepSlope.fixed_unique
#print axioms StepSlope.step_unique
#print axioms StepSlope.a_strictMono
#print axioms StepSlope.continuum
#print axioms StepSlope.continuum_opt

/-- Witness: one household (`Fin 1`) with `γ = 1`, `y = 2`, ratio
`r A = 1 - A / 2` falling at rate `k = 1 / 2`, so
`k / (1 + γ) = 1 / 4 < 1`. The aggregate `A = 2 / 3` is a step,
and `step_unique` applied by name gives that any two steps
coincide, showing its hypotheses are satisfiable with a falling
ratio. -/
theorem step_unique_witness :
    (∑ h : Fin 1, savr ((fun _ : Fin 1 => (1 : ℝ)) h)
        ((fun (_ : Fin 1) (A : ℝ) => (1 : ℝ) - A / 2) h (2 / 3 : ℝ)) ((fun _ : Fin 1 => (2 : ℝ)) h) = (2 / 3 : ℝ)) ∧
      ∀ (A B : ℝ), (∑ h : Fin 1, savr ((fun _ : Fin 1 => (1 : ℝ)) h)
        ((fun (_ : Fin 1) (A : ℝ) => (1 : ℝ) - A / 2) h A) ((fun _ : Fin 1 => (2 : ℝ)) h) = A) →
        (∑ h : Fin 1, savr ((fun _ : Fin 1 => (1 : ℝ)) h)
        ((fun (_ : Fin 1) (A : ℝ) => (1 : ℝ) - A / 2) h B) ((fun _ : Fin 1 => (2 : ℝ)) h) = B) → A = B := by
  refine ⟨by norm_num [savr, Fin.sum_univ_one], ?_⟩
  intro A B hA hB
  refine step_unique (γ := fun _ : Fin 1 => (1 : ℝ))
    (y := fun _ : Fin 1 => (2 : ℝ)) (k := fun _ : Fin 1 => (1 / 2 : ℝ))
    (r := fun (_ : Fin 1) (A : ℝ) => (1 : ℝ) - A / 2)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_one]) ?_ hA hB
  intro h A B hAB
  show (1 - A / 2 : ℝ) - (1 - B / 2) ≤ (1 / 2 : ℝ) * (B - A)
  linarith

/-- NEGATIVE: the same one household with `γ = 1` and `y = 2`, but
ratio `r A = 2 - 2 * A` falling at rate `k = 2` (so `hγ`, `hk`
and `hr` of `step_unique` are retained), dropping the named
hypothesis `hK : ∑ h, k h / (1 + γ h) < 1`: here
`k / (1 + γ) = 1`. Both `A = 1 / 4` and `A = 1 / 2` are steps,
so the uniqueness conclusion of `step_unique` fails. This is the
boundary case of the existing `continuum` NEGATIVE, stated for
`step_unique` itself. -/
theorem step_unique_without_slope_bound_NEGATIVE :
    (∀ (h : Fin 1), (0 : ℝ) ≤ (fun _ : Fin 1 => (1 : ℝ)) h) ∧
      (∀ (h : Fin 1), (0 : ℝ) ≤ (fun _ : Fin 1 => (2 : ℝ)) h) ∧
      (∀ (h : Fin 1) (A B : ℝ), A ≤ B →
        (fun (_ : Fin 1) (A : ℝ) => (2 : ℝ) - 2 * A) h A - (fun (_ : Fin 1) (A : ℝ) => (2 : ℝ) - 2 * A) h B ≤
          (fun _ : Fin 1 => (2 : ℝ)) h * (B - A)) ∧
      ¬ (∑ h : Fin 1, (fun _ : Fin 1 => (2 : ℝ)) h /
          (1 + (fun _ : Fin 1 => (1 : ℝ)) h) < 1) ∧
      ¬ (∀ (A B : ℝ), (∑ h : Fin 1, savr ((fun _ : Fin 1 => (1 : ℝ)) h)
        ((fun (_ : Fin 1) (A : ℝ) => (2 : ℝ) - 2 * A) h A) ((fun _ : Fin 1 => (2 : ℝ)) h) = A) →
        (∑ h : Fin 1, savr ((fun _ : Fin 1 => (1 : ℝ)) h)
        ((fun (_ : Fin 1) (A : ℝ) => (2 : ℝ) - 2 * A) h B) ((fun _ : Fin 1 => (2 : ℝ)) h) = B) → A = B) := by
  refine ⟨fun _ => by norm_num, fun _ => by norm_num, ?_,
    by norm_num [Fin.sum_univ_one], ?_⟩
  · intro h A B hAB
    show (2 - 2 * A : ℝ) - (2 - 2 * B) ≤ (2 : ℝ) * (B - A)
    linarith
  · intro huniq
    have h1 : (∑ h : Fin 1, savr ((fun _ : Fin 1 => (1 : ℝ)) h)
        ((fun (_ : Fin 1) (A : ℝ) => (2 : ℝ) - 2 * A) h (1 / 4 : ℝ)) ((fun _ : Fin 1 => (2 : ℝ)) h) = (1 / 4 : ℝ)) := by
      norm_num [savr, Fin.sum_univ_one]
    have h2 : (∑ h : Fin 1, savr ((fun _ : Fin 1 => (1 : ℝ)) h)
        ((fun (_ : Fin 1) (A : ℝ) => (2 : ℝ) - 2 * A) h (1 / 2 : ℝ)) ((fun _ : Fin 1 => (2 : ℝ)) h) = (1 / 2 : ℝ)) := by
      norm_num [savr, Fin.sum_univ_one]
    have hEq := huniq (1 / 4 : ℝ) (1 / 2 : ℝ) h1 h2
    norm_num at hEq

#print axioms StepSlope.step_unique_witness
#print axioms StepSlope.step_unique_without_slope_bound_NEGATIVE

end StepSlope

end
