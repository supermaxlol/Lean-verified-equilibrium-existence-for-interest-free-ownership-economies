import ForeseenSurplus

/-! Stage 655: the stage 654 step has POSITIVE aggregate saving (654 left `A > 0` open).

(i)   `V_deriv`: the one-period-ahead value has derivative `−1/(y − x) + γ Σ π t · a t /(a t x + c t)`.
(ii)  `opt_pos`: if the marginal value of saving at zero is positive,
      `1/y < γ Σ π t · a t / c t`, every optimal saving is strictly positive (a maximiser at `0` would have a
      nonpositive right derivative).
(iii) `cycle_pos`: if some household's saving is positive when the anticipated aggregate is `0` (by (ii), when its
      marginal value of saving at zero is positive there), the stage 654 fixed point has `A > 0`, so it is a
      `Good` state of stage 510.

Condition (ii) at `A = 0`: next period's lump sum `c t` is then only the surplus share `ς h · surplus`, so it says the
household's foreseen surplus is small relative to `γ · y ·` its expected return; it always holds when foreseen
surplus is small (as `c → 0` the right side diverges).
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open Set Finset Filter Topology

namespace SurplusPositive
open ForeseenSurplus

variable {T : Type*} [Fintype T]

/-- (i) The derivative of the value. -/
theorem V_deriv {γ : ℝ} {π a c : T → ℝ} {y x : ℝ} (hx : x < y) (hpos : ∀ t, 0 < a t * x + c t) :
    HasDerivAt (V γ π a c y) (-1 / (y - x) + γ * ∑ t, π t * (a t / (a t * x + c t))) x := by
  unfold V
  have h1 : HasDerivAt (fun x => Real.log (y - x)) (-1 / (y - x)) x := by
    have := ((hasDerivAt_id x).const_sub y).log (sub_ne_zero.2 hx.ne')
    simpa [div_eq_mul_inv, neg_div] using this
  have h2 : HasDerivAt (fun x => ∑ t, π t * Real.log (a t * x + c t))
      (∑ t, π t * (a t / (a t * x + c t))) x := by
    refine HasDerivAt.fun_sum fun t _ => ?_
    have := (((hasDerivAt_id x).const_mul (a t)).add_const (c t)).log (hpos t).ne'
    simpa [mul_one] using this.const_mul (π t)
  exact h1.add (h2.const_mul γ)

/-- (ii) A positive marginal value at zero forces positive saving. -/
theorem opt_pos {γ : ℝ} {π a c : T → ℝ} (_ha : ∀ t, 0 < a t) (hc : ∀ t, 0 < c t) {y : ℝ} (hy : 0 < y)
    (hmarg : 1 / y < γ * ∑ t, π t * (a t / c t)) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) y)
    (hmax : ∀ x' ∈ Ico (0 : ℝ) y, V γ π a c y x' ≤ V γ π a c y x) : 0 < x := by
  rcases hx.1.lt_or_eq with h | h
  · exact h
  subst h
  have hd := V_deriv (γ := γ) (π := π) (a := a) (c := c) hy (fun t => by simpa using hc t)
  have hD : 0 < -1 / (y - 0) + γ * ∑ t, π t * (a t / (a t * 0 + c t)) := by
    simp only [sub_zero, mul_zero, zero_add]; rw [neg_div]; linarith
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1 hd.hasDerivWithinAt
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < slope (V γ π a c y) 0 z ∧ z ∈ Ioo 0 y :=
    (hsl.eventually (lt_mem_nhds hD)).and (Ioo_mem_nhdsGT hy)
  obtain ⟨z, hz, hzI⟩ := hev.exists
  have hle := hmax z ⟨hzI.1.le, hzI.2⟩
  rw [slope_def_field, sub_zero] at hz
  have : 0 < V γ π a c y z - V γ π a c y 0 := by
    have := (div_pos_iff.1 hz)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd h2 (not_lt.2 hzI.1.le)
  linarith

/-- (iii) The fixed point of stage 654 has positive aggregate saving. -/
theorem cycle_pos {Hh : Type*} [Fintype Hh] {σ : Hh → ℝ → ℝ} {Y : ℝ} (hY : 0 ≤ Y)
    (hσ : ∀ h, ContinuousOn (σ h) (Icc 0 Y)) (hσ0 : ∀ h, ∀ A ∈ Icc (0 : ℝ) Y, 0 ≤ σ h A)
    (hσY : ∀ A ∈ Icc (0 : ℝ) Y, ∑ h, σ h A ≤ Y) {h₀ : Hh} (hp : 0 < σ h₀ 0) :
    ∃ A ∈ Icc (0 : ℝ) Y, 0 < A ∧ ∑ h, σ h A = A := by
  obtain ⟨A, hA, hfix⟩ := cycle_fixed hY hσ hσ0 hσY
  refine ⟨A, hA, ?_, hfix⟩
  rcases hA.1.lt_or_eq with h | h
  · exact h
  · subst h
    have : σ h₀ 0 ≤ ∑ h, σ h 0 :=
      single_le_sum (f := fun h => σ h 0) (fun h _ => hσ0 h 0 ⟨le_rfl, hY⟩) (mem_univ h₀)
    linarith

/-! ## Concrete witness and NEGATIVE for `cycle_pos`

One household (`Fin 1`), income bound `Y = 1`, constant saving rule
`σ = fun _ _ => 1 / 2`, positive at anticipated aggregate `0`. The
NEGATIVE lowers the constant saving to `0` and drops the named
hypothesis `hp` (some household saves a positive amount at `0`);
`hY`, `hσ`, `hσ0` and `hσY` are retained, but the only fixed point
is `A = 0`, so no positive fixed point exists. -/

/-- Non-vacuity witness. Every hypothesis of `cycle_pos` holds for
the constant saving rule above, and the headline is applied by name. -/
theorem cycle_pos_witness :
    ∃ A ∈ Icc (0 : ℝ) 1, 0 < A ∧ ∑ h : Fin 1, (fun _ _ => (1 / 2 : ℝ)) h A = A :=
  cycle_pos (Hh := Fin 1) (σ := fun _ _ => 1 / 2) (Y := 1) (by norm_num)
    (fun _ => continuousOn_const) (fun _ _ _ => by norm_num)
    (fun _ _ => by
      rw [Fin.sum_univ_one]
      norm_num)
    (h₀ := 0) (by norm_num)

/-- NEGATIVE. The same constant saving rule lowered to `0`: `hY`,
`hσ`, `hσ0` and `hσY` are retained, but the named hypothesis `hp` of
`cycle_pos` is dropped, and the conclusion fails. -/
theorem cycle_pos_hp_drop_NEGATIVE :
    (0 : ℝ) ≤ 1 ∧
    (∀ h : Fin 1, ContinuousOn ((fun _ _ => (0 : ℝ)) h) (Icc 0 1)) ∧
    (∀ h : Fin 1, ∀ A ∈ Icc (0 : ℝ) 1, 0 ≤ (fun _ _ => (0 : ℝ)) h A) ∧
    (∀ A ∈ Icc (0 : ℝ) 1, ∑ h : Fin 1, (fun _ _ => (0 : ℝ)) h A ≤ 1) ∧
    ¬ (0 < (fun _ _ => (0 : ℝ)) 0 0) ∧
    ¬ (∃ A ∈ Icc (0 : ℝ) 1, 0 < A ∧ ∑ h : Fin 1, (fun _ _ => (0 : ℝ)) h A = A) := by
  refine ⟨by norm_num, fun _ => continuousOn_const, fun _ _ _ => le_rfl,
    fun _ _ => by
      rw [Fin.sum_univ_one]
      norm_num,
    by norm_num, fun hcon => ?_⟩
  obtain ⟨A, -, hpos, hfix⟩ := hcon
  rw [Fin.sum_univ_one] at hfix
  have hfix' : (0 : ℝ) = A := hfix
  linarith [hpos]


end SurplusPositive

end

#print axioms SurplusPositive.V_deriv
#print axioms SurplusPositive.opt_pos
#print axioms SurplusPositive.cycle_pos
#print axioms SurplusPositive.cycle_pos_witness
#print axioms SurplusPositive.cycle_pos_hp_drop_NEGATIVE
