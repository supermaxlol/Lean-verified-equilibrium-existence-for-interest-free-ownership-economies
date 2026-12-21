import SelectionAS

/-! Stage 546: market selection when saving rates differ.

Stage 545 assumes a common saving fraction. With fractions `b h`, `b k`, the wealth ratio moves each period by
`(b h / b k) · (π h s / π k s)`, so the log ratio gains the fixed amount `log (b h / b k)` per period.

(i) `log_ratio_sum`: along a path, the log wealth ratio is its start plus the summed `log (b h / b k) + d`.
(ii) `ratio_zero_ae`: if `KL(q‖π k) − KL(q‖π h) + log (b h / b k) > 0`, then `W k / W h → 0` almost surely.
(iii) `saver_wins_ae`: with equal beliefs, the household that saves the larger fraction takes over almost surely.

Status: PROVED under stage 545's assumptions with the saving fractions fixed. So accuracy alone does not decide
survival: a household with the true belief but a low enough saving fraction loses to one with a wrong belief who
saves more (whenever the sum above is negative, apply (ii) with the roles swapped). The case where the sum is
exactly zero is stage 557 (`KnifeEdge`). -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace SelectionDrift
open MarketSelection SelectionAS

variable {Hh Sx : Type*} [Fintype Hh] [Fintype Sx]

omit [Fintype Hh] [Fintype Sx] in
/-- (i) The log wealth ratio along a path, with a saving drift `c`. -/
theorem log_ratio_sum {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {T : ℕ → Hh → ℝ}
    (hT : ∀ t h, 0 < T t h) {ω : ℕ → Sx} {h k : Hh} {β : ℝ} (hβ : 0 < β)
    (hstep : ∀ t, T (t + 1) h / T (t + 1) k = T t h / T t k * (β * (π h (ω t) / π k (ω t))))
    (n : ℕ) :
    Real.log (T n h / T n k)
      = Real.log (T 0 h / T 0 k) + ∑ i ∈ range n, (Real.log β + d π h k (ω i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, hstep, Real.log_mul (div_pos (hT n h) (hT n k)).ne'
      (mul_pos hβ (div_pos (hπ h _) (hπ k _))).ne', Real.log_mul hβ.ne'
      (div_pos (hπ h _) (hπ k _)).ne', Real.log_div (hπ h _).ne' (hπ k _).ne', ih]
    unfold d
    ring

variable [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype Hh] in
/-- (ii) Positive total drift: `k`'s wealth vanishes relative to `h`'s, almost surely. -/
theorem ratio_zero_ae {q : Sx → ℝ} (hq1 : ∑ s, q s = 1) {π : Hh → Sx → ℝ}
    (hπ : ∀ h s, 0 < π h s) {h k : Hh} {β : ℝ} (hβ : 0 < β)
    (hpos : 0 < Real.log β + ∑ s, q s * d π h k s) {ω : ℕ → Ω → Sx}
    (hm : ∀ i, Measurable (ω i)) (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (hlaw : ∀ s, μ.real (ω 0 ⁻¹' {s}) = q s)
    {T : Ω → ℕ → Hh → ℝ} (hT : ∀ x t h, 0 < T x t h)
    (hstep : ∀ x t, T x (t + 1) h / T x (t + 1) k
      = T x t h / T x t k * (β * (π h (ω t x) / π k (ω t x)))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => T x n k / T x n h) atTop (𝓝 0) := by
  let f : Sx → ℝ := fun s => Real.log β + d π h k s
  have hf : Measurable f := measurable_of_countable f
  let X : ℕ → Ω → ℝ := fun i x => f (ω i x)
  have hint : Integrable (X 0) μ :=
    (integrable_map_measure hf.aestronglyMeasurable (hm 0).aemeasurable).1 Integrable.of_finite
  have hindX : Pairwise fun i j => IndepFun (X i) (X j) μ := fun i j hij => (hind hij).comp hf hf
  have hidX : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i => (hid i).comp hf
  have hmean : μ[X 0] = Real.log β + ∑ s, q s * d π h k s := by
    rw [show μ[X 0] = ∑ s, q s * f s from mean_eq (hm 0) hlaw f]
    simp only [f, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq1, one_mul]
  filter_upwards [strong_law_ae_real X hint hindX hidX] with x hx
  rw [hmean] at hx
  have hsum := sum_atTop hpos hx
  have hlog : Tendsto (fun n => Real.log (T x n h / T x n k)) atTop atTop := by
    have e := fun n => log_ratio_sum hπ (hT x) hβ (hstep x) n
    rw [show (fun n => Real.log (T x n h / T x n k)) = fun n => Real.log (T x 0 h / T x 0 k)
        + ∑ i ∈ range n, (Real.log β + d π h k (ω i x)) from funext e]
    exact tendsto_atTop_add_const_left _ _ hsum
  have hrat : Tendsto (fun n => T x n h / T x n k) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp hlog).congr fun n => ?_
    simp only [Function.comp]
    exact Real.exp_log (div_pos (hT x n h) (hT x n k))
  refine (tendsto_inv_atTop_zero.comp hrat).congr fun n => ?_
  simp only [Function.comp, inv_div]

omit [Fintype Hh] in
/-- (iii) Equal beliefs: the larger saver takes over. -/
theorem saver_wins_ae {q : Sx → ℝ} (hq1 : ∑ s, q s = 1) {π : Hh → Sx → ℝ}
    (hπ : ∀ h s, 0 < π h s) {h k : Hh} (hsame : π h = π k) {β : ℝ} (hβ : 1 < β)
    {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (hlaw : ∀ s, μ.real (ω 0 ⁻¹' {s}) = q s)
    {T : Ω → ℕ → Hh → ℝ} (hT : ∀ x t h, 0 < T x t h)
    (hstep : ∀ x t, T x (t + 1) h / T x (t + 1) k
      = T x t h / T x t k * (β * (π h (ω t x) / π k (ω t x)))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => T x n k / T x n h) atTop (𝓝 0) := by
  have hd : ∀ s, d π h k s = 0 := fun s => by unfold d; rw [hsame, sub_self]
  have hpos : 0 < Real.log β + ∑ s, q s * d π h k s := by
    simp only [hd, mul_zero, Finset.sum_const_zero, add_zero]
    exact Real.log_pos hβ
  exact ratio_zero_ae hq1 hπ (by linarith) hpos hm hind hid hlaw hT hstep

/-- Concrete equal beliefs for the witness and NEGATIVE: both households put
`1 / 2` on each state. -/
def witnessπ : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]

/-- The realised state is always state `0` (so `q = ![1, 0]`). -/
def witnessω (_i : ℕ) (_x : Unit) : Fin 2 := 0

/-- Wealths with household `0` doubling each period (saving ratio `β = 2`). -/
def witnessT (_x : Unit) (n : ℕ) (h : Fin 2) : ℝ := if h = 0 then 2 ^ n else 1

/-- Wealths with household `0` halving each period (saving ratio `β = 1 / 2`). -/
def negT (_x : Unit) (n : ℕ) (h : Fin 2) : ℝ := if h = 0 then (1 / 2) ^ n else 1

/-- Witness: `saver_wins_ae` applied to equal beliefs `witnessπ`, saving ratio
`β = 2`, state `0` realised for sure and wealths `witnessT`: household `1`'s
wealth vanishes relative to household `0`'s almost surely. -/
theorem saver_wins_ae_witness :
    ∀ᵐ x ∂(MeasureTheory.Measure.dirac ()),
      Tendsto (fun n => witnessT x n 1 / witnessT x n 0) atTop (𝓝 0) := by
  refine saver_wins_ae (q := ![1, 0]) (π := witnessπ) (h := 0) (k := 1) (β := 2)
    (ω := witnessω) (T := witnessT) ?_ ?_ rfl (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [Fin.sum_univ_two]
  · intro h s
    fin_cases h <;> fin_cases s <;> norm_num [witnessπ]
  · intro i
    exact measurable_const
  · intro i j _
    exact ProbabilityTheory.indepFun_const_left 0 _
  · intro i
    exact IdentDistrib.refl measurable_const.aemeasurable
  · intro s
    fin_cases s <;> simp [witnessω]
  · intro x t h
    unfold witnessT
    split <;> positivity
  · intro x t
    norm_num [witnessT, witnessπ, witnessω, pow_succ]

/-- NEGATIVE for `saver_wins_ae`, dropping the named hypothesis `hβ`
(`1 < β`): in the same model with saving ratio `β = 1 / 2` and wealths `negT`
satisfying the step equation, household `1`'s relative wealth is `2 ^ n`, which
does not tend to `0`, so the conclusion fails. -/
theorem saver_wins_ae_NEGATIVE :
    (∑ s, (![1, 0] : Fin 2 → ℝ) s = 1) ∧ (∀ h s, 0 < witnessπ h s) ∧
    witnessπ 0 = witnessπ 1 ∧ ¬ (1 < (1 / 2 : ℝ)) ∧
    (∀ x t, negT x (t + 1) 0 / negT x (t + 1) 1
      = negT x t 0 / negT x t 1 * ((1 / 2) * (witnessπ 0 (witnessω t x)
        / witnessπ 1 (witnessω t x)))) ∧
    ¬ ∀ᵐ x ∂(MeasureTheory.Measure.dirac ()),
      Tendsto (fun n => negT x n 1 / negT x n 0) atTop (𝓝 0) := by
  refine ⟨by norm_num [Fin.sum_univ_two],
    fun h s => by fin_cases h <;> fin_cases s <;> norm_num [witnessπ],
    rfl, by norm_num, ?_, ?_⟩
  · intro x t
    norm_num [negT, witnessπ, witnessω, pow_succ]
  · intro hcon
    have hfalse : ∀ᵐ x ∂(MeasureTheory.Measure.dirac ()), False :=
      hcon.mono fun x hx => by
        have heq : (fun n => negT x n 1 / negT x n 0) = fun n => (2 : ℝ) ^ n := by
          funext n
          simp [negT, one_div, ← inv_pow]
        rw [heq] at hx
        exact not_tendsto_atTop_of_tendsto_nhds hx
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    rw [MeasureTheory.ae_iff] at hfalse
    simp at hfalse

end SelectionDrift

end

#print axioms SelectionDrift.ratio_zero_ae
#print axioms SelectionDrift.saver_wins_ae
#print axioms SelectionDrift.saver_wins_ae_witness
#print axioms SelectionDrift.saver_wins_ae_NEGATIVE
