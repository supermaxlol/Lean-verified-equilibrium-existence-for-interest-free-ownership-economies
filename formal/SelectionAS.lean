import MarketSelection

/-! Stage 545: the accurate belief takes over, almost surely.

Stage 535 shows that the household with the true belief gains in expectation each period. Here, with states drawn
independently from the true law `q`, Mathlib's strong law of large numbers turns this into an almost-sure
statement.

(i) `sum_atTop`: if running averages converge to `c > 0`, the running sums tend to `+∞`.
(ii) `log_ratio_sum`: along any path of states, the log wealth ratio is its start plus the summed log belief ratios.
(iii) `mean_eq`: the expected log belief ratio under `q` is the finite sum `∑ q s (log π h s − log π k s)`.
(iv) `ratio_zero_ae`: if `h` holds the true belief and `k` does not, `W k / W h → 0` almost surely.
(v) `share_one_ae`: if `h` alone holds the true belief, `h`'s wealth share tends to one almost surely.

Assumptions: states i.i.d. with law `q` (positive, summing to one); beliefs positive and summing to one; the wealth
ratio moves by the belief ratio each period (stage 528 with a common saving fraction, stage 535 (i)).

Status: PROVED under these assumptions. Different saving fractions add a deterministic drift `log (b h / b k)` per
period, not covered here. "Accurate" means equal to `q`; nothing here says which beliefs are better in any other
sense. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace SelectionAS
open MarketSelection

/-- (i) Averages converging to a positive limit force sums to `+∞`. -/
theorem sum_atTop {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ => (∑ i ∈ range n, a i) / n) atTop (𝓝 c)) :
    Tendsto (fun n => ∑ i ∈ range n, a i) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (half_pos hc) tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually (lt_mem_nhds (half_lt_self hc)), eventually_ge_atTop 1] with n hn hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [lt_div_iff₀ hn'] at hn
  linarith

variable {Hh Sx : Type*} [Fintype Hh] [Fintype Sx]

/-- Log belief ratio. -/
def d (π : Hh → Sx → ℝ) (h k : Hh) (s : Sx) : ℝ := Real.log (π h s) - Real.log (π k s)

omit [Fintype Hh] [Fintype Sx] in
/-- (ii) The log wealth ratio along a path. -/
theorem log_ratio_sum {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {T : ℕ → Hh → ℝ}
    (hT : ∀ t h, 0 < T t h) {ω : ℕ → Sx} {h k : Hh}
    (hstep : ∀ t, T (t + 1) h / T (t + 1) k = T t h / T t k * (π h (ω t) / π k (ω t))) (n : ℕ) :
    Real.log (T n h / T n k) = Real.log (T 0 h / T 0 k) + ∑ i ∈ range n, d π h k (ω i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, hstep, Real.log_mul (div_pos (hT n h) (hT n k)).ne'
      (div_pos (hπ h _) (hπ k _)).ne', Real.log_div (hπ h _).ne' (hπ k _).ne', ih]
    unfold d
    ring

variable [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- (iii) The mean of a function of the state is the `q`-weighted sum. -/
theorem mean_eq {ω0 : Ω → Sx} (hm : Measurable ω0) {q : Sx → ℝ}
    (hlaw : ∀ s, μ.real (ω0 ⁻¹' {s}) = q s) (f : Sx → ℝ) :
    ∫ x, f (ω0 x) ∂μ = ∑ s, q s * f s := by
  have hf : Measurable f := measurable_of_countable f
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_measureReal_apply hm (measurableSet_singleton s), hlaw, smul_eq_mul]

omit [Fintype Hh] in
/-- (iv) The wrong belief's wealth vanishes relative to the true one, almost surely. -/
theorem ratio_zero_ae {q : Sx → ℝ} (hq : ∀ s, 0 < q s) (hq1 : ∑ s, q s = 1)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) {h k : Hh}
    (htrue : π h = q) (hwrong : π k ≠ q) {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (hlaw : ∀ s, μ.real (ω 0 ⁻¹' {s}) = q s)
    {T : Ω → ℕ → Hh → ℝ} (hT : ∀ x t h, 0 < T x t h)
    (hstep : ∀ x t, T x (t + 1) h / T x (t + 1) k
      = T x t h / T x t k * (π h (ω t x) / π k (ω t x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => T x n k / T x n h) atTop (𝓝 0) := by
  have hd : Measurable (d π h k) := measurable_of_countable _
  let X : ℕ → Ω → ℝ := fun i x => d π h k (ω i x)
  have hint : Integrable (X 0) μ :=
    (integrable_map_measure hd.aestronglyMeasurable (hm 0).aemeasurable).1 Integrable.of_finite
  have hindX : Pairwise fun i j => IndepFun (X i) (X j) μ := fun i j hij =>
    (hind hij).comp hd hd
  have hidX : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i => (hid i).comp hd
  have hmean : μ[X 0] = ∑ s, q s * d π h k s := mean_eq (hm 0) hlaw (d π h k)
  have hpos : 0 < ∑ s, q s * d π h k s :=
    (accurate_gains hq hq1 hπ hπ1 htrue).2 hwrong
  filter_upwards [strong_law_ae_real X hint hindX hidX] with x hx
  rw [hmean] at hx
  have hsum := sum_atTop hpos hx
  have hlog : Tendsto (fun n => Real.log (T x n h / T x n k)) atTop atTop := by
    exact (tendsto_atTop_add_const_left _ _ hsum).congr fun n =>
      (log_ratio_sum hπ (hT x) (hstep x) n).symm
  have hrat : Tendsto (fun n => T x n h / T x n k) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp hlog).congr fun n => ?_
    simp only [Function.comp]
    exact Real.exp_log (div_pos (hT x n h) (hT x n k))
  refine (tendsto_inv_atTop_zero.comp hrat).congr fun n => ?_
  simp only [Function.comp, inv_div]

/-- (v) If `h` alone holds the true belief, its wealth share tends to one, almost surely. -/
theorem share_one_ae {q : Sx → ℝ} (hq : ∀ s, 0 < q s) (hq1 : ∑ s, q s = 1)
    {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) {h : Hh}
    (htrue : π h = q) (hwrong : ∀ k, k ≠ h → π k ≠ q) {ω : ℕ → Ω → Sx}
    (hm : ∀ i, Measurable (ω i)) (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (hlaw : ∀ s, μ.real (ω 0 ⁻¹' {s}) = q s)
    {T : Ω → ℕ → Hh → ℝ} (hT : ∀ x t h, 0 < T x t h)
    (hstep : ∀ x t k, T x (t + 1) h / T x (t + 1) k
      = T x t h / T x t k * (π h (ω t x) / π k (ω t x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => T x n h / ∑ k, T x n k) atTop (𝓝 1) := by
  have hall : ∀ᵐ x ∂μ, ∀ k, k ≠ h → Tendsto (fun n => T x n k / T x n h) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k = h
    · exact Eventually.of_forall fun _ hc => absurd hk hc
    · filter_upwards [ratio_zero_ae hq hq1 hπ hπ1 htrue (hwrong k hk) hm hind hid hlaw hT
        (fun x t => hstep x t k)] with x hx
      exact fun _ => hx
  filter_upwards [hall] with x hx
  have hlim : Tendsto (fun n => ∑ k, T x n k / T x n h) atTop
      (𝓝 (∑ k, if k = h then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    by_cases hk : k = h
    · subst hk
      simp only
      exact tendsto_const_nhds.congr fun n => (div_self (hT x n k).ne').symm
    · simp only [ite_eq_right hk]
      exact hx k hk
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hlim
  have := (tendsto_inv₀ (one_ne_zero (α := ℝ))).comp hlim
  rw [inv_one] at this
  refine this.congr fun n => ?_
  simp only [Function.comp]
  rw [← Finset.sum_div, inv_div]

/-- The fair-coin law on two states, for the witness and NEGATIVE. -/
def witnessP : PMF (Fin 2) := ⟨fun _ => 1 / 2, by
  convert hasSum_fintype (fun _ : Fin 2 => (1 / 2 : ENNReal)) using 1
  rw [Fin.sum_univ_two]
  norm_num only [one_div]
  rw [← two_mul]
  exact (ENNReal.mul_inv_cancel (a := (2 : ENNReal)) (by norm_num) (by norm_num)).symm⟩

/-- I.i.d. fair-coin states: the product measure on paths `ℕ → Fin 2`. -/
def witnessμ : Measure (ℕ → Fin 2) := Measure.infinitePi (fun _ => witnessP.toMeasure)

instance : IsProbabilityMeasure witnessμ := by
  unfold witnessμ
  infer_instance

/-- Concrete beliefs: household `0` holds the true law `![1 / 2, 1 / 2]`,
household `1` believes `![1 / 4, 3 / 4]`. -/
def witnessπ : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![1 / 4, 3 / 4]]

theorem witnessπ_pos : ∀ h s, 0 < witnessπ h s := by
  intro h s
  fin_cases h <;> fin_cases s <;> norm_num [witnessπ]

/-- Wealths along a path: household `0`'s wealth is the product of belief
ratios `witnessπ 0 / witnessπ 1` over realised states, household `1`'s is `1`. -/
def witnessT (x : ℕ → Fin 2) (n : ℕ) (h : Fin 2) : ℝ :=
  if h = 0 then ∏ i ∈ range n, (witnessπ 0 (x i) / witnessπ 1 (x i)) else 1

/-- Witness: `ratio_zero_ae` applied to i.i.d. fair-coin states (`witnessμ`,
coordinate projections), beliefs `witnessπ` and wealths `witnessT`: household
`1`'s wealth vanishes relative to household `0`'s almost surely. -/
theorem ratio_zero_ae_witness :
    ∀ᵐ x ∂witnessμ, Tendsto (fun n => witnessT x n 1 / witnessT x n 0) atTop (𝓝 0) := by
  refine ratio_zero_ae (q := ![1 / 2, 1 / 2]) (π := witnessπ) (h := 0) (k := 1)
    (ω := fun i x => x i) (T := witnessT)
    (fun s => by fin_cases s <;> norm_num)
    (by norm_num [Fin.sum_univ_two]) witnessπ_pos
    (fun h => by fin_cases h <;> norm_num [witnessπ, Fin.sum_univ_two]) rfl
    (by intro hcon; have h0 := congrFun hcon 0; norm_num [witnessπ] at h0)
    (fun i => measurable_pi_apply i) ?_ ?_ ?_ ?_ ?_
  · have hiid : iIndepFun (fun i (x : ℕ → Fin 2) => x i) witnessμ := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
      simp [witnessμ, MeasureTheory.Measure.infinitePi_map_eval]
    intro i j hij
    exact hiid.indepFun hij
  · intro i
    refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    simp [witnessμ, MeasureTheory.Measure.infinitePi_map_eval]
  · intro s
    have h1 : witnessμ ((fun x : ℕ → Fin 2 => x 0) ⁻¹' {s}) = witnessP s := by
      rw [← MeasureTheory.Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton s)]
      simp [witnessμ, MeasureTheory.Measure.infinitePi_map_eval,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s)]
    rw [MeasureTheory.Measure.real, h1]
    show ((1 / 2 : ENNReal)).toReal = ![1 / 2, 1 / 2] s
    fin_cases s <;> norm_num [ENNReal.toReal_div]
  · intro x t h
    by_cases hh : h = 0
    · simp only [witnessT, hh, ite_true]
      exact Finset.prod_pos fun i _ => div_pos (witnessπ_pos 0 (x i)) (witnessπ_pos 1 (x i))
    · simp [witnessT, hh]
  · intro x t
    simp [witnessT, Finset.prod_range_succ, div_mul_div_comm]

/-- Beliefs for the NEGATIVE: both households hold the true law. -/
def negπ : Fin 2 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]

/-- Constant wealths for the NEGATIVE. -/
def negT (_x : ℕ → Fin 2) (_n : ℕ) (_h : Fin 2) : ℝ := 1

/-- NEGATIVE for `ratio_zero_ae`, dropping the named hypothesis `hwrong`
(`π k ≠ q`): in the same i.i.d. fair-coin model (same `witnessμ` and coordinate
projections, so measurability, independence, identical distribution and the law
are as in the witness) with both households holding the true belief `negπ` and
constant wealths `negT` satisfying the step equation, relative wealth stays
`1` and does not tend to `0`, so the conclusion fails. -/
theorem ratio_zero_ae_NEGATIVE :
    (∀ s, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧
    (∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s = 1) ∧
    (∀ h s, 0 < negπ h s) ∧ (∀ h, ∑ s, negπ h s = 1) ∧
    negπ 0 = ![1 / 2, 1 / 2] ∧ ¬ negπ 1 ≠ ![1 / 2, 1 / 2] ∧
    (∀ x t, negT x (t + 1) 0 / negT x (t + 1) 1
      = negT x t 0 / negT x t 1 * (negπ 0 (x t) / negπ 1 (x t))) ∧
    ¬ ∀ᵐ x ∂witnessμ, Tendsto (fun n => negT x n 1 / negT x n 0) atTop (𝓝 0) := by
  refine ⟨fun s => by fin_cases s <;> norm_num, by norm_num [Fin.sum_univ_two],
    fun h s => by fin_cases h <;> fin_cases s <;> norm_num [negπ],
    fun h => by fin_cases h <;> norm_num [negπ, Fin.sum_univ_two], rfl,
    fun h => h rfl, ?_, ?_⟩
  · intro x t
    have h0 : negπ 0 (x t) = 1 / 2 :=
      (fun s => by fin_cases s <;> norm_num [negπ]) (x t)
    have h1 : negπ 1 (x t) = 1 / 2 :=
      (fun s => by fin_cases s <;> norm_num [negπ]) (x t)
    norm_num [negT, h0, h1]
  · intro hcon
    have hfalse : ∀ᵐ x ∂witnessμ, False := hcon.mono fun x hx => by
      have heq : (fun n => negT x n 1 / negT x n 0) = fun _ => (1 : ℝ) :=
        funext fun n => by norm_num [negT]
      rw [heq] at hx
      have h01 := tendsto_nhds_unique hx tendsto_const_nhds
      norm_num at h01
    rw [MeasureTheory.ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true, measure_univ, one_ne_zero] at hfalse

end SelectionAS

end

#print axioms SelectionAS.sum_atTop
#print axioms SelectionAS.ratio_zero_ae
#print axioms SelectionAS.share_one_ae
#print axioms SelectionAS.ratio_zero_ae_witness
#print axioms SelectionAS.ratio_zero_ae_NEGATIVE
