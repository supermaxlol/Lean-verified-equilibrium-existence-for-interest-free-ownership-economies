import KnifeEdge

/-! Stage 563: at the knife edge the wealth ratio spreads out.

Stage 557 shows that with zero drift the expected log wealth ratio stays at its start. Here, with independent
periods:

(i) `variance_grows`: the variance of the log wealth ratio after `n` periods is `n` times the one-period variance.
(ii) So whenever the one-period log ratio is not constant, the spread grows without bound: the ratio does not settle at
     any fixed value, and neither household's share converges to a point in a mean-square sense.

Status: PROVED. Still OPEN: whether, path by path, the ratio returns infinitely often (recurrence of a mean-zero random
walk), which would mean both households keep coming back. Mathlib does not yet provide this. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Finset

namespace KnifeSpread

variable {Sx : Type*} [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem memLp_comp (f : Sx → ℝ) {ω : Ω → Sx} (hm : Measurable ω) : MemLp (fun x => f (ω x)) 2 μ := by
  refine MemLp.of_bound ((measurable_of_countable f).comp hm).aestronglyMeasurable (∑ s, |f s|)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun s => |f s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-- (i) Variance grows linearly. -/
theorem variance_grows (f : Sx → ℝ) {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ) (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ)
    (n : ℕ) :
    variance (fun x => ∑ i ∈ range n, f (ω i x)) μ = n * variance (fun x => f (ω 0 x)) μ := by
  have hf : Measurable f := measurable_of_countable f
  have e : (fun x => ∑ i ∈ range n, f (ω i x)) = ∑ i ∈ range n, fun x => f (ω i x) := by
    funext x; simp
  rw [e, IndepFun.variance_sum (fun i _ => memLp_comp f (hm i))
    (fun i _ j _ hij => (hind hij).comp hf hf)]
  have : ∀ i ∈ range n, variance (fun x => f (ω i x)) μ = variance (fun x => f (ω 0 x)) μ :=
    fun i _ => ((hid i).comp hf).variance_eq
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_range, nsmul_eq_mul]

/-- (ii) A non-constant period makes the spread unbounded. -/
theorem spread_unbounded (f : Sx → ℝ) {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ) (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ)
    (hpos : 0 < variance (fun x => f (ω 0 x)) μ) (B : ℝ) :
    ∃ n, B < variance (fun x => ∑ i ∈ range n, f (ω i x)) μ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B / variance (fun x => f (ω 0 x)) μ)
  refine ⟨n, ?_⟩
  rw [variance_grows f hm hind hid n]
  rwa [div_lt_iff₀ hpos] at hn

/-- Fair-coin product measure on sequences of states. -/
def witnessμ : MeasureTheory.Measure (ℕ → Fin 2) :=
  MeasureTheory.Measure.infinitePi
    (fun _ => MeasureTheory.Measure.uniformOfFinset Finset.univ)

/-- Coordinate states: period `i` reads coordinate `i`. -/
def witnessω (i : ℕ) (x : ℕ → Fin 2) : Fin 2 := x i

/-- Perfectly correlated states: every period reads coordinate `0`. -/
def corrω (_i : ℕ) (x : ℕ → Fin 2) : Fin 2 := x 0

instance : IsProbabilityMeasure
    (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) :=
  ⟨by
    simp [MeasureTheory.Measure.uniformOfFinset_apply]
    exact ENNReal.div_self (by norm_num) (by norm_num)⟩

instance : IsProbabilityMeasure witnessμ := by
  unfold witnessμ
  infer_instance

theorem witnessω_measurable : ∀ i, Measurable (witnessω i) :=
  fun i => measurable_pi_apply i

theorem witnessω_indep : Pairwise fun i j => IndepFun (witnessω i) (witnessω j) witnessμ := by
  intro i j hij
  exact (ProbabilityTheory.iIndepFun_infinitePi (X := fun _ : ℕ => id)
    (fun _ => measurable_id)).indepFun hij

theorem witnessω_ident : ∀ i, IdentDistrib (witnessω i) (witnessω 0) witnessμ witnessμ := by
  intro i
  refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
  show MeasureTheory.Measure.map (fun x : ℕ → Fin 2 => x i) witnessμ
    = MeasureTheory.Measure.map (fun x : ℕ → Fin 2 => x 0) witnessμ
  unfold witnessμ
  rw [MeasureTheory.Measure.infinitePi_map_eval, MeasureTheory.Measure.infinitePi_map_eval]

theorem witness_integral (g : Fin 2 → ℝ) :
    ∫ x, g (x 0) ∂witnessμ = (g 0 + g 1) / 2 := by
  have hmap : MeasureTheory.Measure.map (fun x : ℕ → Fin 2 => x 0) witnessμ
      = MeasureTheory.Measure.uniformOfFinset Finset.univ := by
    unfold witnessμ
    exact MeasureTheory.Measure.infinitePi_map_eval _ _
  rw [← integral_map (measurable_pi_apply 0).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable, hmap]
  simp only [MeasureTheory.Measure.uniformOfFinset]
  rw [integral_finsetSum_measure]
  · simp [Fin.sum_univ_two, integral_smul_measure]
    ring
  · intro a _
    exact (integrable_dirac (f := g) (a := a) (by simp)).smul_measure (by simp)

/-- One period of `![-1, 1]` under the fair coin has variance `1`. -/
theorem witness_variance :
    variance (fun x : ℕ → Fin 2 => (![-1, 1] : Fin 2 → ℝ) (x 0)) witnessμ = 1 := by
  have hmem : MemLp (fun x : ℕ → Fin 2 => (![-1, 1] : Fin 2 → ℝ) (x 0)) 2 witnessμ :=
    memLp_comp _ (measurable_pi_apply 0)
  rw [variance_eq_sub hmem]
  have hsq : ∫ x, ((fun x : ℕ → Fin 2 => (![-1, 1] : Fin 2 → ℝ) (x 0)) ^ 2) x ∂witnessμ = 1 := by
    simp only [Pi.pow_apply]
    have h := witness_integral (fun y : Fin 2 => (![-1, 1] : Fin 2 → ℝ) y ^ 2)
    norm_num at h
    exact h
  have hmean : ∫ x, (![-1, 1] : Fin 2 → ℝ) (x 0) ∂witnessμ = 0 := by
    rw [witness_integral]
    norm_num
  rw [hsq, hmean]
  norm_num

/-- Witness for `spread_unbounded`: fair-coin coordinates `witnessω`, one-period
log ratio `![-1, 1]` of variance `1`; some horizon has variance above `10`. -/
theorem spread_unbounded_witness :
    ∃ n, 10 < variance (fun x => ∑ i ∈ range n, (![-1, 1] : Fin 2 → ℝ) (witnessω i x)) witnessμ := by
  refine spread_unbounded (![-1, 1]) witnessω_measurable witnessω_indep witnessω_ident ?_ 10
  show 0 < variance (fun x : ℕ → Fin 2 => (![-1, 1] : Fin 2 → ℝ) (x 0)) witnessμ
  rw [witness_variance]
  norm_num

/-- NEGATIVE for `variance_grows`, dropping the named hypothesis `hind`
(independence) in the same model with perfectly correlated states `corrω`:
measurability and identical distribution still hold, but the two-period variance
is `4`, not `2` times the one-period variance `1`. -/
theorem variance_grows_NEGATIVE :
    (∀ i, Measurable (corrω i)) ∧
      (∀ i, IdentDistrib (corrω i) (corrω 0) witnessμ witnessμ) ∧
      ¬ variance (fun x => ∑ i ∈ range 2, (![-1, 1] : Fin 2 → ℝ) (corrω i x)) witnessμ
        = 2 * variance (fun x => (![-1, 1] : Fin 2 → ℝ) (corrω 0 x)) witnessμ := by
  refine ⟨fun _ => measurable_pi_apply 0,
    fun _ => IdentDistrib.refl (measurable_pi_apply 0).aemeasurable, ?_⟩
  intro h
  have hsum : (fun x : ℕ → Fin 2 => ∑ i ∈ range 2, (![-1, 1] : Fin 2 → ℝ) (corrω i x))
      = fun x => 2 * (![-1, 1] : Fin 2 → ℝ) (x 0) := by
    funext x
    simp [corrω]
  rw [hsum, variance_const_mul] at h
  have hv : variance (fun x : ℕ → Fin 2 => (![-1, 1] : Fin 2 → ℝ) (corrω 0 x)) witnessμ = 1 :=
    witness_variance
  rw [hv, witness_variance] at h
  norm_num at h

end KnifeSpread

end

#print axioms KnifeSpread.memLp_comp
#print axioms KnifeSpread.variance_grows
#print axioms KnifeSpread.spread_unbounded
#print axioms KnifeSpread.spread_unbounded_witness
#print axioms KnifeSpread.variance_grows_NEGATIVE
