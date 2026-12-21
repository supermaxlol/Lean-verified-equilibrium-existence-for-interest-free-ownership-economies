import KnifeBirkhoff

/-! Stage 635: the ergodic law of large numbers for dependent (stationary ergodic) returns.

(i)   `ergodic_average`: if `f` is ergodic for a probability `μ` and `φ` is integrable, the time averages of `φ`
      converge a.s. to the constant `∫ φ dμ`. (634 gives the limit `μ[φ | invariants f]`; it is `f`-invariant,
      so ergodicity makes it a.e. constant, and integrating identifies the constant.)
(ii)  `path_lln`: on path space `ℕ → ℝ` with the left shift, any shift-ergodic law with integrable first
      coordinate satisfies `(1/n) ∑_{i<n} x i → ∫ x 0` a.s. No independence: returns may be dependent.
(iii) `path_escape`: for such a law with nonzero mean, `|∑_{i<n} x i| → ∞` a.s. (the dependent analogue of 630).

Status: PROVED ON PAPER (given 634), Lean draft compiled in the library. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter Topology Finset

namespace KnifeErgodic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → α}

/-- (i) Ergodic maps: time averages converge to the space average. -/
theorem ergodic_average (hf : Ergodic f μ) {φ : α → ℝ} (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ f φ n x) atTop (𝓝 (∫ y, φ y ∂μ)) := by
  set g := μ[φ | MeasurableSpace.invariants f] with hg
  have hgi : Measurable[MeasurableSpace.invariants f] g := stronglyMeasurable_condExp.measurable
  have hgm : Measurable g := hgi.mono (MeasurableSpace.invariants_le f) le_rfl
  have hcomp : g ∘ f = g := KnifeBirkhoff.invariant_of_measurable_invariants hgi
  obtain ⟨c, hc⟩ := hf.toPreErgodic.ae_eq_const_of_ae_eq_comp hgm hcomp
  have hcint : ∫ y, φ y ∂μ = c := by
    rw [← integral_condExp (MeasurableSpace.invariants_le f), ← hg, integral_congr_ae hc]
    simp
  have hB := KnifeBirkhoff.birkhoffErgodicTheorem' μ hf.toMeasurePreserving hφ
  filter_upwards [hB, hc] with x hx hcx
  have e : KnifeBirkhoff.invCondexp μ f φ x = ∫ y, φ y ∂μ := by
    rw [hcint]
    exact hcx
  rwa [e] at hx

/-- The left shift on paths. -/
def shift (x : ℕ → ℝ) : ℕ → ℝ := fun i => x (i + 1)

lemma shift_iter (k : ℕ) (x : ℕ → ℝ) : shift^[k] x 0 = x k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [shift]

lemma birkhoffSum_coord (n : ℕ) (x : ℕ → ℝ) :
    birkhoffSum shift (fun y : ℕ → ℝ => y 0) n x = ∑ i ∈ range n, x i := by
  simp only [birkhoffSum, shift_iter]

/-- (ii) The law of large numbers for stationary ergodic (possibly dependent) returns. -/
theorem path_lln {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν] (hν : Ergodic shift ν)
    (hint : Integrable (fun y : ℕ → ℝ => y 0) ν) :
    ∀ᵐ x ∂ν, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, x i) atTop (𝓝 (∫ y, y 0 ∂ν)) := by
  filter_upwards [ergodic_average hν hint] with x hx
  refine hx.congr fun n => ?_
  rw [birkhoffAverage, birkhoffSum_coord, smul_eq_mul]

/-- (iii) Nonzero mean: the dependent walk escapes. -/
theorem path_escape {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν] (hν : Ergodic shift ν)
    (hint : Integrable (fun y : ℕ → ℝ => y 0) ν) (hm : ∫ y, y 0 ∂ν ≠ 0) :
    ∀ᵐ x ∂ν, ∀ R : ℝ, ∀ᶠ n in atTop, R < |∑ i ∈ range n, x i| := by
  filter_upwards [path_lln hν hint] with x hx R
  set m := ∫ y, y 0 ∂ν with hmdef
  have hm0 : 0 < |m| := abs_pos.2 hm
  have h1 : ∀ᶠ n : ℕ in atTop, dist ((n : ℝ)⁻¹ * ∑ i ∈ range n, x i) m < |m| / 2 :=
    (Metric.tendsto_nhds.1 hx) (|m| / 2) (half_pos hm0)
  have h2 : ∀ᶠ n : ℕ in atTop, 2 * R / |m| < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have h3 : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  filter_upwards [h1, h2, h3] with n h1 h2 h3
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  set s := ∑ i ∈ range n, x i with hsdef
  rw [Real.dist_eq] at h1
  have ha : |m| - |(n : ℝ)⁻¹ * s| ≤ |(n : ℝ)⁻¹ * s - m| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  have hsn : |s| = n * |(n : ℝ)⁻¹ * s| := by
    rw [abs_mul, abs_inv, abs_of_pos hn, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have hR : 2 * R < n * |m| := (div_lt_iff₀ hm0).1 h2
  have hbig : |m| / 2 < |(n : ℝ)⁻¹ * s| := by linarith
  have hprod : (n : ℝ) * (|m| / 2) < n * |(n : ℝ)⁻¹ * s| := mul_lt_mul_of_pos_left hbig hn
  rw [hsn]
  linarith

/-! ## Concrete witness and NEGATIVE for `ergodic_average`

`Bool` with the Dirac measure at `true` and observable
`φ = fun b => if b then 0 else 1`, so `∫ φ = 0`. The witness takes
`f = id`, which is ergodic for this measure (every invariant set has
full or null measure, since the mass sits at `true`). The NEGATIVE
keeps the same space, measure and observable but takes the constant
map `f = fun _ => false`, dropping the named hypothesis `hf`:
`f` is not measure-preserving, hence not ergodic, and the time
averages at `true` are `(n - 1) / n ≥ 1 / 2` for `n ≥ 2`, not
tending to `∫ φ = 0`. -/

/-- Non-vacuity witness. Every hypothesis of `ergodic_average` holds
for `f = id` on `Bool` with the Dirac measure at `true` and
`φ = fun b => if b then 0 else 1` (`hf`, ergodicity of `id` for the
Dirac measure, and `hφ` are checked in the proof), and the headline
is applied by name: almost surely the time averages tend to `∫ φ`.
-/
theorem ergodic_average_witness :
    ∀ᵐ x ∂(Measure.dirac true),
      Tendsto (fun n => birkhoffAverage ℝ id
        (fun b => if b then (0 : ℝ) else 1) n x) atTop
        (𝓝 (∫ y, (fun b => if b then (0 : ℝ) else 1) y
          ∂(Measure.dirac true))) := by
  have herg : Ergodic id (Measure.dirac true : Measure Bool) := by
    refine ⟨MeasurePreserving.id _, ?_⟩
    constructor
    intro s _ _
    rw [eventuallyEmptyOrUniv_iff]
    by_cases h : true ∈ s
    · exact Or.inl ((ae_dirac_iff MeasurableSet.of_discrete).2 h)
    · exact Or.inr ((ae_dirac_iff MeasurableSet.of_discrete).2 h)
  exact ergodic_average (μ := Measure.dirac true) (f := id)
    (φ := fun b => if b then (0 : ℝ) else 1) herg
    (integrable_dirac (by simp))

/-- NEGATIVE. The same `Bool`, Dirac measure at `true` and observable
`φ = fun b => if b then 0 else 1`, but `f = fun _ => false`: `hφ` is
retained, while the named hypothesis `hf` of `ergodic_average` is
dropped, since `f` is not measure-preserving (it sends the Dirac
mass at `true` to `false`), hence not ergodic. The conclusion fails
at `true`, a set of full measure: the averages are at least `1 / 2`
from `n = 2` on, but `∫ φ = 0`. -/
theorem ergodic_average_hf_drop_NEGATIVE :
    ¬ Ergodic (fun _ : Bool => false) (Measure.dirac true) ∧
      Integrable (fun b => if b then (0 : ℝ) else 1) (Measure.dirac true) ∧
      ¬ ∀ᵐ x ∂(Measure.dirac true),
          Tendsto (fun n => birkhoffAverage ℝ (fun _ : Bool => false)
            (fun b => if b then (0 : ℝ) else 1) n x) atTop
            (𝓝 (∫ y, (fun b => if b then (0 : ℝ) else 1) y
              ∂(Measure.dirac true))) := by
  have hnotmp : ¬ MeasurePreserving (fun _ : Bool => false)
      (Measure.dirac true) (Measure.dirac true) := by
    intro h
    have hmap := h.map_eq
    simp only [Measure.map_dirac] at hmap
    have hcontra := congrFun (congrArg DFunLike.coe hmap) {true}
    simp at hcontra
  refine ⟨fun h => hnotmp h.toMeasurePreserving,
    integrable_dirac (by simp), ?_⟩
  intro hcon
  have hlim := (ae_dirac_iff MeasurableSet.of_discrete).1 hcon
  have hInt : (∫ y, (fun b => if b then (0 : ℝ) else 1) y
      ∂(Measure.dirac true)) = 0 := by simp
  rw [hInt] at hlim
  obtain ⟨n, hnlt, hn2⟩ := ((hlim.eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
    (eventually_ge_atTop 2)).exists
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  change birkhoffAverage ℝ (fun _ : Bool => false)
    (fun b => if b then (0 : ℝ) else 1) (m + 2) true < 1 / 2 at hnlt
  have hiter : ∀ k, (fun _ : Bool => false)^[k] false = false := by
    intro k
    cases k with
    | zero => rfl
    | succ k => rw [Function.iterate_succ_apply']
  have hsum : birkhoffSum (fun _ : Bool => false)
      (fun b => if b then (0 : ℝ) else 1) (m + 2) true = m + 1 := by
    rw [birkhoffSum, Finset.sum_range_succ']
    simp [hiter]
  have hge : (1 : ℝ) / 2 ≤ birkhoffAverage ℝ (fun _ : Bool => false)
      (fun b => if b then (0 : ℝ) else 1) (m + 2) true := by
    rw [birkhoffAverage, hsum, smul_eq_mul]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2 : ((m + 2 : ℕ) : ℝ)⁻¹ * ((m : ℝ) + 1)
        = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
      push_cast
      rw [div_eq_mul_inv, mul_comm]
    rw [h2, le_div_iff₀ (by positivity : (0 : ℝ) < m + 2)]
    nlinarith
  linarith


end KnifeErgodic

end

#print axioms KnifeErgodic.ergodic_average
#print axioms KnifeErgodic.path_lln
#print axioms KnifeErgodic.path_escape
#print axioms KnifeErgodic.ergodic_average_witness
#print axioms KnifeErgodic.ergodic_average_hf_drop_NEGATIVE
