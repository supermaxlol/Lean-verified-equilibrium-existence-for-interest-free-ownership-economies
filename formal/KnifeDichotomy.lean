import KnifeGeneral
import Mathlib.Probability.StrongLaw

/-! Stage 630: the knife-edge dichotomy for bounded moves.

For i.i.d. real moves bounded by `c` with `P(X ≠ 0) > 0`:
(i)  `escape`: if the mean is not zero, then almost surely `|S_n| → ∞` (strong law of large numbers:
     `S_n / n → m ≠ 0`, so eventually `|S_n| > n |m| / 2`).
(ii) `dichotomy`: the walk comes back within every `δ > 0` infinitely often, almost surely, IF AND ONLY IF the
     mean is zero. The "if" half is stage 629; the "only if" half is (i).

So mean zero is not just sufficient for the knife edge to recur: it is exactly the condition.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace KnifeDichotomy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- (i) A nonzero mean makes the walk escape. -/
theorem escape (hX : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (X 0) μ) (hm : ∫ x, X 0 x ∂μ ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ R : ℝ, ∀ᶠ n in atTop, R < |KnifeWindow.S id X n ω| := by
  have hs := strong_law_ae X hint (fun i j hij => hX.indepFun hij) hid
  filter_upwards [hs] with ω hω R
  set m := ∫ x, X 0 x ∂μ with hmdef
  have hm0 : 0 < |m| := abs_pos.2 hm
  have h1 : ∀ᶠ n : ℕ in atTop, dist ((n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω) m < |m| / 2 :=
    (Metric.tendsto_nhds.1 hω) (|m| / 2) (half_pos hm0)
  have h2 : ∀ᶠ n : ℕ in atTop, 2 * R / |m| < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have h3 : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  filter_upwards [h1, h2, h3] with n h1 h2 h3
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  set s := ∑ i ∈ range n, X i ω with hsdef
  rw [smul_eq_mul, Real.dist_eq] at h1
  have ha : |m| - |(n : ℝ)⁻¹ * s| ≤ |(n : ℝ)⁻¹ * s - m| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  have hsn : |s| = n * |(n : ℝ)⁻¹ * s| := by
    rw [abs_mul, abs_inv, abs_of_pos hn, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have hR : 2 * R < n * |m| := (div_lt_iff₀ hm0).1 h2
  have hbig : |m| / 2 < |(n : ℝ)⁻¹ * s| := by linarith
  have hprod : (n : ℝ) * (|m| / 2) < n * |(n : ℝ)⁻¹ * s| := mul_lt_mul_of_pos_left hbig hn
  have hS : KnifeWindow.S id X n ω = s := by simp [KnifeWindow.S, hsdef]
  rw [hS, hsn]
  linarith

/-- (ii) Bounded moves: recurrence to every window holds almost surely iff the mean is zero. -/
theorem dichotomy (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {c : ℝ} (hc : ∀ i x, |X i x| ≤ c)
    (hne : 0 < μ {x | X 0 x ≠ 0}) :
    (∀ᵐ ω ∂μ, ∀ δ : ℝ, 0 < δ → ∀ m, ∃ n, m ≤ n ∧ |KnifeWindow.S id X n ω| < δ) ↔
      ∫ x, X 0 x ∂μ = 0 := by
  constructor
  · intro hrec
    by_contra hm
    have hint : Integrable (X 0) μ :=
      Integrable.of_bound (hXm 0).aestronglyMeasurable c (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hc 0 x)
    obtain ⟨ω, h1, h2⟩ := (hrec.and (escape hX hid hint hm)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h2 1)
    obtain ⟨n, hn, hs⟩ := h1 1 one_pos N
    exact lt_asymm hs (hN n hn)
  · intro h0
    exact KnifeGeneral.ae_all_windows hXm hX hid hc h0 hne


/-! ## Concrete witness and NEGATIVE for `dichotomy`

The fair-coin model of stage 563 with the i.i.d. `±1` moves
`KnifeBounded.witnessX` of stage 628, bound `c = 1`: the mean is `0`,
so the dichotomy's recurrence side holds. The NEGATIVE keeps the same
measure, bound and one-period `±1` law but reads coordinate `0` at every
date (`corrX`), dropping the named hypothesis `hX` (independence);
measurability, identical distribution, `hc` and `hne` are retained, the
mean is still `0`, yet recurrence fails. -/

/-- NEGATIVE moves: every date reads coordinate `0`, so the walk is
`n * ![-1, 1] (x 0)`. -/
def corrX (_i : ℕ) (x : ℕ → Fin 2) : ℝ := (![-1, 1] : Fin 2 → ℝ) (x 0)

/-- Non-vacuity witness. Every hypothesis of `dichotomy` holds for
`KnifeBounded.witnessX` under `KnifeSpread.witnessμ` (`hXm`, `hX`,
`hid`, `hc` with `c = 1` and `hne` from stage 628), the headline is
applied by name, and since the mean is `0` its recurrence side holds:
almost surely, for every `δ > 0`, `|S_n| < δ` at arbitrarily late
dates. -/
theorem dichotomy_witness :
    (∀ᵐ ω ∂KnifeSpread.witnessμ, ∀ δ : ℝ, 0 < δ → ∀ m, ∃ n, m ≤ n ∧
      |KnifeWindow.S id KnifeBounded.witnessX n ω| < δ) ∧
    ∫ x, KnifeBounded.witnessX 0 x ∂KnifeSpread.witnessμ = 0 :=
  ⟨(dichotomy KnifeBounded.witnessX_measurable KnifeBounded.witnessX_indep
      KnifeBounded.witnessX_ident (c := 1) KnifeBounded.witnessX_bound
      KnifeBounded.witnessX_ne).2 KnifeBounded.witnessX_mean,
    KnifeBounded.witnessX_mean⟩

/-- NEGATIVE. The same measure `KnifeSpread.witnessμ`, bound `c = 1` and
one-period `±1` law as the witness, with `hXm`, `hid`, `hc` and `hne`
retained for `corrX`, but the named hypothesis `hX : iIndepFun X μ` of
`dichotomy` is dropped: `corrX 0` and `corrX 1` are the same function,
so the event that both equal `1` has probability `1 / 2`, not
`(1 / 2) * (1 / 2)`. The dichotomy itself fails: the mean is `0`, yet
`|S n x| = n` on every path, so recurrence within `1 / 2` after date
`1` never happens. -/
theorem dichotomy_hX_drop_NEGATIVE :
    (∀ i, Measurable (corrX i)) ∧
      (∀ i, IdentDistrib (corrX i) (corrX 0)
        KnifeSpread.witnessμ KnifeSpread.witnessμ) ∧
      (∀ i x, |corrX i x| ≤ 1) ∧
      0 < KnifeSpread.witnessμ {x | corrX 0 x ≠ 0} ∧
      ¬ iIndepFun corrX KnifeSpread.witnessμ ∧
      ¬ ((∀ᵐ ω ∂KnifeSpread.witnessμ, ∀ δ : ℝ, 0 < δ → ∀ m, ∃ n, m ≤ n ∧
            |KnifeWindow.S id corrX n ω| < δ) ↔
          ∫ x, corrX 0 x ∂KnifeSpread.witnessμ = 0) := by
  have hm : ∀ i, Measurable (corrX i) :=
    fun _ => (measurable_of_countable _).comp (measurable_pi_apply 0)
  have hid : ∀ i, IdentDistrib (corrX i) (corrX 0)
      KnifeSpread.witnessμ KnifeSpread.witnessμ :=
    fun _ => IdentDistrib.refl (hm 0).aemeasurable
  have hc : ∀ i x, |corrX i x| ≤ 1 := by
    intro i x
    unfold corrX
    generalize x 0 = s
    fin_cases s <;> norm_num
  have hne : 0 < KnifeSpread.witnessμ {x | corrX 0 x ≠ 0} := by
    have hset : {x : ℕ → Fin 2 | corrX 0 x ≠ 0} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, corrX]
      generalize x 0 = s
      fin_cases s <;> norm_num
    rw [hset]
    simp
  have hmean : ∫ x, corrX 0 x ∂KnifeSpread.witnessμ = 0 := by
    have h := KnifeSpread.witness_integral (![-1, 1] : Fin 2 → ℝ)
    norm_num at h
    simpa [corrX] using h
  have hprob : KnifeSpread.witnessμ (corrX 0 ⁻¹' {1}) = 1 / 2 := by
    have hset : corrX 0 ⁻¹' {(1 : ℝ)} = (fun x : ℕ → Fin 2 => x 0) ⁻¹' {1} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, corrX]
      generalize x 0 = s
      fin_cases s <;> norm_num
    rw [hset, ← MeasureTheory.Measure.map_apply (measurable_pi_apply 0)
      (measurableSet_singleton 1)]
    show MeasureTheory.Measure.map (fun x : ℕ → Fin 2 => x 0)
        KnifeSpread.witnessμ {1} = 1 / 2
    unfold KnifeSpread.witnessμ
    rw [MeasureTheory.Measure.infinitePi_map_eval,
      MeasureTheory.Measure.uniformOfFinset_apply_singleton]
    simp [one_div]
  refine ⟨hm, hid, hc, hne, fun hX => ?_, fun hiff => ?_⟩
  · have hindep := (hX.indepFun (show (0 : ℕ) ≠ 1 by norm_num)).measure_inter_preimage_eq_mul
      {1} {1} (measurableSet_singleton 1) (measurableSet_singleton 1)
    have hinter : corrX 0 ⁻¹' {(1 : ℝ)} ∩ corrX 1 ⁻¹' {(1 : ℝ)}
        = corrX 0 ⁻¹' {(1 : ℝ)} := by
      ext x
      simp [corrX]
    have hprob1 : KnifeSpread.witnessμ (corrX 1 ⁻¹' {1}) = 1 / 2 := hprob
    rw [hinter, hprob, hprob1] at hindep
    have h2 := congrArg ENNReal.toReal hindep
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat] at h2
    norm_num at h2
  · have hrec := hiff.2 hmean
    obtain ⟨x, hx⟩ := hrec.exists
    obtain ⟨n, hn1, hnlt⟩ := hx (1 / 2) (by norm_num) 1
    have hS : KnifeWindow.S id corrX n x
        = n * (![-1, 1] : Fin 2 → ℝ) (x 0) := by
      simp [KnifeWindow.S, corrX, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have hf : |(![-1, 1] : Fin 2 → ℝ) (x 0)| = 1 := by
      generalize x 0 = s
      fin_cases s <;> norm_num
    rw [hS, abs_mul, hf, mul_one, abs_of_nonneg (Nat.cast_nonneg n)] at hnlt
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith

end KnifeDichotomy

end

#print axioms KnifeDichotomy.escape
#print axioms KnifeDichotomy.dichotomy
#print axioms KnifeDichotomy.dichotomy_witness
#print axioms KnifeDichotomy.dichotomy_hX_drop_NEGATIVE
