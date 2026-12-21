import LargeHousehold

/-! Stage 715: how far the saving rate moves under small price impact (708's open item).

708: with linear price impact (gross return `2 − (1−κ)W`), the optimal consumption rate depends on wealth. Here the
size of that dependence is bounded: the rate moves at most linearly in the impact.

(i)   `exists_opt`: an optimal rate exists at every wealth (continuous objective on `[0, 1]`).
(ii)  `rate_band`: for `0 < W ≤ 1`, every optimal rate satisfies `1/2 ≤ κ* ≤ 1/2 + W/8`. The price-taking rate is
      `1/2` (log utility, one period), so the large household's rate differs from it by at most `W/8`.
      Lower bound: swapping `κ` for `1 − κ` gains `W³ κ(1−κ)(1−2κ) > 0` when `κ < 1/2`. Upper bound: the objective
      is concave in `κ` and already falling at `1/2 + W/8`.

So homotheticity (695) fails under price impact (708), but only to first order in the impact: as `W → 0` the
optimal rate returns to the price-taking rate.
Not claimed: general utility, general impact functions, multiple periods.
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open Set

namespace ImpactBound
open LargeHousehold

lemma obj_eq (W κ : ℝ) : obj W κ = W ^ 2 * (κ * (1 - κ) * (2 - (1 - κ) * W)) := by unfold obj; ring

/-- (i) An optimal rate exists. -/
theorem exists_opt (W : ℝ) : ∃ κ ∈ Icc (0 : ℝ) 1, ∀ κ' ∈ Icc (0 : ℝ) 1, obj W κ' ≤ obj W κ := by
  obtain ⟨κ, hκ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (by unfold obj; fun_prop : Continuous (obj W)).continuousOn
  exact ⟨κ, hκ, fun κ' hκ' => hmax hκ'⟩

/-- (ii) The optimal rate lies within `W/8` above the price-taking rate. -/
theorem rate_band {W κ : ℝ} (hW0 : 0 < W) (hW1 : W ≤ 1) (hκ : κ ∈ Icc (0 : ℝ) 1)
    (hopt : ∀ κ' ∈ Icc (0 : ℝ) 1, obj W κ' ≤ obj W κ) : 1 / 2 ≤ κ ∧ κ ≤ 1 / 2 + W / 8 := by
  obtain ⟨h0, h1⟩ := hκ
  have hW2 : 0 < W ^ 2 := by positivity
  constructor
  · by_contra hlt
    push Not at hlt
    rcases eq_or_lt_of_le h0 with h | h
    · have a := hopt (1 / 2) ⟨by norm_num, by norm_num⟩
      rw [obj_eq, obj_eq, ← h] at a
      have : 0 < W ^ 2 * (1 / 2 * (1 - 1 / 2) * (2 - (1 - 1 / 2) * W)) :=
        mul_pos hW2 (by nlinarith)
      linarith
    · have a := hopt (1 - κ) ⟨by linarith, by linarith⟩
      rw [obj_eq, obj_eq] at a
      have key : W ^ 2 * ((1 - κ) * (1 - (1 - κ)) * (2 - (1 - (1 - κ)) * W)) -
          W ^ 2 * (κ * (1 - κ) * (2 - (1 - κ) * W)) = W ^ 3 * (κ * (1 - κ) * (1 - 2 * κ)) := by ring
      have hp : 0 < κ * (1 - κ) * (1 - 2 * κ) := mul_pos (mul_pos h (by linarith)) (by linarith)
      have : 0 < W ^ 3 * (κ * (1 - κ) * (1 - 2 * κ)) := mul_pos (by positivity) hp
      linarith
  · by_contra hlt
    push Not at hlt
    obtain ⟨k0, hk0⟩ : ∃ k0 : ℝ, k0 = 1 / 2 + W / 8 := ⟨_, rfl⟩
    rw [← hk0] at hlt
    have a := hopt k0 ⟨by rw [hk0]; positivity, by rw [hk0]; linarith⟩
    rw [obj_eq, obj_eq] at a
    have hB0 : (2 - W) + (2 * W - 2) * (2 * k0) - 3 * W * k0 ^ 2 < 0 := by
      have e : (2 - W) + (2 * W - 2) * (2 * k0) - 3 * W * k0 ^ 2 =
          -W / 4 + W ^ 2 / 8 - 3 * W ^ 3 / 64 := by rw [hk0]; ring
      rw [e]
      have : W * W ≤ W * 1 := mul_le_mul_of_nonneg_left hW1 hW0.le
      have : 0 < W ^ 3 := by positivity
      nlinarith
    have hk0p : 0 ≤ k0 := by rw [hk0]; positivity
    have hBk : (2 - W) + (2 * W - 2) * (κ + k0) - W * (κ ^ 2 + κ * k0 + k0 ^ 2) < 0 := by
      have e : (2 - W) + (2 * W - 2) * (κ + k0) - W * (κ ^ 2 + κ * k0 + k0 ^ 2) =
          ((2 - W) + (2 * W - 2) * (2 * k0) - 3 * W * k0 ^ 2) +
            (κ - k0) * ((2 * W - 2) - W * (κ + 2 * k0)) := by ring
      have hn : (2 * W - 2) - W * (κ + 2 * k0) ≤ 0 := by
        have := mul_nonneg hW0.le (show 0 ≤ κ + 2 * k0 by linarith)
        linarith
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ κ - k0 by linarith) hn
      linarith
    have e2 : W ^ 2 * (κ * (1 - κ) * (2 - (1 - κ) * W)) - W ^ 2 * (k0 * (1 - k0) * (2 - (1 - k0) * W)) =
        W ^ 2 * ((κ - k0) * ((2 - W) + (2 * W - 2) * (κ + k0) - W * (κ ^ 2 + κ * k0 + k0 ^ 2))) := by
      ring
    have : W ^ 2 * ((κ - k0) * ((2 - W) + (2 * W - 2) * (κ + k0) - W * (κ ^ 2 + κ * k0 + k0 ^ 2))) < 0 :=
      mul_neg_of_pos_of_neg hW2 (mul_neg_of_pos_of_neg (by linarith) hBk)
    linarith

/-! ## Concrete witness and NEGATIVE for `rate_band`

The objective `obj` of 708 at wealth `W = 1`: `exists_opt`
supplies an optimal rate `κ ∈ [0, 1]`, `rate_band` applied by
name puts it in `[1 / 2, 1 / 2 + 1 / 8]`, and `obj_eq` evaluates
the objective at the price-taking rate: `obj 1 (1 / 2) = 3 / 8`.
The NEGATIVE keeps the same objective and retains `hW1`, `hκ`
and optimality `hopt`, but takes `W = 0` and `κ = 0`, dropping
the named hypothesis `hW0 : 0 < W`; at `W = 0` the objective is
identically `0`, so `κ = 0` is optimal, yet `1 / 2 ≤ κ` fails,
so the band conclusion fails. -/

/-- Non-vacuity witness: at `W = 1` an optimal rate exists,
`rate_band` applied by name puts it in `[1 / 2, 1 / 2 + 1 / 8]`,
and `obj 1 (1 / 2) = 3 / 8`. -/
theorem rate_band_witness :
    (∃ κ ∈ Icc (0 : ℝ) 1, (∀ κ' ∈ Icc (0 : ℝ) 1, obj 1 κ' ≤ obj 1 κ) ∧
      1 / 2 ≤ κ ∧ κ ≤ 1 / 2 + 1 / 8) ∧
    obj 1 (1 / 2) = 3 / 8 := by
  obtain ⟨κ, hκ, hopt⟩ := exists_opt 1
  refine ⟨⟨κ, hκ, hopt, rate_band (W := 1) (κ := κ) (by norm_num) le_rfl hκ hopt⟩, ?_⟩
  rw [obj_eq]
  norm_num

/-- NEGATIVE: the same objective at `W = 0` with rate `κ = 0`.
`hW1`, `hκ` and optimality `hopt` are retained, the named
hypothesis `hW0 : 0 < W` is dropped, and `1 / 2 ≤ κ` fails, so
the band conclusion fails. -/
theorem rate_band_hW0_drop_NEGATIVE :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
    (∀ κ' ∈ Icc (0 : ℝ) 1, obj 0 κ' ≤ obj 0 0) ∧
    ¬ (0 < (0 : ℝ)) ∧ ¬ (1 / 2 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 / 2 + 0 / 8) := by
  refine ⟨zero_le_one, ⟨le_rfl, zero_le_one⟩, fun κ' _hκ' => ?_, by norm_num,
    fun h => by
      have h1 := h.1
      norm_num at h1⟩
  rw [obj_eq, obj_eq]
  norm_num

end ImpactBound

end

#print axioms ImpactBound.exists_opt
#print axioms ImpactBound.rate_band
#print axioms ImpactBound.rate_band_witness
#print axioms ImpactBound.rate_band_hW0_drop_NEGATIVE
