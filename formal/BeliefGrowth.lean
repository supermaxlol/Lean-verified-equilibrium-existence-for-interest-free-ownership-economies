import Mathlib

/-! Stage 528: exact growth with different beliefs, under log utility.

**Status: PARTIAL.**

Stage 522 bounds growth when beliefs differ. Here, in a log-utility market for state-contingent payoffs, the growth
is exact. Household `h` saves `S h`, has belief `π h`, and keeps fraction `b h` of next-period wealth as savings.
With log utility each household spreads savings across states in proportion to its belief divided by price, so
next-period wealth is `W h s = R s · S h · π h s / P s`, where `P s = ∑ S k π k s / ∑ S k` is the wealth-weighted
belief.

(i) `clears`: next-period wealth adds up to `R s · ∑ S`.
(ii) `growth_exact`: total savings next period are `R s · ∑ b h S h π h s / P s`, exactly.
(iii) `growth_common`: with a common saving fraction `b`, growth is exactly `b R s`, whatever the beliefs.
(iv) `growth_between`: growth lies between `R s · min b` and `R s · max b`.
(v) `share_update`: wealth shares move by the ratio of a household's belief to the weighted belief.

Limits: the log-utility portfolio rule is taken as the model here, not derived from stage 522's economy, and
linking the two is open. -/
noncomputable section
open scoped BigOperators

namespace BeliefGrowth

variable {Hh Sx : Type*} [Fintype Hh]

/-- Wealth-weighted belief. -/
def P (S : Hh → ℝ) (π : Hh → Sx → ℝ) (s : Sx) : ℝ := (∑ k, S k * π k s) / ∑ k, S k

/-- Next-period wealth. -/
def W (R : Sx → ℝ) (S : Hh → ℝ) (π : Hh → Sx → ℝ) (h : Hh) (s : Sx) : ℝ :=
  R s * S h * π h s / P S π s

variable {S : Hh → ℝ} {π : Hh → Sx → ℝ}

theorem P_pos (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) [Nonempty Hh] (s : Sx) :
    0 < P S π s :=
  div_pos (Finset.sum_pos (fun k _ => mul_pos (hS k) (hπ k s)) Finset.univ_nonempty)
    (Finset.sum_pos (fun k _ => hS k) Finset.univ_nonempty)

/-- (i) Next-period wealth adds up. -/
theorem clears [Nonempty Hh] (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (R : Sx → ℝ)
    (s : Sx) : ∑ h, W R S π h s = R s * ∑ h, S h := by
  have hA : 0 < ∑ k, S k := Finset.sum_pos (fun k _ => hS k) Finset.univ_nonempty
  have hB : 0 < ∑ k, S k * π k s :=
    Finset.sum_pos (fun k _ => mul_pos (hS k) (hπ k s)) Finset.univ_nonempty
  unfold W P
  rw [← Finset.sum_div]
  have e : ∑ h, R s * S h * π h s = R s * ∑ h, S h * π h s := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by ring
  rw [e]
  field_simp

/-- (ii) Exact growth of total savings. -/
theorem growth_exact (R : Sx → ℝ) (bh : Hh → ℝ) (s : Sx) :
    ∑ h, bh h * W R S π h s = R s * (∑ h, bh h * S h * π h s) / P S π s := by
  unfold W
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun h _ => by ring

/-- (iii) A common saving fraction gives growth `b R s`. -/
theorem growth_common [Nonempty Hh] (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s)
    (R : Sx → ℝ) (c : ℝ) (s : Sx) :
    ∑ h, c * W R S π h s = c * R s * ∑ h, S h := by
  rw [← Finset.mul_sum, clears hS hπ R s]; ring

/-- (iv) Growth lies between the smallest and largest saving fractions. -/
theorem growth_between [Nonempty Hh] (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s)
    {R : Sx → ℝ} (hR : ∀ s, 0 ≤ R s) {bh : Hh → ℝ} {lo hi : ℝ} (hlo : ∀ h, lo ≤ bh h)
    (hhi : ∀ h, bh h ≤ hi) (s : Sx) :
    lo * (R s * ∑ h, S h) ≤ ∑ h, bh h * W R S π h s ∧
      ∑ h, bh h * W R S π h s ≤ hi * (R s * ∑ h, S h) := by
  have hW : ∀ h, 0 ≤ W R S π h s := fun h =>
    div_nonneg (mul_nonneg (mul_nonneg (hR s) (hS h).le) (hπ h s).le) (P_pos hS hπ s).le
  rw [← clears hS hπ R s, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hlo h) (hW h),
    Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hhi h) (hW h)⟩

/-- (v) Wealth shares move by belief relative to the weighted belief. -/
theorem share_update [Nonempty Hh] (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) {R : Sx → ℝ}
    (hR : ∀ s, 0 < R s) (h : Hh) (s : Sx) :
    W R S π h s / ∑ k, W R S π k s = (S h / ∑ k, S k) * (π h s / P S π s) := by
  have hA : 0 < ∑ k, S k := Finset.sum_pos (fun k _ => hS k) Finset.univ_nonempty
  rw [clears hS hπ R s]
  unfold W
  have := P_pos hS hπ s
  have := hR s
  field_simp

/-- Witness: two households saving `1` and `2`, beliefs `(1/2,1/2)` and
`(1/4,3/4)`, returns `(2,3)`, saving fractions `(1/4,1/2)` between `1/4` and
`1/2` in state `0`; `growth_between` applies. -/
theorem growth_between_witness :
    ∃ (S : Fin 2 → ℝ) (π : Fin 2 → Fin 2 → ℝ) (R bh : Fin 2 → ℝ) (lo hi : ℝ) (s : Fin 2),
      (∀ h, 0 < S h) ∧ (∀ h s, 0 < π h s) ∧ (∀ s, 0 ≤ R s) ∧
      (∀ h, lo ≤ bh h) ∧ (∀ h, bh h ≤ hi) ∧
      lo * (R s * ∑ h, S h) ≤ ∑ h, bh h * W R S π h s ∧
      ∑ h, bh h * W R S π h s ≤ hi * (R s * ∑ h, S h) := by
  refine ⟨![1, 2], ![![1 / 2, 1 / 2], ![1 / 4, 3 / 4]], ![2, 3], ![1 / 4, 1 / 2], 1 / 4, 1 / 2, 0,
    fun h => by fin_cases h <;> norm_num,
    fun h s => by fin_cases h <;> fin_cases s <;> norm_num,
    fun s => by fin_cases s <;> norm_num,
    fun h => by fin_cases h <;> norm_num,
    fun h => by fin_cases h <;> norm_num, ?_⟩
  exact growth_between (fun h => by fin_cases h <;> norm_num)
    (fun h s => by fin_cases h <;> fin_cases s <;> norm_num)
    (fun s => by fin_cases s <;> norm_num)
    (fun h => by fin_cases h <;> norm_num)
    (fun h => by fin_cases h <;> norm_num) 0

/-- NEGATIVE: dropping the named hypothesis `hlo` (`lo` below every saving
fraction) by taking `lo = 1` in the same economy, the lower growth bound
fails: it would require `6 ≤ 9 / 4`. -/
theorem growth_between_NEGATIVE :
    ∃ (S : Fin 2 → ℝ) (π : Fin 2 → Fin 2 → ℝ) (R bh : Fin 2 → ℝ) (lo hi : ℝ) (s : Fin 2),
      (∀ h, 0 < S h) ∧ (∀ h s, 0 < π h s) ∧ (∀ s, 0 ≤ R s) ∧
      ¬ (∀ h, lo ≤ bh h) ∧ (∀ h, bh h ≤ hi) ∧
      ¬ lo * (R s * ∑ h, S h) ≤ ∑ h, bh h * W R S π h s := by
  refine ⟨![1, 2], ![![1 / 2, 1 / 2], ![1 / 4, 3 / 4]], ![2, 3], ![1 / 4, 1 / 2], 1, 1 / 2, 0,
    fun h => by fin_cases h <;> norm_num,
    fun h s => by fin_cases h <;> fin_cases s <;> norm_num,
    fun s => by fin_cases s <;> norm_num,
    fun h => by have := h 0; norm_num at this,
    fun h => by fin_cases h <;> norm_num, ?_⟩
  norm_num [W, P, Fin.sum_univ_two]

end BeliefGrowth

end

#print axioms BeliefGrowth.clears
#print axioms BeliefGrowth.growth_exact
#print axioms BeliefGrowth.growth_common
#print axioms BeliefGrowth.growth_between
#print axioms BeliefGrowth.share_update
#print axioms BeliefGrowth.growth_between_witness
#print axioms BeliefGrowth.growth_between_NEGATIVE
