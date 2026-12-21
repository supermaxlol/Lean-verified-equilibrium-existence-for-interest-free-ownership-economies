import FailurePricing

/-! Stage 558: the price of a risky project rises with its success probability.

Stage 556 finds a clearing price `q ∈ (0, π X)` for a project that fails with probability `1 − π`. Here:

(i) `clear_iff`: `a* = 1` exactly when `h π q = q (X − q) − W (π X − q) = 0`.
(ii) `price_rises`: if `π < π'` and `q`, `q'` clear at `π`, `π'` (each below its expected payoff), then `q < q'`:
     a safer project sells for more.

Status: PROVED for stage 556's economy (one project, log utility, representative household). -/
noncomputable section
open Set

namespace PriceMonotone
open FailurePricing

/-- Clearing gap. -/
def gap (π W X q : ℝ) : ℝ := q * (X - q) - W * (π * X - q)

/-- (i) Clearing in terms of the gap. -/
theorem clear_iff {π W X q : ℝ} (hq : 0 < q) (hXq : q < X) :
    astar π W X q = 1 ↔ gap π W X q = 0 := by
  have : 0 < q * (X - q) := mul_pos hq (by linarith)
  unfold astar gap
  rw [div_eq_one_iff_eq this.ne']
  constructor <;> intro h <;> linarith

/-- (ii) Higher success probability, higher clearing price. -/
theorem price_rises {π π' W X q q' : ℝ} (hW : 0 < W) (hX : 0 < X) (hππ : π < π')
    (hq : 0 < q) (hqπ : q < π * X) (_hq' : 0 < q') (hqπ' : q' < π' * X)
    (h : gap π W X q = 0) (h' : gap π' W X q' = 0) (hπ' : π' < 1) : q < q' := by
  by_contra hle
  push Not at hle
  have hneg : gap π' W X q < 0 := by
    have : gap π' W X q = gap π W X q - W * (π' - π) * X := by unfold gap; ring
    rw [this, h]; nlinarith [mul_pos hW (sub_pos.2 hππ)]
  have hπ0 : 0 < π := by
    by_contra hc; push Not at hc; nlinarith
  have hend : 0 < gap π' W X (π' * X) := by
    have e : gap π' W X (π' * X) = (π' * X) * (X * (1 - π')) := by unfold gap; ring
    rw [e]
    exact mul_pos (mul_pos (by linarith) hX) (mul_pos hX (by linarith))
  have hqX : q < π' * X := by nlinarith
  have chord : (π' * X - q') * gap π' W X q
      = (π' * X - q) * gap π' W X q' + (q - q') * gap π' W X (π' * X)
        + (π' * X - q') * (q - q') * (π' * X - q) := by unfold gap; ring
  rw [h'] at chord
  have h1 : 0 < π' * X - q' := by linarith
  have h2 : 0 ≤ (q - q') * gap π' W X (π' * X) := mul_nonneg (by linarith) hend.le
  have h3 : 0 ≤ (π' * X - q') * (q - q') * (π' * X - q) :=
    mul_nonneg (mul_nonneg h1.le (by linarith)) (by linarith)
  nlinarith [mul_neg_of_pos_of_neg h1 hneg]

theorem gap_half : gap (1 / 2) 2 4 (3 - Real.sqrt 5) = 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold gap
  linear_combination -h5

theorem gap_three_quarter : gap (3 / 4) 2 4 (3 - Real.sqrt 3) = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold gap
  linear_combination -h3

theorem sqrt5_bounds : 1 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)⟩

theorem sqrt3_bounds : 0 < Real.sqrt 3 ∧ Real.sqrt 3 < 3 :=
  ⟨Real.sqrt_pos.2 (by norm_num), Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)⟩

/-- Witness for `price_rises`: wealth `2`, payoff `4`, clearing prices
`3 - √5` at success probability `1 / 2` and `3 - √3` at `3 / 4` (both gaps
checked); the safer project sells for more. -/
theorem price_rises_witness : 3 - Real.sqrt 5 < 3 - Real.sqrt 3 := by
  refine price_rises (π := 1 / 2) (π' := 3 / 4) (W := 2) (X := 4)
    (q := 3 - Real.sqrt 5) (q' := 3 - Real.sqrt 3)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ gap_half gap_three_quarter
    (by norm_num)
  · linarith [sqrt5_bounds.2]
  · linarith [sqrt5_bounds.1]
  · linarith [sqrt3_bounds.2]
  · have h : 0 < Real.sqrt 3 := sqrt3_bounds.1
    linarith

/-- NEGATIVE for `price_rises`, dropping the named hypothesis `hππ` (`π < π'`)
in the same model with the probabilities swapped: both prices still clear, but
the price at the higher probability is not below the price at the lower. -/
theorem price_rises_NEGATIVE :
    ¬ (3 / 4 : ℝ) < 1 / 2 ∧ gap (3 / 4) 2 4 (3 - Real.sqrt 3) = 0 ∧
      gap (1 / 2) 2 4 (3 - Real.sqrt 5) = 0 ∧ ¬ 3 - Real.sqrt 3 < 3 - Real.sqrt 5 := by
  refine ⟨by norm_num, gap_three_quarter, gap_half, ?_⟩
  have h : Real.sqrt 3 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end PriceMonotone

end

#print axioms PriceMonotone.clear_iff
#print axioms PriceMonotone.price_rises
#print axioms PriceMonotone.price_rises_witness
#print axioms PriceMonotone.price_rises_NEGATIVE
