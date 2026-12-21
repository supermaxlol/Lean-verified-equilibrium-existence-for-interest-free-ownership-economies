import WealthSplit
import CorrelatedCRRA

/-! Stage 599: CRRA correlated failure pricing with households of different wealth.

Stage 598 prices correlated projects for one representative CRRA household (`c^e / e`, `e = 1 − γ`). Here there are
households of any wealth `w > 0` (total `W`) with the same `γ` and the same beliefs. Because CRRA utility is
homothetic, `(λ x)^e / e = λ^e · x^e / e`, and final wealth scales (stage 596 `scale`), so at the stage 598 prices:

(i)  `split_optimal`: holding the fraction `w/W` of every project is optimal for a household of wealth `w`.
(ii) with `WealthSplit.split_clears`, these fractions sum to one: every market clears.

So the CRRA prices, the covariance formula and the aggregate discount of stage 598 hold when ownership is spread over
households of any wealth. Status: PARTIAL. Integrated and compiled in the library. Different `γ` across households and
different beliefs with incomplete markets remain OPEN. -/
noncomputable section
open Finset

namespace CRRASplit
open CorrelatedFailure CorrelatedCRRA

variable {S J : Type*} [Fintype S] [Fintype J]

/-- (i) Holding the wealth share of every project is optimal for every CRRA household. -/
theorem split_optimal {pr : S → ℝ} {W e m : ℝ} {X : J → S → ℝ} (hp : ∀ s, 0 ≤ pr s) (he1 : e < 1)
    (he0 : e ≠ 0) (hW : 0 < W) (hc : ∀ s, 0 < m + D X s) {s0 : S} (h0p : 0 < pr s0)
    (hr : psi pr W X e m = 0) {w : ℝ} (hw : 0 < w) {b : J → ℝ}
    (hb : ∀ s, 0 < wealth w (priceC pr X e m) X b s) :
    UC pr w (priceC pr X e m) X e b ≤ UC pr w (priceC pr X e m) X e (fun _ => w / W) := by
  set q := priceC pr X e m with hq
  have hl : 0 < w / W := div_pos hw hW
  have hs : ∀ (a : J → ℝ) s, wealth w q X a s = (w / W) * wealth W q X (fun j => a j / (w / W)) s :=
    fun a s => WealthSplit.scale hW hw q X a s
  have hpos : ∀ (a : J → ℝ), (∀ s, 0 < wealth w q X a s) →
      ∀ s, 0 < wealth W q X (fun j => a j / (w / W)) s := by
    intro a ha s
    have := ha s
    rw [hs a s] at this
    exact (mul_pos_iff_of_pos_left hl).mp this
  have hU : ∀ (a : J → ℝ), (∀ s, 0 < wealth W q X (fun j => a j / (w / W)) s) →
      UC pr w q X e a = (w / W) ^ e * UC pr W q X e (fun j => a j / (w / W)) := by
    intro a ha
    unfold UC
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [hs a s, Real.mul_rpow hl.le (ha s).le]
    ring
  have hone : (fun j : J => (fun _ : J => w / W) j / (w / W)) = fun _ => 1 :=
    funext fun _ => div_self hl.ne'
  have h1pos : ∀ s, 0 < wealth W q X (fun j => (fun _ : J => w / W) j / (w / W)) s := by
    intro s; rw [hone, hq, wealth_one hp hc h0p hr s]; exact hc s
  rw [hU b (hpos b hb), hU _ h1pos, hone]
  have := optimal hp he1 he0 hc h0p hr (hpos b hb)
  rw [← hq] at this
  exact mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hl.le e)

/-! ## Concrete witness and NEGATIVE

Two states with probabilities `![1/4, 3/4]`, one project paying
`![0, 3]`, representative wealth `W = 28/19`, cash `m = 1` (a root
of the stage-598 clearing equation at `e = -1`) and household wealth
`w = 14/19`. The NEGATIVE keeps the same probabilities, changes the
payoff to `![0, 4]` with `W = w = 19/4`, `m = 1`, and drops the
named hypothesis `he1 : e < 1` of `split_optimal` by taking `e = 2`,
where utility is convex and the wealth share is not optimal. -/

/-- Non-vacuity witness. Every hypothesis of `split_optimal` holds
for the concrete model, including the clearing root `psi ... 1 = 0`,
and `split_optimal` is applied by name. -/
theorem split_optimal_witness :
    UC (![1 / 4, 3 / 4] : Fin 2 → ℝ) (14 / 19)
        (priceC (![1 / 4, 3 / 4] : Fin 2 → ℝ)
          ((fun _ s => ![(0 : ℝ), 3] s) : Fin 1 → Fin 2 → ℝ) (-1) 1)
        ((fun _ s => ![(0 : ℝ), 3] s) : Fin 1 → Fin 2 → ℝ) (-1)
        (fun _ => 0)
      ≤ UC (![1 / 4, 3 / 4] : Fin 2 → ℝ) (14 / 19)
        (priceC (![1 / 4, 3 / 4] : Fin 2 → ℝ)
          ((fun _ s => ![(0 : ℝ), 3] s) : Fin 1 → Fin 2 → ℝ) (-1) 1)
        ((fun _ s => ![(0 : ℝ), 3] s) : Fin 1 → Fin 2 → ℝ) (-1)
        (fun _ => 14 / 19 / (28 / 19)) := by
  have hp : ∀ s : Fin 2, (0 : ℝ) ≤ (![1 / 4, 3 / 4] : Fin 2 → ℝ) s :=
    fun s => by fin_cases s <;> norm_num
  have hc : ∀ s : Fin 2,
      (0 : ℝ) < 1 + D ((fun _ s => ![(0 : ℝ), 3] s) : Fin 1 → Fin 2 → ℝ) s :=
    fun s => by fin_cases s <;> norm_num [D]
  have hr : psi (![1 / 4, 3 / 4] : Fin 2 → ℝ) (28 / 19)
      ((fun _ s => ![(0 : ℝ), 3] s) : Fin 1 → Fin 2 → ℝ) (-1) 1 = 0 := by
    unfold psi g D
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (-1 : ℝ) - 1 = -2 by norm_num]
    norm_num [Real.rpow_neg, Real.rpow_two]
  exact split_optimal hp (by norm_num) (by norm_num) (by norm_num) hc
    (s0 := 0) (by norm_num) hr (w := 14 / 19) (by norm_num)
    (b := fun _ => 0) (fun s => by unfold wealth; simp)

/-- NEGATIVE. The same probabilities with payoff `![0, 4]`,
`W = w = 19/4`, `m = 1`, dropping the named hypothesis
`he1 : e < 1` of `split_optimal` by taking `e = 2`; the probability,
`he0`, wealth, consumption, root, household-wealth and
positive-wealth hypotheses are retained. The price is `15/4`, so
holding nothing gives utility `361/32` while the wealth share
(holding one share, final wealth `1` and `5`) gives `19/2 < 361/32`:
the optimality conclusion fails. -/
theorem split_optimal_he1_drop_NEGATIVE :
    (∀ s : Fin 2, (0 : ℝ) ≤ (![1 / 4, 3 / 4] : Fin 2 → ℝ) s) ∧
      (2 : ℝ) ≠ 0 ∧ (0 : ℝ) < 19 / 4 ∧
      (∀ s : Fin 2,
        (0 : ℝ) < 1 + D ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) s) ∧
      (0 : ℝ) < (![1 / 4, 3 / 4] : Fin 2 → ℝ) (0 : Fin 2) ∧
      psi (![1 / 4, 3 / 4] : Fin 2 → ℝ) (19 / 4)
        ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) 2 1 = 0 ∧
      (0 : ℝ) < 19 / 4 ∧
      (∀ s : Fin 2, (0 : ℝ) < wealth (19 / 4)
        (priceC (![1 / 4, 3 / 4] : Fin 2 → ℝ)
          ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) 2 1)
        ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) (fun _ => 0) s) ∧
      ¬ (2 : ℝ) < 1 ∧
      ¬ UC (![1 / 4, 3 / 4] : Fin 2 → ℝ) (19 / 4)
          (priceC (![1 / 4, 3 / 4] : Fin 2 → ℝ)
            ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) 2 1)
          ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) 2
          (fun _ => 0)
        ≤ UC (![1 / 4, 3 / 4] : Fin 2 → ℝ) (19 / 4)
          (priceC (![1 / 4, 3 / 4] : Fin 2 → ℝ)
            ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) 2 1)
          ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) 2
          (fun _ => 19 / 4 / (19 / 4)) := by
  have hq : priceC (![1 / 4, 3 / 4] : Fin 2 → ℝ)
      ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) 2 1 0 = 15 / 4 := by
    unfold priceC g D
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    norm_num
  have hr : psi (![1 / 4, 3 / 4] : Fin 2 → ℝ) (19 / 4)
      ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) 2 1 = 0 := by
    unfold psi g D
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    norm_num
  refine ⟨fun s => by fin_cases s <;> norm_num, by norm_num, by norm_num,
    fun s => by fin_cases s <;> norm_num [D], by norm_num, hr, by norm_num,
    fun s => by unfold wealth; simp, by norm_num, ?_⟩
  have hUC0 : UC (![1 / 4, 3 / 4] : Fin 2 → ℝ) (19 / 4)
      (priceC (![1 / 4, 3 / 4] : Fin 2 → ℝ)
        ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) 2 1)
      ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) 2
      (fun _ => 0) = 361 / 32 := by
    unfold UC wealth
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.rpow_two]
    norm_num
  have hUC1 : UC (![1 / 4, 3 / 4] : Fin 2 → ℝ) (19 / 4)
      (priceC (![1 / 4, 3 / 4] : Fin 2 → ℝ)
        ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) 2 1)
      ((fun _ s => ![(0 : ℝ), 4] s) : Fin 1 → Fin 2 → ℝ) 2
      (fun _ => 19 / 4 / (19 / 4)) = 19 / 2 := by
    unfold UC wealth
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.rpow_two, hq]
    norm_num
  rw [hUC0, hUC1]
  norm_num

end CRRASplit

end

#print axioms CRRASplit.split_optimal
#print axioms CRRASplit.split_optimal_witness
#print axioms CRRASplit.split_optimal_he1_drop_NEGATIVE
