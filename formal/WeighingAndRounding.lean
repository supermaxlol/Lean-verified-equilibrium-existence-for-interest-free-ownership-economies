/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ContradictionUncertaintyAndAbstention1935
import StochasticExecutionSemantics1941

/-!
# Weights of sources, rounding, and drawing a token

Stage 1935 counts how many sources support a claim. It has no weights. Stages 1924 and 1941
round one number down and draw by a remainder. They leave open what rounding does to a
result and what the draw's chances are.

## Results

- `weights_are_right` (**PROVED**): sources that err independently, each right with a known
  chance. The odds that a claim is true, given what all of them say, are the odds before
  times one factor for each source. So the right weight of a source is the logarithm of
  its odds of being right, and adding weights is all there is to it.
- `sure_enough` (**PROVED**): concluding only above a chance `q` is a threshold on the sum of
  weights.
- `rounded_sum` (**PROVED**): rounding every product of a sum, each by at most `ε`, moves the
  sum by at most `ε` times the number of terms.
- `same_choice` (**PROVED**): a choice of the highest score is the same after rounding when
  it leads by more than twice the error.
- `draw_chance` (**PROVED**): draw one of `N` equally likely seeds, and give token `i` the
  seeds in its own block of `m i`. Its chance is `m i / N` exactly. Blocks made by rounding
  chances down miss each by less than one part in `N`.

## NEGATIVE

- `heads_NEGATIVE`: one source is right 99 times in 100, two others 6 times in 10. The two
  say no and the one says yes. Counting heads says no. The right odds are 44 to 1 for yes.
- `copies_NEGATIVE`: a source that is copied counts twice, and the odds come out wrong. So
  independence cannot be dropped.
- `remainder_NEGATIVE`: Stage 1941's remainder on seeds that are no multiple. Ten seeds and
  three outcomes: the first has four chances and the others three.
- `rounding_flips_NEGATIVE`: without the lead that `same_choice` asks for, rounding changes
  the choice.
- `order_of_sums_NEGATIVE`: rounding after each step makes a sum depend on its order. So a
  proof of a run has to fix the order too.

## Limits

- How often a source is right is data. So is whether two sources are independent.
- The steps of a real model are longer sums and products of the kind bounded here. No named
  model or number format is checked.
-/

namespace WeighingAndRounding

open Finset

/-! ## Sources -/

section Sources

variable {ι : Type*} [Fintype ι]

/-- The chance that independent sources say `s` when the claim's truth is `v` and source `i` is
right with chance `p i`. -/
def told (p : ι → ℝ) (s : ι → Bool) (v : Bool) : ℝ := ∏ i, if s i = v then p i else 1 - p i

/-- The chance that the claim is true, with `π` before the sources spoke. -/
noncomputable def believed (π : ℝ) (p : ι → ℝ) (s : ι → Bool) : ℝ :=
  π * told p s true / (π * told p s true + (1 - π) * told p s false)

/-- The weight of a source: the logarithm of its odds of being right. -/
noncomputable def weight (p : ℝ) : ℝ := Real.log (p / (1 - p))

variable {p : ι → ℝ}

theorem told_pos (hp : ∀ i, 0 < p i ∧ p i < 1) (s : ι → Bool) (v : Bool) : 0 < told p s v :=
  prod_pos fun i _ => by split_ifs <;> linarith [hp i]

/-- **The right weights (PROVED).** The logarithm of the odds is the one before plus the weights
of those who say yes less the weights of those who say no. -/
theorem weights_are_right (hp : ∀ i, 0 < p i ∧ p i < 1) {π : ℝ} (h0 : 0 < π) (h1 : π < 1)
    (s : ι → Bool) :
    weight (believed π p s) = weight π + ∑ i, (if s i then weight (p i) else -weight (p i)) := by
  have a := told_pos hp s true
  have b := told_pos hp s false
  have h1' : 0 < 1 - π := by linarith
  have hd : 0 < π * told p s true + (1 - π) * told p s false := by positivity
  have e : believed π p s / (1 - believed π p s) = π / (1 - π) * (told p s true / told p s false) := by
    unfold believed
    rw [one_sub_div hd.ne', add_sub_cancel_left, div_div_div_cancel_right₀ hd.ne', mul_div_mul_comm]
  unfold weight
  rw [e, Real.log_mul (by positivity) (by positivity)]
  congr 1
  unfold told
  rw [← prod_div_distrib, Real.log_prod (fun i _ => ?_)]
  · refine sum_congr rfl fun i _ => ?_
    have := hp i
    cases s i
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [← Real.log_inv, inv_div]
    · simp
  · have := hp i
    have h3 : 0 < 1 - p i := by linarith
    split_ifs <;> first | exact (div_pos this.1 h3).ne' | exact (div_pos h3 this.1).ne' | simp_all

/-- **Sure enough (PROVED).** Weights keep the order of chances. So "at least `q` sure" is a
threshold on the sum of weights. -/
theorem sure_enough {x q : ℝ} (hx : 0 < x ∧ x < 1) (hq : 0 < q ∧ q < 1) :
    q ≤ x ↔ weight q ≤ weight x := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 - q := by linarith
  unfold weight
  rw [Real.log_le_log_iff (div_pos hq.1 h2) (div_pos hx.1 h1), div_le_div_iff₀ h2 h1]
  constructor <;> intro h <;> nlinarith

end Sources

/-- **NEGATIVE: counting heads (PROVED).** One good source says yes and two weak ones no. The
claim is true with odds of 44 to 1. -/
theorem heads_NEGATIVE : told ![99 / 100, 6 / 10, 6 / 10] ![true, false, false] true
    = 44 * told ![99 / 100, 6 / 10, 6 / 10] ![true, false, false] false := by
  norm_num [told, Fin.prod_univ_three]

/-- **NEGATIVE: copies (PROVED).** The second source repeats the first. The true odds are those
of one source, 3 to 1. Two weights give 9 to 1. -/
theorem copies_NEGATIVE : told ![(3 : ℝ) / 4] ![true] true = 3 * told ![(3 : ℝ) / 4] ![true] false ∧
    told ![(3 : ℝ) / 4, 3 / 4] ![true, true] true
      = 9 * told ![(3 : ℝ) / 4, 3 / 4] ![true, true] false := by
  constructor <;> norm_num [told, Fin.prod_univ_two]

/-! ## Rounding -/

/-- **A rounded sum (PROVED).** -/
theorem rounded_sum {ι : Type*} (s : Finset ι) {x r : ι → ℝ} {ε : ℝ} (h : ∀ i ∈ s, |r i - x i| ≤ ε) :
    |∑ i ∈ s, r i - ∑ i ∈ s, x i| ≤ s.card * ε := by
  rw [← sum_sub_distrib, ← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ h)

/-- **The same choice (PROVED).** Scores `x` and rounded scores `r`. -/
theorem same_choice {ι : Type*} {x r : ι → ℝ} {ε : ℝ} (h : ∀ i, |r i - x i| ≤ ε) {i : ι}
    (hi : ∀ j, j ≠ i → x j + 2 * ε < x i) (j : ι) (hj : j ≠ i) : r j < r i := by
  have h1 := abs_le.1 (h i)
  have h2 := abs_le.1 (h j)
  linarith [hi j hj]

/-- **NEGATIVE: too small a lead (PROVED).** Three terms of 4 add up to 12, more than one term of
11. With Stage 1924's rounding to the nearest ten, term by term, they come to nothing and
the 11 to one. So the choice between the two is turned round. -/
theorem rounding_flips_NEGATIVE :
    let q := VerifiableAI.quantise ⟨10, VerifiableAI.Rounding.nearest⟩
    11 < 4 + 4 + 4 ∧ q 4 + q 4 + q 4 < q 11 := by decide

/-- **NEGATIVE: the order of a sum (PROVED).** One, one and nine, with each sum cut down to
tens. From the left the result is 0. From the right it is 1. -/
theorem order_of_sums_NEGATIVE :
    let q := VerifiableAI.quantise ⟨10, VerifiableAI.Rounding.floor⟩
    q (10 * q (1 + 1) + 9) = 0 ∧ q (1 + 10 * q (1 + 9)) = 1 := by decide

/-! ## Drawing -/

section Drawing

variable {k : ℕ}

/-- Where the block of token `i` starts. -/
def start (m : Fin k → ℕ) (i : Fin k) : ℕ := ∑ j ∈ univ.filter (· < i), m j

/-- The seeds that give token `i`. -/
def block (m : Fin k → ℕ) (i : Fin k) : Finset ℕ := Ico (start m i) (start m i + m i)

theorem start_step (m : Fin k → ℕ) {i j : Fin k} (h : i < j) : start m i + m i ≤ start m j := by
  have e : start m i + m i = ∑ l ∈ univ.filter (· ≤ i), m l := by
    unfold start
    have : univ.filter (· ≤ i) = insert i (univ.filter (· < i)) := by
      ext l; simp [le_iff_eq_or_lt]
    rw [this, sum_insert (by simp), add_comm]
  rw [e]
  exact sum_le_sum_of_subset fun l hl => by
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    exact hl.trans_lt h

/-- **The chance of a draw (PROVED).** The blocks do not meet, they lie within the `N` seeds when
their sizes add up to `N`, and they fill them. So each token has `m i` of `N` seeds. -/
theorem draw_chance (m : Fin k → ℕ) {N : ℕ} (hN : ∑ i, m i = N) :
    (∀ i j, i ≠ j → Disjoint (block m i) (block m j)) ∧
    (∀ i, block m i ⊆ range N) ∧ (∀ i, (block m i).card = m i) ∧
    univ.biUnion (block m) = range N := by
  have h1 : ∀ i j, i ≠ j → Disjoint (block m i) (block m j) := by
    have key : ∀ i j, i < j → Disjoint (block m i) (block m j) := fun i j h => by
      rw [Finset.disjoint_left]
      intro x hx hy
      have := start_step m h
      simp only [block, mem_Ico] at hx hy
      omega
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    exacts [key i j h, (key j i h).symm]
  have h2 : ∀ i, block m i ⊆ range N := fun i x hx => by
    have h3 : start m i + m i ≤ N := by
      rw [← hN]
      unfold start
      rw [add_comm, ← sum_insert (s := univ.filter (· < i)) (by simp)]
      exact sum_le_sum_of_subset (subset_univ _)
    simp only [block, mem_Ico] at hx
    exact mem_range.2 (hx.2.trans_le h3)
  have h3 : ∀ i, (block m i).card = m i := fun i => by simp [block]
  refine ⟨h1, h2, h3, eq_of_subset_of_card_le (biUnion_subset.2 fun i _ => h2 i) ?_⟩
  rw [card_range, card_biUnion fun i _ j _ h => h1 i j h, sum_congr rfl fun i _ => h3 i, hN]

/-- Rounding a chance `x` down to `N` seeds misses it by less than one part in `N`. -/
theorem seeds_close {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 0 < N) :
    (⌊x * N⌋₊ : ℝ) / N ≤ x ∧ x < (⌊x * N⌋₊ : ℝ) / N + 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rw [div_le_iff₀ hN']; exact Nat.floor_le (by positivity)
  · rw [← add_div, lt_div_iff₀ hN']; exact Nat.lt_floor_add_one _

end Drawing

/-- **NEGATIVE: a remainder (PROVED).** Ten seeds, three outcomes by remainder, as in Stage
1941. The first comes up four times in ten, the others three. -/
theorem remainder_NEGATIVE : ((range 10).filter fun s => s % (2 + 1) = 0).card = 4 ∧
    ((range 10).filter fun s => s % (2 + 1) = 1).card = 3 ∧
    ((range 10).filter fun s => s % (2 + 1) = 2).card = 3 := by decide

end WeighingAndRounding

#print axioms WeighingAndRounding.weights_are_right
#print axioms WeighingAndRounding.sure_enough
#print axioms WeighingAndRounding.heads_NEGATIVE
#print axioms WeighingAndRounding.copies_NEGATIVE
#print axioms WeighingAndRounding.rounded_sum
#print axioms WeighingAndRounding.same_choice
#print axioms WeighingAndRounding.rounding_flips_NEGATIVE
#print axioms WeighingAndRounding.order_of_sums_NEGATIVE
#print axioms WeighingAndRounding.draw_chance
#print axioms WeighingAndRounding.seeds_close
#print axioms WeighingAndRounding.remainder_NEGATIVE
