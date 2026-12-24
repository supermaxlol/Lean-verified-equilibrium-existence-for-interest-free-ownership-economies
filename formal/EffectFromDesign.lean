/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import Mathlib

/-!
# An effect found by design, and how far a score can be off

Stage 2035 writes an observed gap as effect plus bias, and shows that the gap is the
effect when the bias is zero. That the bias is zero is assumed. Here it follows from how
treatment was given out. Stage 1939 counts correct answers on a set of cases and leaves
out how far such a score may be from the truth. Here that is bounded.

`EstimatorConsistencyBridge` treats the long run of an estimate from repeated draws. It
has no treatment and no bound for a given number of cases, so both are proved here.

## Results

- `gap_is_effect` (**PROVED**): give out treatment by a lot in which each unit has a
  known chance strictly between nothing and all. Weigh each unit by one over its
  chance. The expected gap is the effect on the group, exactly, whatever the units are
  like and however their chances hang together.
- `error_cancels` (**PROVED**): a measurement error that does not depend on treatment
  leaves the expected gap where it was.
- `score_error` (**PROVED**): draw `n` cases, with return, from a pool on which a model
  is right for a part `p`. The part of all draws whose score is off by `e` or more is
  at most `1 / (4 n e²)`.

- `mean_error` (**PROVED**): the average of `n` noisy readings of any number, such as
  capital in the core, is off by `e` or more in a part of all cases that goes to zero.

## Witness and NEGATIVE

- `lean_error_NEGATIVE`: errors that do not cancel in the pool stay for every `n`.
- `lot_witness`: two units and a fair lot, with the effect found.
- `own_choice_NEGATIVE`: the unit that would do better anyway takes the treatment, with
  no lot. The gap is 2 and the effect is 0. The chance strictly between nothing and all
  is what fails.
- `error_by_arm_NEGATIVE`: an error only in the treated units is read as an effect.

## Limits

- One unit's treatment does not touch another unit's outcome.
- The effect is on the group at hand. Carrying it to another group is a further claim.
- In the score bound the cases are drawn from the pool one is asking about.
-/

namespace EffectFromDesign

open Finset

section Design

variable {U : Type*} [Fintype U]

/-- A lot: how likely each way of giving out treatment is. -/
structure Lot (U : Type*) [Fintype U] [DecidableEq U] where
  w : (U → Bool) → ℝ
  nonneg : ∀ d, 0 ≤ w d
  total : ∑ d, w d = 1

variable [DecidableEq U]

/-- The chance that unit `i` is treated. -/
noncomputable def Lot.chance (L : Lot U) (i : U) : ℝ := ∑ d, if d i then L.w d else 0

/-- The gap read off after the lot fell as `d`: each unit shows its outcome under the
treatment it got, weighed by one over the chance of that. -/
noncomputable def Lot.gap (L : Lot U) (y1 y0 : U → ℝ) (d : U → Bool) : ℝ :=
  ∑ i, if d i then y1 i / L.chance i else -(y0 i / (1 - L.chance i))

/-- The gap one expects before the lot falls. -/
noncomputable def Lot.expected (L : Lot U) (y1 y0 : U → ℝ) : ℝ := ∑ d, L.w d * L.gap y1 y0 d

/-- **The expected gap is the effect (PROVED).** -/
theorem gap_is_effect (L : Lot U) (h0 : ∀ i, 0 < L.chance i) (h1 : ∀ i, L.chance i < 1)
    (y1 y0 : U → ℝ) : L.expected y1 y0 = ∑ i, (y1 i - y0 i) := by
  unfold Lot.expected Lot.gap
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hc : ∑ d, (if d i then 0 else L.w d) = 1 - L.chance i := by
    rw [eq_sub_iff_add_eq, Lot.chance, ← sum_add_distrib, ← L.total]
    exact sum_congr rfl fun d _ => by split_ifs <;> simp
  have e : ∀ d, L.w d * (if d i then y1 i / L.chance i else -(y0 i / (1 - L.chance i)))
      = (if d i then L.w d else 0) * (y1 i / L.chance i)
        - (if d i then 0 else L.w d) * (y0 i / (1 - L.chance i)) := fun d => by
    split_ifs <;> ring
  simp only [e]
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, hc, ← Lot.chance,
    mul_div_cancel₀ _ (h0 i).ne', mul_div_cancel₀ _ (sub_pos.2 (h1 i)).ne']

/-- **Errors that do not see the treatment cancel (PROVED).** -/
theorem error_cancels (L : Lot U) (h0 : ∀ i, 0 < L.chance i) (h1 : ∀ i, L.chance i < 1)
    (y1 y0 e : U → ℝ) :
    L.expected (fun i => y1 i + e i) (fun i => y0 i + e i) = L.expected y1 y0 := by
  rw [gap_is_effect L h0 h1, gap_is_effect L h0 h1]
  exact sum_congr rfl fun i _ => by ring

end Design

/-! ## How far a score can be off -/

section Score

variable {C : Type*} [Fintype C]

/-- The mean square over all draws of `n` cases, when the values add up to zero. -/
theorem square_sum {h : C → ℝ} (hh : ∑ c, h c = 0) (n : ℕ) :
    ∑ d : Fin n → C, (∑ i, h (d i)) = 0 ∧
      (∑ d : Fin n → C, (∑ i, h (d i)) ^ 2) * Fintype.card C
        = n * (Fintype.card C : ℝ) ^ n * ∑ c, h c ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ∀ F : (Fin (n + 1) → C) → ℝ,
        ∑ d, F d = ∑ c, ∑ d : Fin n → C, F (Fin.cons c d) := fun F => by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => C).sum_comp, Fintype.sum_prod_type]
      rfl
    have hc : (∑ _d : Fin n → C, (1 : ℝ)) = (Fintype.card C : ℝ) ^ n := by simp
    constructor
    · rw [e]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sum_add_distrib, ih.1]
      simp only [sum_const, add_zero, ← smul_sum, hh, smul_zero]
    · rw [e]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sq, sum_add_distrib]
      have a1 : ∑ c, ∑ _d : Fin n → C, h c ^ 2 = (Fintype.card C : ℝ) ^ n * ∑ c, h c ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun c _ => by simp
      have a2 : ∑ c, ∑ d : Fin n → C, 2 * h c * ∑ i, h (d i) = 0 :=
        sum_eq_zero fun c _ => by rw [← mul_sum, ih.1, mul_zero]
      have a3 : ∑ _c : C, ∑ d : Fin n → C, (∑ i, h (d i)) ^ 2
          = Fintype.card C * ∑ d : Fin n → C, (∑ i, h (d i)) ^ 2 := by simp
      rw [a1, a2, a3, add_zero, add_mul, mul_assoc (Fintype.card C : ℝ), ih.2]
      push_cast; ring

open Classical in
/-- **How far a score can be off (PROVED).** `right c` says that the model is right on
case `c`. The part of all draws of `n` cases whose score differs from the part `p` of
the pool by `e` or more is at most `1 / (4 n e²)`. -/
theorem score_error [Nonempty C] (right : C → Prop) {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 < e) :
    let p : ℝ := (∑ c, if right c then 1 else 0) / Fintype.card C
    (#{d : Fin n → C | e ≤ |(∑ i, if right (d i) then (1 : ℝ) else 0) / n - p|} : ℝ)
      ≤ (Fintype.card C : ℝ) ^ n * (1 / (4 * n * e ^ 2)) := by
  intro p
  set N : ℝ := (Fintype.card C : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set h : C → ℝ := fun c => (if right c then 1 else 0) - p with hh
  have hs : ∑ c, h c = 0 := by
    simp only [hh, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [← hN, mul_div_cancel₀ _ hN0.ne', sub_self]
  have h2 : ∑ c, h c ^ 2 ≤ N / 4 := by
    have a : ∀ c, h c ^ 2 = (1 - 2 * p) * (if right c then 1 else 0) + p ^ 2 := fun c => by
      simp only [hh]; split_ifs <;> ring
    simp only [a, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    have b : (∑ c, if right c then (1 : ℝ) else 0) = N * p := (mul_div_cancel₀ _ hN0.ne').symm
    rw [b, ← hN]
    nlinarith [mul_nonneg hN0.le (sq_nonneg (p - 1 / 2))]
  have hsq := (square_sum hs n).2
  have hle : (#{d : Fin n → C | e ≤ |(∑ i, if right (d i) then (1 : ℝ) else 0) / n - p|} : ℝ)
      * (n * e) ^ 2 ≤ ∑ d : Fin n → C, (∑ i, h (d i)) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun d hd => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun d _ _ => sq_nonneg _)
    have hd' := (mem_filter.1 hd).2
    have e1 : ∑ i, h (d i) = n * ((∑ i, if right (d i) then (1 : ℝ) else 0) / n - p) := by
      simp only [hh, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_sub, mul_div_cancel₀ _ hn0.ne']
    rw [e1, mul_pow, mul_pow, ← sq_abs ((∑ i, if right (d i) then (1 : ℝ) else 0) / n - p)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hd' 2) (sq_nonneg _)
  have h4 : (∑ d : Fin n → C, (∑ i, h (d i)) ^ 2) ≤ n * N ^ n / 4 := by
    refine le_of_mul_le_mul_right ?_ hN0
    rw [hsq]
    calc n * N ^ n * ∑ c, h c ^ 2 ≤ n * N ^ n * (N / 4) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = n * N ^ n / 4 * N := by ring
  have h5 := hle.trans h4
  rw [← le_div_iff₀ (by positivity)] at h5
  refine h5.trans (le_of_eq ?_)
  field_simp

/-- **An average of noisy readings (PROVED).** A number `K` is read `n` times, each time
with an error drawn from a pool `h` whose errors add up to zero. The part of all sets
of readings whose average is off by `e` or more is at most the mean square of the
errors over `n e²`. So it goes to zero as `n` grows, whatever number `K` is. -/
theorem mean_error [Nonempty C] {h : C → ℝ} (hh : ∑ c, h c = 0) (K : ℝ) {n : ℕ} (hn : 0 < n)
    {e : ℝ} (he : 0 < e) :
    (#{d : Fin n → C | e ≤ |(∑ i, (K + h (d i))) / n - K|} : ℝ)
      ≤ (Fintype.card C : ℝ) ^ n * ((∑ c, h c ^ 2) / Fintype.card C / (n * e ^ 2)) := by
  have hN0 : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (#{d : Fin n → C | e ≤ |(∑ i, (K + h (d i))) / n - K|} : ℝ)
      * (n * e) ^ 2 ≤ ∑ d : Fin n → C, (∑ i, h (d i)) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun d hd => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun d _ _ => sq_nonneg _)
    have hd' := (mem_filter.1 hd).2
    have e1 : ∑ i, h (d i) = n * ((∑ i, (K + h (d i))) / n - K) := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    rw [e1, mul_pow, mul_pow, ← sq_abs ((∑ i, (K + h (d i))) / n - K)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hd' 2) (sq_nonneg _)
  have h2 := (square_sum hh n).2
  rw [← eq_div_iff hN0.ne'] at h2
  rw [h2, ← le_div_iff₀ (by positivity)] at hle
  refine hle.trans (le_of_eq ?_)
  field_simp

/-- **NEGATIVE: an error with a lean stays (PROVED).** When the errors do not add up to
zero, no number of readings removes their mean. With one error of a half in the pool,
every average is off by a half. -/
theorem lean_error_NEGATIVE (K : ℝ) {n : ℕ} (hn : 0 < n) :
    (∑ _i : Fin n, (K + 1 / 2)) / n - K = 1 / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hn0]
  ring

end Score

/-! ## Witness and NEGATIVE -/

/-- A fair lot over two units: one of the two is treated. -/
noncomputable def coin : Lot (Fin 2) where
  w d := if d = ![true, false] ∨ d = ![false, true] then 1 / 2 else 0
  nonneg d := by split_ifs <;> norm_num
  total := by
    rw [← sum_filter, show (univ.filter fun d : Fin 2 → Bool => d = ![true, false] ∨
      d = ![false, true]) = {![true, false], ![false, true]} from by decide,
      sum_pair (by decide)]
    norm_num

theorem coin_chance (i : Fin 2) : coin.chance i = 1 / 2 := by
  unfold Lot.chance coin
  have : ∀ d : Fin 2 → Bool, (if d i then (if d = ![true, false] ∨ d = ![false, true] then
      (1 / 2 : ℝ) else 0) else 0) = if d = (if i = 0 then ![true, false] else ![false, true])
      then 1 / 2 else 0 := by
    intro d
    have key : (d i = true ∧ (d = ![true, false] ∨ d = ![false, true])) ↔
        d = (if i = 0 then ![true, false] else ![false, true]) := by
      revert d i; decide
    by_cases h1 : d i = true
    · by_cases h2 : d = ![true, false] ∨ d = ![false, true]
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (key.1 ⟨h1, h2⟩)]
      · have : ¬ d = (if i = 0 then ![true, false] else ![false, true]) := fun h =>
          h2 (key.2 h).2
        simp [h1, h2, this]
    · have : ¬ d = (if i = 0 then ![true, false] else ![false, true]) := fun h => h1 (key.2 h).1
      simp [h1, this]
  simp only [this, sum_ite_eq', mem_univ, ite_true]

/-- **Witness (PROVED).** Two units would do 3 and 1 without treatment. It adds 2 to the
first and nothing to the second. The expected gap under a fair lot is 2. -/
theorem lot_witness : coin.expected ![5, 1] ![3, 1] = 2 := by
  rw [gap_is_effect coin (fun i => by rw [coin_chance]; norm_num)
    (fun i => by rw [coin_chance]; norm_num)]
  norm_num [Fin.sum_univ_two]

/-- The difference between the mean of the treated and the mean of the others, with one
unit in each. -/
def plainGap (y1 y0 : Fin 2 → ℝ) : ℝ := y1 0 - y0 1

/-- **NEGATIVE: own choice (PROVED).** The same two units, and a treatment that does
nothing. The unit that does better anyway takes it. The gap between treated and
untreated is 2, and the effect is 0. The way treatment was given out, always the first
unit, has chances 1 and 0, and that is the condition that fails. -/
theorem own_choice_NEGATIVE :
    plainGap ![3, 1] ![3, 1] = 2 ∧ (∑ i, ((![3, 1] : Fin 2 → ℝ) i - (![3, 1] : Fin 2 → ℝ) i)) = 0 ∧
    ∀ L : Lot (Fin 2), L.w ![true, false] = 1 → ¬ L.chance 1 > 0 := by
  refine ⟨by norm_num [plainGap], by simp, fun L hL h => ?_⟩
  have h0 : ∀ d, d ≠ ![true, false] → L.w d = 0 := by
    intro d hd
    have := L.total
    rw [← add_sum_erase _ _ (mem_univ ![true, false]), hL] at this
    exact (sum_eq_zero_iff_of_nonneg fun x _ => L.nonneg x).1 (by linarith) d
      (mem_erase.2 ⟨hd, mem_univ _⟩)
  have : L.chance 1 = 0 := by
    unfold Lot.chance
    refine sum_eq_zero fun d _ => ?_
    by_cases hd : d = ![true, false]
    · subst hd; simp
    · simp [h0 d hd]
  linarith

/-- **NEGATIVE: an error in one arm (PROVED).** The treatment does nothing. The meter adds
1 for treated units only. The expected gap is 2, the sum of the errors. -/
theorem error_by_arm_NEGATIVE : coin.expected (fun i => ![3, 1] i + 1) ![3, 1] = 2 := by
  rw [gap_is_effect coin (fun i => by rw [coin_chance]; norm_num)
    (fun i => by rw [coin_chance]; norm_num)]
  norm_num [Fin.sum_univ_two]

end EffectFromDesign

#print axioms EffectFromDesign.gap_is_effect
#print axioms EffectFromDesign.error_cancels
#print axioms EffectFromDesign.score_error
#print axioms EffectFromDesign.mean_error
#print axioms EffectFromDesign.lean_error_NEGATIVE
#print axioms EffectFromDesign.lot_witness
#print axioms EffectFromDesign.own_choice_NEGATIVE
#print axioms EffectFromDesign.error_by_arm_NEGATIVE
