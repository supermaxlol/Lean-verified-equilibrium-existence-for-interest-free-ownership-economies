/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteShares

/-!
# Whether the smallest owner's share grows: the exact test

**Status: PARTIAL.** This file gives the exact test for the wealth shares
`sh` of `CompleteLoopVoteShares`, for any path `a` of the capital income
share between its bounds, and the exact successor equation for claim
shares. It does not join the test to the tree or CRRA vote equilibrium,
where the smallest claim share along an equilibrium path is the object of
interest. That join remains **OPEN**.

The answer is not that the smallest share always grows.

- `sh_grows_iff` (**PROVED**): one household's wealth share grows at a
  date exactly when its patience exceeds wealth-weighted patience `BA`
  at that date. It falls exactly when its patience is below `BA`.
- `minShare_grows_iff` (**PROVED**, the exact test): the smallest wealth
  share grows from `t` to `t + 1` exactly when every household satisfies
  `minShare t * BA t < sh j t * β j`. The household attaining the
  smallest share next date is the binding one, and it need not be the
  household attaining it at `t`.
- `minShare_eq_of_equal_patience` (**PROVED**): if every household has
  the same patience, every wealth share is constant and the smallest
  share never grows.
- `minShare_tendsto_zero` (**PROVED**): if some household is strictly
  less patient than another, the smallest wealth share tends to zero.
  In particular it cannot grow at every date
  (`minShare_not_always_grows`).
- `claimShare_succ_mul` (**PROVED**): the exact successor equation for
  claim shares, through wealth shares. Reading a growth test for the
  smallest claim share off it needs the path of `yT`, which the tree
  equilibrium must supply.
- `smallest_share_grows_witness` (**PROVED**): two households, labour
  shares equal to claim shares `1/5` and `4/5`, patience `3/4` and
  `1/4`. The smallest share is the patient household's and grows.
- `smallest_share_falls_NEGATIVE` (**NEGATIVE**): the same economy with
  patience swapped. The smallest share is the impatient household's and
  does not grow. Dropping the patience advantage of the smallest owner
  breaks growth in the same model.
-/

namespace CompleteLoopSmallestShare

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopSavingWorkers
  CompleteLoopVoteShares

variable {I κ J : Type*} [Fintype I] [Nonempty I] [Fintype κ] [Fintype J]

/-- The smallest wealth share at a date. -/
noncomputable def minShare (P : CanonicalPrimitives I κ J) (ℓ : I → ℝ)
    (a : ℕ → ℝ) (t : ℕ) : ℝ :=
  univ.inf' ⟨Classical.arbitrary I, mem_univ _⟩ (fun j => sh P ℓ a j t)

section Test

variable {P : CanonicalPrimitives I κ J} {ℓ : I → ℝ} {alo ahi : ℝ}
  {a : ℕ → ℝ} (h : AHyp P ℓ alo ahi a)

theorem minShare_le (j : I) (t : ℕ) : minShare P ℓ a t ≤ sh P ℓ a j t :=
  inf'_le _ (mem_univ j)

theorem exists_minShare (t : ℕ) : ∃ j, minShare P ℓ a t = sh P ℓ a j t := by
  obtain ⟨j, -, hj⟩ := exists_mem_eq_inf' univ_nonempty
    (fun j => sh P ℓ a j t)
  exact ⟨j, hj⟩

theorem le_minShare {c : ℝ} {t : ℕ} (hc : ∀ j, c ≤ sh P ℓ a j t) :
    c ≤ minShare P ℓ a t := by
  obtain ⟨k, hk⟩ := exists_minShare (P := P) (ℓ := ℓ) (a := a) t
  rw [hk]; exact hc k

theorem minShare_pos (t : ℕ) : 0 < minShare P ℓ a t := by
  obtain ⟨j, hj⟩ := exists_minShare (P := P) (ℓ := ℓ) (a := a) t
  rw [hj]; exact sh_pos h j t

/-- **One share grows exactly when its patience beats the average
(PROVED).** Wealth-weighted patience `BA t` is the exact threshold. -/
theorem sh_grows_iff (j : I) (t : ℕ) :
    sh P ℓ a j t < sh P ℓ a j (t + 1) ↔ BA P ℓ a t < P.β j := by
  have hs := sh_succ h j t
  have hBA := BA_pos h t
  have hsh := sh_pos h j t
  constructor
  · intro hlt
    have h1 : sh P ℓ a j t * BA P ℓ a t < sh P ℓ a j t * P.β j := by
      nlinarith [mul_lt_mul_of_pos_right hlt hBA]
    exact (mul_lt_mul_left hsh).mp h1
  · intro hlt
    have h1 : sh P ℓ a j (t + 1) * BA P ℓ a t
        < sh P ℓ a j (t + 1) * P.β j :=
      mul_lt_mul_of_pos_left hlt (sh_pos h j (t + 1))
    rw [hs] at h1
    have h2 : sh P ℓ a j t * BA P ℓ a t < sh P ℓ a j (t + 1) * BA P ℓ a t := by
      nlinarith [h1, mul_lt_mul_of_pos_left hlt hsh]
    exact (mul_lt_mul_right hBA).mp h2

/-- **One share falls exactly when its patience is below the average
(PROVED).** -/
theorem sh_falls_iff (j : I) (t : ℕ) :
    sh P ℓ a j (t + 1) < sh P ℓ a j t ↔ P.β j < BA P ℓ a t := by
  have hs := sh_succ h j t
  have hBA := BA_pos h t
  have hsh := sh_pos h j t
  constructor
  · intro hlt
    have h1 : sh P ℓ a j t * P.β j < sh P ℓ a j t * BA P ℓ a t := by
      nlinarith [mul_lt_mul_of_pos_right hlt hBA]
    exact (mul_lt_mul_left hsh).mp h1
  · intro hlt
    have h1 : sh P ℓ a j t * P.β j < sh P ℓ a j t * BA P ℓ a t :=
      mul_lt_mul_of_pos_left hlt hsh
    rw [← hs] at h1
    exact (mul_lt_mul_right hBA).mp h1

/-- **The exact test for the smallest share (PROVED).** The smallest
wealth share grows from `t` to `t + 1` exactly when every household's
share times its patience beats the smallest share times wealth-weighted
patience. No household is singled out: next date's smallest owner is
whoever binds. -/
theorem minShare_grows_iff (t : ℕ) :
    minShare P ℓ a t < minShare P ℓ a (t + 1) ↔
      ∀ j, minShare P ℓ a t * BA P ℓ a t < sh P ℓ a j t * P.β j := by
  have hBA := BA_pos h t
  constructor
  · intro hlt j
    have h1 : minShare P ℓ a t < sh P ℓ a j (t + 1) :=
      lt_of_lt_of_le hlt (minShare_le (P := P) (ℓ := ℓ) (a := a) j (t + 1))
    have h2 := mul_lt_mul_of_pos_right h1 hBA
    rw [sh_succ h j t] at h2
    exact h2
  · intro hall
    obtain ⟨k, hk⟩ := exists_minShare (P := P) (ℓ := ℓ) (a := a) (t + 1)
    rw [hk]
    have h1 := hall k
    rw [← sh_succ h k t] at h1
    exact (mul_lt_mul_right hBA).mp h1

/-- The smallest share fails to grow exactly when some household binds
against it (**PROVED**). -/
theorem minShare_not_grows_iff (t : ℕ) :
    ¬ minShare P ℓ a t < minShare P ℓ a (t + 1) ↔
      ∃ j, sh P ℓ a j t * P.β j ≤ minShare P ℓ a t * BA P ℓ a t := by
  rw [minShare_grows_iff h t]
  push_neg
  rfl

/-- Equal patience freezes every wealth share (**PROVED**). -/
theorem sh_eq_of_equal_patience {b : ℝ} (hb : ∀ j, P.β j = b) (j : I)
    (t : ℕ) : sh P ℓ a j (t + 1) = sh P ℓ a j t := by
  have hBA : BA P ℓ a t = b := by
    unfold BA
    simp_rw [hb, ← Finset.sum_mul, sh_sum h, one_mul]
  have hbpos : 0 < b := by
    have := h.reg.β_pos j
    rwa [hb j] at this
  have hs := sh_succ h j t
  rw [hBA, hb j] at hs
  exact mul_right_cancel₀ hbpos.ne' hs

/-- With equal patience the smallest share never grows (**PROVED**). -/
theorem minShare_eq_of_equal_patience {b : ℝ} (hb : ∀ j, P.β j = b)
    (t : ℕ) : minShare P ℓ a (t + 1) = minShare P ℓ a t := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := exists_minShare (P := P) (ℓ := ℓ) (a := a) (t + 1)
    rw [hk, sh_eq_of_equal_patience h hb k t]
    exact minShare_le (P := P) (ℓ := ℓ) (a := a) k t
  · obtain ⟨k, hk⟩ := exists_minShare (P := P) (ℓ := ℓ) (a := a) t
    rw [hk, ← sh_eq_of_equal_patience h hb k t]
    exact minShare_le (P := P) (ℓ := ℓ) (a := a) k (t + 1)

theorem sh_le_one (j : I) (t : ℕ) : sh P ℓ a j t ≤ 1 := by
  have h1 : sh P ℓ a j t ≤ ∑ i, sh P ℓ a i t :=
    single_le_sum (fun i _ => (sh_pos h i t).le) (mem_univ j)
  rwa [sh_sum h t] at h1

/-- **With unequal patience the smallest share tends to zero (PROVED).**
The less patient household's share is squeezed by the ratio of patience
raised to the date. Growth of the smallest share is therefore at most
temporary unless patience is equal, when the share is constant. -/
theorem minShare_tendsto_zero {j k : I} (hβ : P.β j < P.β k) :
    Tendsto (fun t => minShare P ℓ a t) atTop (𝓝 0) := by
  have hβj := h.reg.β_pos j
  have hβk := h.reg.β_pos k
  have hsh0j : 0 < sh0 P ℓ a j := by
    have := sh_pos h j 0
    rwa [sh_zero h j] at this
  have hsh0k : 0 < sh0 P ℓ a k := by
    have := sh_pos h k 0
    rwa [sh_zero h k] at this
  set C : ℝ := sh0 P ℓ a j / sh0 P ℓ a k with hC
  set r : ℝ := P.β j / P.β k with hr
  have hCpos : 0 < C := div_pos hsh0j hsh0k
  have hr0 : 0 ≤ r := div_nonneg hβj.le hβk.le
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hβk]; exact hβ
  have hbound : ∀ t, minShare P ℓ a t ≤ C * r ^ t := by
    intro t
    have hMA := MA_pos h t
    have hid : sh P ℓ a j t
        = sh P ℓ a k t * (C * r ^ t) := by
      unfold sh
      rw [hC, hr, div_pow]
      field_simp
      ring
    have hle : sh P ℓ a j t ≤ C * r ^ t := by
      rw [hid]
      have hnonneg : 0 ≤ C * r ^ t :=
        mul_nonneg hCpos.le (pow_nonneg hr0 t)
      nlinarith [sh_le_one h k t, sh_pos h k t, hnonneg]
    exact le_trans (minShare_le (P := P) (ℓ := ℓ) (a := a) j t) hle
  have hlim : Tendsto (fun t => C * r ^ t) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
    simpa using this
  exact squeeze_zero (fun t => (minShare_pos h t).le) hbound hlim

/-- The smallest share cannot grow at every date when patience differs
(**PROVED**). -/
theorem minShare_not_always_grows {j k : I} (hβ : P.β j < P.β k) :
    ∃ t, ¬ minShare P ℓ a t < minShare P ℓ a (t + 1) := by
  by_contra hcon
  push_neg at hcon
  have hmono : ∀ t, minShare P ℓ a 0 ≤ minShare P ℓ a t := by
    intro t
    induction t with
    | zero => exact le_refl _
    | succ t ih => exact le_trans ih (hcon t).le
  have hlim := minShare_tendsto_zero h hβ
  have hev := hlim.eventually (gt_mem_nhds (minShare_pos h 0))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have h1 := hT T le_rfl
  simp only [mem_Iio] at h1
  exact absurd (hmono T) (not_le_of_gt h1)

/-- **The exact successor equation for claim shares (PROVED).** Wealth in
terms of claims moves by patience. A growth test for the smallest claim
share needs the path of `yT` beside this equation. -/
theorem claimShare_succ_mul (j : I) (t : ℕ) :
    (yT P ℓ a (t + 1) * claimShare P ℓ a j (t + 1)
        + ℓ j * (1 - yT P ℓ a (t + 1))) * BA P ℓ a t
      = (yT P ℓ a t * claimShare P ℓ a j t
        + ℓ j * (1 - yT P ℓ a t)) * P.β j := by
  rw [← sh_of_claimShare h j (t + 1), ← sh_of_claimShare h j t]
  exact sh_succ h j t

end Test

/-! ## Witness and NEGATIVE

Two households. Labour shares equal claim shares, so starting wealth
shares equal claim shares exactly. The smallest owner starts with `1/5`.
Whether that share grows is decided by the smallest owner's patience
against wealth-weighted patience, as the exact test says. -/

/-- Two households with patience `b0` and `b1`, claims `1/5` and `4/5`. -/
noncomputable def witP (b0 b1 : ℝ) : CanonicalPrimitives (Fin 2) (Fin 1)
    (Fin 1) where
  β := ![b0, b1]
  A := 16
  α := 1 / 2
  γ := 1 / 4
  δ := 1
  lam := 1
  Lbar := 1
  K0 := 1
  x0 := ![1 / 5, 4 / 5]
  q := fun _ => 4
  a := fun _ => 1
  cap := fun _ => (15 / 16) ^ 4
  retainedRate := 0
  floorRate := 0

/-- Labour shares equal to claim shares. -/
noncomputable def witL : Fin 2 → ℝ := ![1 / 5, 4 / 5]

theorem witP_regular {b0 b1 : ℝ} (hb0 : 0 < b0) (hb1 : 0 < b1) :
    Regular (witP b0 b1) where
  β_pos := fun i => by fin_cases i <;> simp [witP] <;> assumption
  A_pos := by norm_num [witP]
  α_pos := by norm_num [witP]
  α_lt_one := by norm_num [witP]
  δ_le_one := by norm_num [witP]
  K0_pos := by norm_num [witP]
  x0_pos := fun i => by fin_cases i <;> norm_num [witP]
  x0_sum := by simp [witP, Fin.sum_univ_two]; norm_num
  Lbar_pos := by norm_num [witP]
  γ_pos := by norm_num [witP]
  γ_lt_one := by norm_num [witP]
  unitCost_pos := by norm_num [witP, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [witP]
  cap_pos := by norm_num [witP]

theorem wit_hyp {b0 b1 : ℝ} (hb0 : 0 < b0) (hb0' : b0 < 1)
    (hb1 : 0 < b1) (hb1' : b1 < 1) :
    AHyp (witP b0 b1) witL (1 / 4) (3 / 4) (fun _ => 1 / 2) where
  reg := witP_regular hb0 hb1
  δ_one := rfl
  β_lt_one := fun j => by fin_cases j <;> simp [witP] <;> assumption
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [witL]
  ℓ_sum := by simp [witL, Fin.sum_univ_two]; norm_num
  alo_pos := by norm_num
  ahi_lt_one := by norm_num
  mem := fun _ => by norm_num

theorem wit_sh_zero {b0 b1 : ℝ} (hb0 : 0 < b0) (hb0' : b0 < 1)
    (hb1 : 0 < b1) (hb1' : b1 < 1) (j : Fin 2) :
    sh (witP b0 b1) witL (fun _ => 1 / 2) j 0 = witL j := by
  rw [sh_zero (wit_hyp hb0 hb0' hb1 hb1') j]
  unfold sh0
  fin_cases j <;> simp [witP, witL] <;> ring

theorem wit_BA_zero {b0 b1 : ℝ} (hb0 : 0 < b0) (hb0' : b0 < 1)
    (hb1 : 0 < b1) (hb1' : b1 < 1) :
    BA (witP b0 b1) witL (fun _ => 1 / 2) 0 = (1 / 5) * b0 + (4 / 5) * b1 := by
  unfold BA
  rw [Fin.sum_univ_two, wit_sh_zero hb0 hb0' hb1 hb1' 0,
    wit_sh_zero hb0 hb0' hb1 hb1' 1]
  simp [witP, witL]

theorem wit_minShare_zero {b0 b1 : ℝ} (hb0 : 0 < b0) (hb0' : b0 < 1)
    (hb1 : 0 < b1) (hb1' : b1 < 1) :
    minShare (witP b0 b1) witL (fun _ => 1 / 2) 0 = 1 / 5 := by
  apply le_antisymm
  · have h1 := minShare_le (P := witP b0 b1) (ℓ := witL)
      (a := fun _ => (1 / 2 : ℝ)) 0 0
    rw [wit_sh_zero hb0 hb0' hb1 hb1' 0] at h1
    simpa [witL] using h1
  · apply le_minShare
    intro j
    rw [wit_sh_zero hb0 hb0' hb1 hb1' j]
    fin_cases j <;> norm_num [witL]

/-- **Witness (PROVED).** The smallest owner is the patient household,
patience `3/4` against `1/4`, and the smallest share grows at the first
date. The proof applies the exact test `minShare_grows_iff`. -/
theorem smallest_share_grows_witness :
    minShare (witP (3 / 4) (1 / 4)) witL (fun _ => 1 / 2) 0
      < minShare (witP (3 / 4) (1 / 4)) witL (fun _ => 1 / 2) 1 := by
  have h := wit_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 : ℕ) = 0 + 1 from rfl, minShare_grows_iff h 0]
  intro j
  rw [wit_minShare_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    wit_BA_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    wit_sh_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num) j]
  fin_cases j <;> norm_num [witP, witL]

/-- **NEGATIVE.** The same economy with patience swapped: the smallest
owner is the impatient household and the smallest share does not grow.
Growth is not automatic; the patience advantage in the witness is the
hypothesis that matters. -/
theorem smallest_share_falls_NEGATIVE :
    ¬ minShare (witP (1 / 4) (3 / 4)) witL (fun _ => 1 / 2) 0
      < minShare (witP (1 / 4) (3 / 4)) witL (fun _ => 1 / 2) 1 := by
  have h := wit_hyp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 : ℕ) = 0 + 1 from rfl, minShare_not_grows_iff h 0]
  refine ⟨0, ?_⟩
  rw [wit_minShare_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    wit_BA_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    wit_sh_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0]
  norm_num [witP, witL]

end CompleteLoopSmallestShare

#print axioms CompleteLoopSmallestShare.sh_grows_iff
#print axioms CompleteLoopSmallestShare.minShare_grows_iff
#print axioms CompleteLoopSmallestShare.minShare_tendsto_zero
#print axioms CompleteLoopSmallestShare.claimShare_succ_mul
#print axioms CompleteLoopSmallestShare.smallest_share_grows_witness
#print axioms CompleteLoopSmallestShare.smallest_share_falls_NEGATIVE
