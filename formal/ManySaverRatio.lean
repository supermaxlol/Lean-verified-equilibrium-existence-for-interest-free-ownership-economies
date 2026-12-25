/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverInvariant

/-!

**Status: PROVED.**
# Many savers: a Lyapunov ratio that shrinks every period (Stage 986)

Setting of Stages 984 and 985, with `κ_i > 0`, `γ > 0` and `0 ≤ λ < 1`. Let `s*` be the
stationary split (Stage 985) and `M* = ∑ κ_j s*_j` its saving mass. Write

  `w_i = (1 + λγ) κ_i / ((1 + γ) M*)`  and  `ρ = (1 + λγ) κ_max / ((1 + γ) M*)`.

* `weight_lt_one`, `rate_lt_one`: every `w_i` is in `(0, 1)`, and so is `ρ = max_i w_i`.
* `step_mix`: for any split `s` with saving mass `M > 0`, each new share is a mix of the old share
  rescaled by `M*/M` and the stationary share:
  `stepK(s)_i = w_i (M*/M) s_i + (1 - w_i) s*_i`.
* `ratio_step`: suppose `lo s*_i ≤ s_i ≤ hi s*_i` for every `i`, with `lo > 0`. Then the new split
  satisfies the same kind of bounds with `lo'`, `hi'` such that
  `hi'/lo' - 1 ≤ ρ (hi/lo - 1)`.

So `V(s) = max_i (s_i/s*_i) / min_i (s_i/s*_i)`, the largest over smallest ratio to the stationary
split, is a Lyapunov function: `V - 1` falls at least by the factor `ρ < 1` every period. This holds
for every number of savers, three included, and does not assume the stationary split is stable.

**Not claimed here.** The limit of the path (Stages 987 and 988).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverRatio
open VotedOwnership ConstrainedShares ManySaverReduce ManySaverMap ManySaverInvariant

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The weight on the rescaled old share. -/
def weight (γ lam : ℝ) (κ : I → ℝ) (Ms : ℝ) (i : I) : ℝ := (1 + lam * γ) * κ i / ((1 + γ) * Ms)

/-- The contraction factor: the largest weight. -/
def rate (γ lam : ℝ) (κ : I → ℝ) (Ms : ℝ) : ℝ :=
  (1 + lam * γ) * univ.sup' univ_nonempty κ / ((1 + γ) * Ms)

theorem weight_pos (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (i : I) :
    0 < weight γ lam κ (∑ j, κ j * s j) i := by
  have hM := mass_pos κ s hκ hs
  have ha : 0 < 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  exact div_pos (mul_pos ha (hκ i)) (mul_pos (by linarith) hM)

theorem weight_lt_one (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hf : stepK γ lam κ s = s) (i : I) :
    weight γ lam κ (∑ j, κ j * s j) i < 1 := by
  have hM := mass_pos κ s hκ hs
  have hd := (fixed_form γ lam κ s hγ hl1 hκ hs hf i).1
  have hb : (0 : ℝ) < 1 + γ := by linarith
  unfold den at hd
  unfold weight
  rw [div_lt_one (mul_pos hb hM)]
  have : (1 + lam * γ) * κ i / (∑ j, κ j * s j) < 1 + γ := by linarith
  rwa [div_lt_iff₀ hM] at this

theorem weight_le_rate (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (i : I) :
    weight γ lam κ (∑ j, κ j * s j) i ≤ rate γ lam κ (∑ j, κ j * s j) := by
  have hM := mass_pos κ s hκ hs
  have ha : 0 < 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  unfold weight rate
  apply div_le_div_of_nonneg_right _ (mul_pos (by linarith) hM).le
  exact mul_le_mul_of_nonneg_left (le_sup' κ (mem_univ i)) ha.le

theorem rate_lt_one (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hf : stepK γ lam κ s = s) :
    rate γ lam κ (∑ j, κ j * s j) < 1 := by
  obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup' (univ_nonempty (α := I)) κ
  have h := weight_lt_one γ lam κ s hγ hl1 hκ hs hf i0
  unfold weight at h
  unfold rate
  rwa [hi0]

theorem rate_pos (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) : 0 < rate γ lam κ (∑ j, κ j * s j) := by
  obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup' (univ_nonempty (α := I)) κ
  have h := weight_pos γ lam κ s hγ hl0 hκ hs i0
  unfold weight at h
  unfold rate
  rwa [hi0]

theorem step_mix (γ lam : ℝ) (κ ss s : I → ℝ) (hγ : 0 < γ) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hss : Simplex ss) (hf : stepK γ lam κ ss = ss)
    (hM : 0 < ∑ j, κ j * s j) (i : I) :
    stepK γ lam κ s i =
      weight γ lam κ (∑ j, κ j * ss j) i * ((∑ j, κ j * ss j) / ∑ j, κ j * s j) * s i +
        (1 - weight γ lam κ (∑ j, κ j * ss j) i) * ss i := by
  have hMs := mass_pos κ ss hκ hss
  have hfix := (fixed_form γ lam κ ss hγ hl1 hκ hss hf i)
  have hd := hfix.1
  have hsh := hfix.2
  have hb : (0 : ℝ) < 1 + γ := by linarith
  -- `cc = ss_i * den_i(M*)`.
  have hc : cc I γ lam = ss i * den γ lam κ (∑ j, κ j * ss j) i := by
    rw [hsh]; unfold share; field_simp
  rw [step_eq, hc]
  unfold weight den
  field_simp

theorem ratio_step (γ lam : ℝ) (κ ss s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hss : Simplex ss) (hf : stepK γ lam κ ss = ss) (_hs0 : ∀ i, 0 ≤ s i)
    (lo hi : ℝ) (hlo : 0 < lo) (hb_lo : ∀ i, lo * ss i ≤ s i) (hb_hi : ∀ i, s i ≤ hi * ss i) :
    ∃ lo' hi' : ℝ, 0 < lo' ∧ (∀ i, lo' * ss i ≤ stepK γ lam κ s i) ∧
      (∀ i, stepK γ lam κ s i ≤ hi' * ss i) ∧
      hi' / lo' - 1 ≤ rate γ lam κ (∑ j, κ j * ss j) * (hi / lo - 1) := by
  set Ms := ∑ j, κ j * ss j with hMs_def
  set M := ∑ j, κ j * s j with hM_def
  have hMs := mass_pos κ ss hκ hss
  have hρ := rate_lt_one γ lam κ ss hγ hl1 hκ hss hf
  have hρ0 := rate_pos γ lam κ ss hγ hl0 hκ hss
  set ρ := rate γ lam κ Ms with hρ_def
  -- Mass bounds: `lo M* ≤ M ≤ hi M*`.
  have hMlo : lo * Ms ≤ M := by
    rw [hMs_def, hM_def, mul_sum]
    exact sum_le_sum (fun j _ => by nlinarith [hb_lo j, hκ j])
  have hMhi : M ≤ hi * Ms := by
    rw [hMs_def, hM_def, mul_sum]
    exact sum_le_sum (fun j _ => by nlinarith [hb_hi j, hκ j])
  have hM : 0 < M := lt_of_lt_of_le (mul_pos hlo hMs) hMlo
  set q := Ms / M with hq_def
  have hq : 0 < q := div_pos hMs hM
  have hqlo : q * lo ≤ 1 := by
    rw [hq_def, div_mul_eq_mul_div, div_le_one hM]; linarith
  have hqhi : 1 ≤ q * hi := by
    rw [hq_def, div_mul_eq_mul_div, one_le_div hM]; linarith
  refine ⟨ρ * (q * lo) + (1 - ρ), ρ * (q * hi) + (1 - ρ), ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos hq hlo]
  · intro i
    have hw := weight_le_rate γ lam κ ss hγ hl0 hκ hss i
    have hw0 := (weight_pos γ lam κ ss hγ hl0 hκ hss i).le
    rw [step_mix γ lam κ ss s hγ hl1 hκ hss hf hM i]
    have hssi := hss.1 i
    have h1 : weight γ lam κ Ms i * q * (lo * ss i) ≤ weight γ lam κ Ms i * q * s i :=
      mul_le_mul_of_nonneg_left (hb_lo i) (mul_nonneg hw0 hq.le)
    -- `ρ (q lo - 1) ≤ w_i (q lo - 1)` since `q lo ≤ 1`.
    have h2 : ρ * (q * lo - 1) ≤ weight γ lam κ Ms i * (q * lo - 1) :=
      mul_le_mul_of_nonpos_right hw (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h2 hssi]
  · intro i
    have hw := weight_le_rate γ lam κ ss hγ hl0 hκ hss i
    have hw0 := (weight_pos γ lam κ ss hγ hl0 hκ hss i).le
    rw [step_mix γ lam κ ss s hγ hl1 hκ hss hf hM i]
    have hssi := hss.1 i
    have h1 : weight γ lam κ Ms i * q * s i ≤ weight γ lam κ Ms i * q * (hi * ss i) :=
      mul_le_mul_of_nonneg_left (hb_hi i) (mul_nonneg hw0 hq.le)
    have h2 : weight γ lam κ Ms i * (q * hi - 1) ≤ ρ * (q * hi - 1) :=
      mul_le_mul_of_nonneg_right hw (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h2 hssi]
  · -- `(hi' - lo') / lo' ≤ ρ q (hi - lo) / (q lo)`.
    have hlo' : q * lo ≤ ρ * (q * lo) + (1 - ρ) := by nlinarith
    have hpos : 0 < ρ * (q * lo) + (1 - ρ) := by nlinarith [mul_pos hq hlo]
    rw [div_sub_one hpos.ne', div_sub_one hlo.ne', div_le_iff₀ hpos]
    have hhl : lo ≤ hi := by
      by_contra h
      have h' : hi < lo := not_le.mp h
      nlinarith
    have key : ρ * (q * hi) + (1 - ρ) - (ρ * (q * lo) + (1 - ρ)) = ρ * q * (hi - lo) := by ring
    rw [key]
    have e : ρ * ((hi - lo) / lo) * (ρ * (q * lo) + (1 - ρ)) ≥ ρ * ((hi - lo) / lo) * (q * lo) :=
      mul_le_mul_of_nonneg_left hlo' (mul_nonneg hρ0.le (div_nonneg (by linarith) hlo.le))
    have e2 : ρ * ((hi - lo) / lo) * (q * lo) = ρ * q * (hi - lo) := by
      field_simp
    linarith

/-- Concrete witness. Two savers with saving fractions `5 / 8` and `1 / 4`,
issuance growth `γ = 1`, equal-sharing weight `λ = 0`, stationary split
`![2 / 3, 1 / 3]` and current split `![1 / 2, 1 / 2]`, which satisfies
`(3 / 4) • s* ≤ s ≤ (3 / 2) • s*` coordinatewise: one step shrinks the
ratio spread by the factor `rate`, by `ratio_step`. -/
theorem ratio_step_witness :
    ∃ lo' hi' : ℝ, 0 < lo' ∧
      (∀ i, lo' * ![2 / 3, 1 / 3] i ≤ stepK 1 0 ![5 / 8, 1 / 4] ![1 / 2, 1 / 2] i) ∧
      (∀ i, stepK 1 0 ![5 / 8, 1 / 4] ![1 / 2, 1 / 2] i ≤ hi' * ![2 / 3, 1 / 3] i) ∧
      hi' / lo' - 1 ≤
        rate 1 0 ![5 / 8, 1 / 4] (∑ j, ![5 / 8, 1 / 4] j * ![2 / 3, 1 / 3] j) *
          (3 / 2 / (3 / 4) - 1) := by
  have hκ : ∀ i : Fin 2, (0 : ℝ) < (![5 / 8, 1 / 4] : Fin 2 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  have hs : Simplex (![2 / 3, 1 / 3] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hfix : stepK (1 : ℝ) (0 : ℝ) (![5 / 8, 1 / 4] : Fin 2 → ℝ)
      (![2 / 3, 1 / 3] : Fin 2 → ℝ) = (![2 / 3, 1 / 3] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> norm_num [stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two]
  exact ratio_step (1 : ℝ) (0 : ℝ) (![5 / 8, 1 / 4] : Fin 2 → ℝ)
    (![2 / 3, 1 / 3] : Fin 2 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ) (by norm_num)
    (by norm_num) (by norm_num) hκ hs hfix
    (fun i : Fin 2 => by fin_cases i <;> norm_num) (3 / 4 : ℝ) (3 / 2 : ℝ) (by norm_num)
    (fun i : Fin 2 => by fin_cases i <;> norm_num)
    (fun i : Fin 2 => by fin_cases i <;> norm_num)

/-- NEGATIVE. Drop the single named hypothesis `hf`
(`stepK γ lam κ ss = ss`, stationarity of the reference split) in the
same two-saver model: with reference and current split both `![0, 1]`
and `lo = hi = 1` every other hypothesis of `ratio_step` holds, but
household `0`'s new share is `1 / 4`, which cannot be at most
`hi' * 0 = 0`, so the `ratio_step` conclusion fails. -/
theorem ratio_step_NEGATIVE :
    ¬ ∃ lo' hi' : ℝ, 0 < lo' ∧
      (∀ i, lo' * ![0, 1] i ≤ stepK 1 0 ![5 / 8, 1 / 4] ![0, 1] i) ∧
      (∀ i, stepK 1 0 ![5 / 8, 1 / 4] ![0, 1] i ≤ hi' * ![0, 1] i) ∧
      hi' / lo' - 1 ≤
        rate 1 0 ![5 / 8, 1 / 4] (∑ j, ![5 / 8, 1 / 4] j * ![0, 1] j) * (1 / 1 - 1) := by
  rintro ⟨lo', hi', -, -, hbh, -⟩
  have h0 := hbh 0
  norm_num [stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two] at h0

end ManySaverRatio

#print axioms ManySaverRatio.weight_pos
#print axioms ManySaverRatio.weight_lt_one
#print axioms ManySaverRatio.weight_le_rate
#print axioms ManySaverRatio.rate_lt_one
#print axioms ManySaverRatio.rate_pos
#print axioms ManySaverRatio.step_mix
#print axioms ManySaverRatio.ratio_step
#print axioms ManySaverRatio.ratio_step_witness
#print axioms ManySaverRatio.ratio_step_NEGATIVE
