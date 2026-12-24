/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopWorkers

/-!
# Patient workers who save: the joint fixed point (reversal 5, second part)

**Status: PROVED.**

`CompleteLoopWorkers` proved that a worker no more patient than every
owner holds no claims by choice, and that a more patient worker strictly
gains by saving. This file builds the economy in which such workers do
save. Every household `j` has patience `β_j`, a labour share `ℓ_j` and
starting claims `x0_j K0`. Households are log savers who see their
future net wages: their total wealth is claims at return `g` plus human
wealth, the value at `g` of their future net wages. Human wealth depends
on the capital path, and the capital path depends on everyone's saving,
so the economy is a joint fixed point.

## The fixed point in closed form

On the AK core with no disturbances, the net wage per unit of labour is
`ω K_t` with `ω = A ((1 - α) - u φ)` (`φ` the constant funding). Let
`S_t = ∑_k K_{t+k} g^(-k)` be the value of the capital path. Households'
total wealth grows at `g β_j`, so `g K_t + ω S_t = ∑_j T_j (g β_j)^t`, and
the bounded solution is `S_t = ∑_j T_j (g β_j)^t / den_j` with
`den_j = g + ω - g β_j`. The starting total wealth
`T_j = g x0_j K0 + ℓ_j ω S_0` depends on `S_0`, which must solve one
linear equation (`humanWealth_fixed_point`): this is the joint fixed
point, and it has exactly one solution because `∑ ℓ_j ω/den_j < 1`.

## Results

- `humanWealth_fixed_point` (**PROVED**, Gate D for this economy): the
  value of the capital path that households use to price their human
  wealth is the unique fixed point of the map it induces.
- `households_close` (**PROVED**): capital starts at `K0`, stays
  positive and below `K0` (when every `g β_j ≤ 1`); claims clear
  (`∑_j F_j = K`); claims start at `x0_j K0`; every household's budget
  holds; new saving equals investment; goods balance with the levy; the
  dated price clears; the institution stays in K_I; every household's
  plan is optimal among all no-borrowing plans up to `β^T/(1-β)` at
  every horizon `T` (`household_optimal`), so no plan beats it by any
  `ε > 0` for long; and, under `PatientLabour` (every household with
  labour is a most patient household), claims are never negative.
- `patient_labour_no_borrowing`: `PatientLabour` implies no borrowing.

**Witness.** `household_witness`: a worker with patience `9/10`, all
the labour and a tenth of the claims, and an owner with patience `1/4`
and no labour, on the complete core's economy. The worker buys claims:
its holding rises from 1000 at date 0. With `CompleteLoopWorkers`
`patient_worker_saves_NEGATIVE`, this is the case where "workers hold no
claims" fails, now built.

**NEGATIVE.** `fails_without_patient_labour`: drop `PatientLabour` (the
worker has patience `1/4`, the owner `9/10`); the unconstrained optimal
plan makes the worker borrow at date 1, so no-borrowing fails.

**Not built.** The mixed case, where impatient workers hit the
no-borrowing limit while others save: the set of constrained households
becomes part of the fixed point. `CompleteLoopWorkers` covers the case
where all workers are constrained and own nothing.
-/

namespace CompleteLoopHouseholds

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  EndogenousLoopGaps EndogenousLoopKappa CompleteLoopCore CompleteLoopWorkers

variable {H κ J : Type*} [Fintype H] [Fintype κ] [Fintype J]

/-- Constant funding per date with no disturbances. -/
noncomputable def phi (s0 : InstitutionalState) : ℝ := 4 * (adminCost s0 : ℝ)

/-- Net wage per unit of labour and of capital. -/
noncomputable def omega (P : CanonicalPrimitives H κ J) (u : ℝ) (s0 : InstitutionalState) : ℝ :=
  P.A * ((1 - P.α) - u * phi s0)

/-- The household data and standing conditions. -/
structure HReg (P : CanonicalPrimitives H κ J) (ℓ : H → ℝ) (u : ℝ) (s0 : InstitutionalState) :
    Prop where
  reg : Regular P
  β_lt_one : ∀ j, P.β j < 1
  ℓ_nonneg : ∀ j, 0 ≤ ℓ j
  ℓ_sum : (∑ j, ℓ j) = 1
  levy : u * phi s0 < 1 - P.α

variable {P : CanonicalPrimitives H κ J} {ℓ : H → ℝ} {u : ℝ} {s0 : InstitutionalState}

noncomputable def den (P : CanonicalPrimitives H κ J) (u : ℝ) (s0 : InstitutionalState) (j : H) :
    ℝ :=
  growth P + omega P u s0 - growth P * P.β j

noncomputable def coef (P : CanonicalPrimitives H κ J) (ℓ : H → ℝ) (u : ℝ)
    (s0 : InstitutionalState) : ℝ :=
  1 - ∑ j, ℓ j * omega P u s0 / den P u s0 j

/-- The value of the capital path at date 0. -/
noncomputable def S0 (P : CanonicalPrimitives H κ J) (ℓ : H → ℝ) (u : ℝ)
    (s0 : InstitutionalState) : ℝ :=
  (∑ j, growth P * P.x0 j * P.K0 / den P u s0 j) / coef P ℓ u s0

/-- Starting total wealth. -/
noncomputable def T0 (P : CanonicalPrimitives H κ J) (ℓ : H → ℝ) (u : ℝ)
    (s0 : InstitutionalState) (j : H) : ℝ :=
  growth P * P.x0 j * P.K0 + ℓ j * omega P u s0 * S0 P ℓ u s0

/-- Total wealth at date `t`. -/
noncomputable def Tw (P : CanonicalPrimitives H κ J) (ℓ : H → ℝ) (u : ℝ)
    (s0 : InstitutionalState) (j : H) (t : ℕ) : ℝ :=
  T0 P ℓ u s0 j * (growth P * P.β j) ^ t

/-- The value of the capital path at date `t`. -/
noncomputable def Sv (P : CanonicalPrimitives H κ J) (ℓ : H → ℝ) (u : ℝ)
    (s0 : InstitutionalState) (t : ℕ) : ℝ :=
  ∑ j, Tw P ℓ u s0 j t / den P u s0 j

/-- Capital. -/
noncomputable def Kh (P : CanonicalPrimitives H κ J) (ℓ : H → ℝ) (u : ℝ)
    (s0 : InstitutionalState) (t : ℕ) : ℝ :=
  Sv P ℓ u s0 t - Sv P ℓ u s0 (t + 1) / growth P

/-- Claims held by household `j` entering date `t`. -/
noncomputable def Fh (P : CanonicalPrimitives H κ J) (ℓ : H → ℝ) (u : ℝ)
    (s0 : InstitutionalState) (j : H) (t : ℕ) : ℝ :=
  (Tw P ℓ u s0 j t - ℓ j * omega P u s0 * Sv P ℓ u s0 t) / growth P

/-- Household `j`'s consumption. -/
noncomputable def ch (P : CanonicalPrimitives H κ J) (ℓ : H → ℝ) (u : ℝ)
    (s0 : InstitutionalState) (j : H) (t : ℕ) : ℝ :=
  (1 - P.β j) * Tw P ℓ u s0 j t

/-! ## Algebra of the fixed point -/

theorem omega_pos (h : HReg P ℓ u s0) : 0 < omega P u s0 :=
  mul_pos h.reg.A_pos (by linarith [h.levy])

theorem den_pos (h : HReg P ℓ u s0) (j : H) : 0 < den P u s0 j := by
  unfold den
  have := mul_pos (growth_pos h.reg) (by linarith [h.β_lt_one j] : (0 : ℝ) < 1 - P.β j)
  have := omega_pos h
  nlinarith

theorem omega_lt_den (h : HReg P ℓ u s0) (j : H) : omega P u s0 < den P u s0 j := by
  unfold den
  have := mul_pos (growth_pos h.reg) (by linarith [h.β_lt_one j] : (0 : ℝ) < 1 - P.β j)
  nlinarith

theorem coef_pos [Nonempty H] (h : HReg P ℓ u s0) : 0 < coef P ℓ u s0 := by
  unfold coef
  obtain ⟨j0, hj0⟩ : ∃ j, 0 < ℓ j := by
    by_contra hne
    push Not at hne
    have : (∑ j, ℓ j) ≤ 0 := Finset.sum_nonpos (fun j _ => hne j)
    linarith [h.ℓ_sum]
  have hlt : (∑ j, ℓ j * omega P u s0 / den P u s0 j) < ∑ j, ℓ j := by
    apply Finset.sum_lt_sum
    · intro j _
      rw [mul_div_assoc]
      exact mul_le_of_le_one_right (h.ℓ_nonneg j)
        ((div_le_one (den_pos h j)).mpr (omega_lt_den h j).le)
    · refine ⟨j0, Finset.mem_univ _, ?_⟩
      rw [mul_div_assoc]
      exact mul_lt_of_lt_one_right hj0 ((div_lt_one (den_pos h j0)).mpr (omega_lt_den h j0))
  linarith [h.ℓ_sum]

theorem S0_pos [Nonempty H] (h : HReg P ℓ u s0) : 0 < S0 P ℓ u s0 := by
  unfold S0
  refine div_pos (Finset.sum_pos (fun j _ => div_pos (mul_pos (mul_pos (growth_pos h.reg)
    (h.reg.x0_pos j)) h.reg.K0_pos) (den_pos h j)) Finset.univ_nonempty) (coef_pos h)

theorem T0_pos [Nonempty H] (h : HReg P ℓ u s0) (j : H) : 0 < T0 P ℓ u s0 j := by
  unfold T0
  have := mul_pos (mul_pos (growth_pos h.reg) (h.reg.x0_pos j)) h.reg.K0_pos
  have := mul_nonneg (mul_nonneg (h.ℓ_nonneg j) (omega_pos h).le) (S0_pos h).le
  linarith

/-- **The joint fixed point (PROVED, Gate D for this economy).** The
value of the capital path is the unique solution of the human-wealth
equation `s = ∑_j (g x0_j K0 + ℓ_j ω s)/den_j`, and `Sv 0` is it. -/
theorem humanWealth_fixed_point [Nonempty H] (h : HReg P ℓ u s0) :
    Sv P ℓ u s0 0 = S0 P ℓ u s0 ∧
    ∀ s, s = (∑ j, (growth P * P.x0 j * P.K0 + ℓ j * omega P u s0 * s) / den P u s0 j) →
      s = S0 P ℓ u s0 := by
  have hc := coef_pos h
  have hsplit : ∀ s, (∑ j, (growth P * P.x0 j * P.K0 + ℓ j * omega P u s0 * s) / den P u s0 j)
      = (∑ j, growth P * P.x0 j * P.K0 / den P u s0 j)
        + s * (∑ j, ℓ j * omega P u s0 / den P u s0 j) := by
    intro s
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [add_div]; ring)
  have hS0 : S0 P ℓ u s0 * coef P ℓ u s0 = ∑ j, growth P * P.x0 j * P.K0 / den P u s0 j := by
    unfold S0; rw [div_mul_cancel₀ _ hc.ne']
  refine ⟨?_, fun s hs => ?_⟩
  · unfold Sv Tw
    simp only [pow_zero, mul_one]
    have := hsplit (S0 P ℓ u s0)
    unfold T0
    rw [this]
    unfold coef at hS0
    linarith
  · rw [hsplit s] at hs
    have h1 : s * coef P ℓ u s0 = ∑ j, growth P * P.x0 j * P.K0 / den P u s0 j := by
      unfold coef; linarith
    rw [← hS0] at h1
    exact mul_right_cancel₀ hc.ne' h1

/-- `g K_t + ω S_t` is total wealth. -/
theorem wealth_identity [Nonempty H] (h : HReg P ℓ u s0) (t : ℕ) :
    growth P * Kh P ℓ u s0 t + omega P u s0 * Sv P ℓ u s0 t = ∑ j, Tw P ℓ u s0 j t := by
  have hg := growth_pos h.reg
  unfold Kh Sv
  rw [mul_sub, mul_div_cancel₀ _ hg.ne', Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hd := den_pos h j
  unfold Tw
  rw [pow_succ]
  unfold den at hd ⊢
  field_simp
  ring

/-- Capital in closed form. -/
theorem Kh_eq [Nonempty H] (h : HReg P ℓ u s0) (t : ℕ) :
    Kh P ℓ u s0 t = ∑ j, Tw P ℓ u s0 j t * (1 - P.β j) / den P u s0 j := by
  have hg := growth_pos h.reg
  unfold Kh Sv
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold Tw
  rw [pow_succ]
  have hd := den_pos h j
  field_simp

theorem Kh_pos [Nonempty H] (h : HReg P ℓ u s0) (t : ℕ) : 0 < Kh P ℓ u s0 t := by
  rw [Kh_eq h]
  refine Finset.sum_pos (fun j _ => div_pos (mul_pos (mul_pos (T0_pos h j)
    (pow_pos (mul_pos (growth_pos h.reg) (h.reg.β_pos j)) t))
    (by linarith [h.β_lt_one j])) (den_pos h j)) Finset.univ_nonempty

theorem Kh_zero [Nonempty H] (h : HReg P ℓ u s0) : Kh P ℓ u s0 0 = P.K0 := by
  have hw := wealth_identity h 0
  have hS := (humanWealth_fixed_point h).1
  rw [hS] at hw
  unfold Tw at hw
  simp only [pow_zero, mul_one] at hw
  unfold T0 at hw
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum] at hw
  rw [h.reg.x0_sum, ← Finset.sum_mul, h.ℓ_sum] at hw
  have hg := growth_pos h.reg
  have : growth P * Kh P ℓ u s0 0 = growth P * P.K0 := by
    linarith
  exact mul_left_cancel₀ hg.ne' this

/-- With every `g β_j ≤ 1`, capital never rises above its start. -/
theorem Kh_le [Nonempty H] (h : HReg P ℓ u s0) (hgb : ∀ j, growth P * P.β j ≤ 1) (t : ℕ) :
    Kh P ℓ u s0 t ≤ P.K0 := by
  rw [← Kh_zero h, Kh_eq h, Kh_eq h]
  refine Finset.sum_le_sum (fun j _ => ?_)
  unfold Tw
  simp only [pow_zero, mul_one]
  have hd := den_pos h j
  apply div_le_div_of_nonneg_right _ hd.le
  have hb : 0 ≤ 1 - P.β j := by linarith [h.β_lt_one j]
  have hp : (growth P * P.β j) ^ t ≤ 1 :=
    pow_le_one₀ (mul_pos (growth_pos h.reg) (h.reg.β_pos j)).le (hgb j)
  have hT := (T0_pos h j).le
  nlinarith [mul_le_mul_of_nonneg_left hp hT]

/-- Claims clear. -/
theorem claims_clear [Nonempty H] (h : HReg P ℓ u s0) (t : ℕ) :
    (∑ j, Fh P ℓ u s0 j t) = Kh P ℓ u s0 t := by
  have hg := growth_pos h.reg
  unfold Fh
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h.ℓ_sum,
    ← wealth_identity h t]
  field_simp
  ring

theorem Fh_zero [Nonempty H] (h : HReg P ℓ u s0) (j : H) :
    Fh P ℓ u s0 j 0 = P.x0 j * P.K0 := by
  have hg := growth_pos h.reg
  unfold Fh
  rw [(humanWealth_fixed_point h).1]
  unfold Tw T0
  simp only [pow_zero, mul_one]
  field_simp
  ring

/-- Every household's budget: consumption plus new claims equals claims
at return `g` plus net wages. -/
theorem budget [Nonempty H] (h : HReg P ℓ u s0) (j : H) (t : ℕ) :
    ch P ℓ u s0 j t + Fh P ℓ u s0 j (t + 1)
      = growth P * Fh P ℓ u s0 j t + ℓ j * (omega P u s0 * Kh P ℓ u s0 t) := by
  have hg := growth_pos h.reg
  unfold ch Fh Kh Tw
  rw [pow_succ]
  field_simp
  ring

/-! ## Optimality -/

/-- **Household optimality.** Any plan with no borrowing, from the same
starting claims and the same net wages, is worth at most `β^T/(1-β)`
more than the household's plan at horizon `T`. -/
theorem household_optimal [Nonempty H] (h : HReg P ℓ u s0) (j : H) (T : ℕ) {c F : ℕ → ℝ}
    (hF0 : F 0 = Fh P ℓ u s0 j 0) (hFn : ∀ t, 0 ≤ F t) (hc : ∀ t, t < T → 0 < c t)
    (hb : ∀ t, t < T → c t + F (t + 1)
      = growth P * F t + ℓ j * (omega P u s0 * Kh P ℓ u s0 t)) :
    util (P.β j) c T ≤ util (P.β j) (ch P ℓ u s0 j) T + P.β j ^ T / (1 - P.β j) := by
  have hg := growth_pos h.reg
  have hβ := h.reg.β_pos j
  have h1β : 0 < 1 - P.β j := by linarith [h.β_lt_one j]
  have hTw : ∀ t, 0 < Tw P ℓ u s0 j t := fun t =>
    mul_pos (T0_pos h j) (pow_pos (mul_pos hg hβ) t)
  have hch : ∀ t, 0 < ch P ℓ u s0 j t := fun t => mul_pos h1β (hTw t)
  set lam : ℕ → ℝ := fun t => P.β j ^ t / ch P ℓ u s0 j t with hlam
  have hlam_succ : ∀ t, growth P * lam (t + 1) = lam t := by
    intro t
    simp only [hlam]
    unfold ch Tw
    rw [pow_succ, pow_succ]
    have := (hTw t).ne'
    unfold Tw at this
    field_simp
  set D : ℕ → ℝ := fun t => F t - Fh P ℓ u s0 j t with hD
  -- the multiplier-weighted consumption gap telescopes
  have htel : ∀ n, n ≤ T →
      (∑ t ∈ Finset.range n, lam t * (c t - ch P ℓ u s0 j t)) = -(growth P * lam n * D n) := by
    intro n
    induction n with
    | zero => intro _; simp [hD, hF0]
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega)]
      have hbn := hb n (by omega)
      have hbs := budget h j n
      have e : c n - ch P ℓ u s0 j n = growth P * D n - D (n + 1) := by
        simp only [hD]; linarith
      rw [e]
      have := hlam_succ n
      have e2 : growth P * lam (n + 1) * D (n + 1) = lam n * D (n + 1) := by rw [this]
      rw [e2]
      ring
  have hgap := htel T le_rfl
  -- concavity
  have hlog : ∀ t ∈ Finset.range T, P.β j ^ t * Real.log (c t)
      ≤ P.β j ^ t * Real.log (ch P ℓ u s0 j t) + lam t * (c t - ch P ℓ u s0 j t) := by
    intro t ht
    have hct := hc t (Finset.mem_range.mp ht)
    have hl := Real.log_le_sub_one_of_pos (div_pos hct (hch t))
    rw [Real.log_div hct.ne' (hch t).ne'] at hl
    have e : lam t * (c t - ch P ℓ u s0 j t) = P.β j ^ t * (c t / ch P ℓ u s0 j t - 1) := by
      simp only [hlam]; field_simp [(hch t).ne']
    rw [e]
    nlinarith [pow_pos hβ t]
  have hsum := Finset.sum_le_sum hlog
  rw [Finset.sum_add_distrib, hgap] at hsum
  -- the tail term
  have htail : -(growth P * lam T * D T) ≤ P.β j ^ T / (1 - P.β j) := by
    simp only [hD, hlam]
    have hF := hFn T
    have hFh : Fh P ℓ u s0 j T ≤ Tw P ℓ u s0 j T / growth P := by
      unfold Fh
      apply div_le_div_of_nonneg_right _ hg.le
      have := mul_nonneg (mul_nonneg (h.ℓ_nonneg j) (omega_pos h).le)
        (show 0 ≤ Sv P ℓ u s0 T from Finset.sum_nonneg (fun k _ =>
          div_nonneg (mul_pos (T0_pos h k) (pow_pos (mul_pos hg (h.reg.β_pos k)) T)).le
            (den_pos h k).le))
      linarith
    have hl0 : 0 ≤ P.β j ^ T / ch P ℓ u s0 j T := div_nonneg (pow_pos hβ T).le (hch T).le
    have : -(growth P * (P.β j ^ T / ch P ℓ u s0 j T) * (F T - Fh P ℓ u s0 j T))
        ≤ growth P * (P.β j ^ T / ch P ℓ u s0 j T) * (Tw P ℓ u s0 j T / growth P) := by
      have := mul_nonneg (mul_nonneg hg.le hl0) hF
      have h2 := mul_le_mul_of_nonneg_left hFh (mul_nonneg hg.le hl0)
      nlinarith
    refine le_trans this (le_of_eq ?_)
    unfold ch
    field_simp [(hTw T).ne']
  unfold util
  linarith

/-! ## No borrowing -/

/-- Every household with labour is a most patient household. -/
def PatientLabour (P : CanonicalPrimitives H κ J) (ℓ : H → ℝ) : Prop :=
  ∀ j, 0 < ℓ j → ∀ k, P.β k ≤ P.β j

/-- **No borrowing when labour sits with the most patient.** -/
theorem patient_labour_no_borrowing [Nonempty H] (h : HReg P ℓ u s0) (hPL : PatientLabour P ℓ)
    (j : H) (t : ℕ) : 0 ≤ Fh P ℓ u s0 j t := by
  have hg := growth_pos h.reg
  have hTw : ∀ k, 0 ≤ Tw P ℓ u s0 k t := fun k =>
    (mul_pos (T0_pos h k) (pow_pos (mul_pos hg (h.reg.β_pos k)) t)).le
  unfold Fh
  apply div_nonneg _ hg.le
  rcases (h.ℓ_nonneg j).eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [zero_mul, sub_zero]; exact hTw j
  · have hle : Sv P ℓ u s0 t ≤ (growth P * P.β j) ^ t * S0 P ℓ u s0 := by
      rw [← (humanWealth_fixed_point h).1]
      unfold Sv Tw
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k _ => ?_)
      simp only [pow_zero, mul_one]
      have hd := den_pos h k
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hd]
      have hp : (growth P * P.β k) ^ t ≤ (growth P * P.β j) ^ t :=
        pow_le_pow_left₀ (mul_pos hg (h.reg.β_pos k)).le
          (mul_le_mul_of_nonneg_left (hPL j hpos k) hg.le) t
      nlinarith [(T0_pos h k).le]
    have hT : ℓ j * omega P u s0 * S0 P ℓ u s0 ≤ T0 P ℓ u s0 j := by
      unfold T0
      have := mul_pos (mul_pos hg (h.reg.x0_pos j)) h.reg.K0_pos
      linarith
    have hk : 0 ≤ ℓ j * omega P u s0 := mul_nonneg (h.ℓ_nonneg j) (omega_pos h).le
    have hpw : 0 ≤ (growth P * P.β j) ^ t := (pow_pos (mul_pos hg (h.reg.β_pos j)) t).le
    unfold Tw
    nlinarith [mul_le_mul_of_nonneg_left hle hk, mul_le_mul_of_nonneg_left hT hpw]

/-! ## The headline -/

/-- **Saving workers and owners close the loop (PROVED).** -/
theorem households_close [Nonempty H] (h : HReg P ℓ u s0) (hgb : ∀ j, growth P * P.β j ≤ 1)
    (hCap : FirmOptimalComputeDemand.Cstar P.A P.α P.γ P.K0 P.Lbar
      (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j)
    (hs0 : InstitutionalViability s0) :
    (Sv P ℓ u s0 0 = S0 P ℓ u s0 ∧
      ∀ s, s = (∑ j, (growth P * P.x0 j * P.K0 + ℓ j * omega P u s0 * s) / den P u s0 j) →
        s = S0 P ℓ u s0) ∧
    Kh P ℓ u s0 0 = P.K0 ∧
    (∀ t, 0 < Kh P ℓ u s0 t ∧ Kh P ℓ u s0 t ≤ P.K0) ∧
    (∀ t, (∑ j, Fh P ℓ u s0 j t) = Kh P ℓ u s0 t) ∧
    (∀ j, Fh P ℓ u s0 j 0 = P.x0 j * P.K0) ∧
    (∀ j t, ch P ℓ u s0 j t + Fh P ℓ u s0 j (t + 1)
      = growth P * Fh P ℓ u s0 j t + ℓ j * (omega P u s0 * Kh P ℓ u s0 t)) ∧
    (∀ t, Kh P ℓ u s0 (t + 1) - (1 - P.δ) * Kh P ℓ u s0 t
      = ∑ j, (Fh P ℓ u s0 j (t + 1) - (1 - P.δ) * Fh P ℓ u s0 j t)) ∧
    (∀ t, ((maintenanceAction (instPath s0 (fun _ => Disturbance.none) t)).funding : ℝ)
      = phi s0) ∧
    (∀ t, (∑ j, ch P ℓ u s0 j t) + (Kh P ℓ u s0 (t + 1) - (1 - P.δ) * Kh P ℓ u s0 t)
      + u * phi s0 * (P.A * Kh P ℓ u s0 t) = P.A * Kh P ℓ u s0 t) ∧
    (∀ t, DatedPriceClears P (stateOf P (Kh P ℓ u s0 t, fun j => Fh P ℓ u s0 j t / Kh P ℓ u s0 t))) ∧
    (∀ t, InstitutionalViability (instPath s0 (fun _ => Disturbance.none) t) ∧
      instPath s0 (fun _ => Disturbance.none) t ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
    (∀ j t, 0 < ch P ℓ u s0 j t) ∧
    (∀ j T (c F : ℕ → ℝ), F 0 = Fh P ℓ u s0 j 0 → (∀ t, 0 ≤ F t) → (∀ t, t < T → 0 < c t) →
      (∀ t, t < T → c t + F (t + 1) = growth P * F t + ℓ j * (omega P u s0 * Kh P ℓ u s0 t)) →
      util (P.β j) c T ≤ util (P.β j) (ch P ℓ u s0 j) T + P.β j ^ T / (1 - P.β j)) ∧
    (PatientLabour P ℓ → ∀ j t, 0 ≤ Fh P ℓ u s0 j t) := by
  have hg := growth_pos h.reg
  have hclear := claims_clear h
  refine ⟨humanWealth_fixed_point h, Kh_zero h, fun t => ⟨Kh_pos h t, Kh_le h hgb t⟩, hclear,
    Fh_zero h, budget h, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ⟨instPath_viable s0 hs0 _ t, viable_subset_kernel (instPath_viable s0 hs0 _ t)⟩,
    fun j t => mul_pos (by linarith [h.β_lt_one j])
      (mul_pos (T0_pos h j) (pow_pos (mul_pos hg (h.reg.β_pos j)) t)),
    fun j T c F h0 hn hc hb => household_optimal h j T h0 hn hc hb,
    fun hPL => patient_labour_no_borrowing h hPL⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hclear, hclear]
  · have := fundingPath_none s0 t
    unfold fundingPath at this
    rw [this]; rfl
  · -- goods balance
    have hsum : (∑ j, ch P ℓ u s0 j t)
        = growth P * Kh P ℓ u s0 t + omega P u s0 * Kh P ℓ u s0 t - Kh P ℓ u s0 (t + 1) := by
      have e : ∀ j, ch P ℓ u s0 j t = growth P * Fh P ℓ u s0 j t
          + ℓ j * (omega P u s0 * Kh P ℓ u s0 t) - Fh P ℓ u s0 j (t + 1) := fun j => by
        linarith [budget h j t]
      rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, h.ℓ_sum, hclear, hclear]
      ring
    rw [hsum]
    unfold omega growth
    ring
  · have hK := Kh_pos h t
    have hfit : FirmOptimalComputeDemand.Cstar P.A P.α P.γ (Kh P ℓ u s0 t) P.Lbar
        (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j :=
      le_trans (cstar_mono_K h.reg.A_pos.le h.reg.α_pos.le h.reg.γ_pos.le h.reg.γ_lt_one
        h.reg.Lbar_pos.le h.reg.unitCost_pos hK.le (Kh_le h hgb t)) hCap
    obtain ⟨w, r, C, cons, invG, Mh, alloc, hh⟩ := (unitCost_clears_iff P h.reg hK).mpr hfit
    exact ⟨w, r, _, C, cons, invG, Mh, alloc, hh, fun k => rfl⟩

/-! ## Witness -/

/-- A saving worker (patience `9/10`, all the labour, a tenth of the
claims) and an owner (patience `1/4`, no labour) on the complete core's
economy. -/
noncomputable def housePar : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { shrinkPar with β := ![9 / 10, 1 / 4], x0 := ![1 / 10, 9 / 10] }

noncomputable def houseL : Fin 2 → ℝ := ![1, 0]

theorem housePar_regular : Regular housePar :=
  { shrinkPar_regular with
    β_pos := fun i => by fin_cases i <;> norm_num [housePar]
    x0_pos := fun i => by fin_cases i <;> norm_num [housePar]
    x0_sum := by norm_num [housePar, Fin.sum_univ_two] }

theorem housePar_growth : growth housePar = 1 := by norm_num [growth, housePar, shrinkPar]

theorem phi_canonical : phi canonicalInstitutionalState = 400 := by
  norm_num [phi, canonicalInstitutionalState, adminCost]

theorem house_reg : HReg housePar houseL (1 / 1000) canonicalInstitutionalState where
  reg := housePar_regular
  β_lt_one := fun i => by fin_cases i <;> norm_num [housePar]
  ℓ_nonneg := fun i => by fin_cases i <;> norm_num [houseL]
  ℓ_sum := by norm_num [houseL, Fin.sum_univ_two]
  levy := by rw [phi_canonical]; norm_num [housePar, shrinkPar]

theorem house_omega : omega housePar (1 / 1000) canonicalInstitutionalState = 1 / 5 := by
  rw [omega, phi_canonical]; norm_num [housePar, shrinkPar]

theorem house_S0 : S0 housePar houseL (1 / 1000) canonicalInstitutionalState = 730000 / 19 := by
  unfold S0 coef den
  rw [house_omega, housePar_growth]
  simp [Fin.sum_univ_two, housePar, shrinkPar, houseL]
  norm_num

/-- **Witness.** The worker's claims rise from 1000 at date 0 to
`40500/19` at date 1: the patient worker saves and owns. Labour sits
with the most patient household, so no household ever borrows. -/
theorem household_witness :
    Fh housePar houseL (1 / 1000) canonicalInstitutionalState 0 0 = 1000 ∧
    Fh housePar houseL (1 / 1000) canonicalInstitutionalState 0 1 = 40500 / 19 ∧
    PatientLabour housePar houseL ∧
    (∀ j t, 0 ≤ Fh housePar houseL (1 / 1000) canonicalInstitutionalState j t) ∧
    (∀ j, growth housePar * housePar.β j ≤ 1) ∧
    FirmOptimalComputeDemand.Cstar housePar.A housePar.α housePar.γ housePar.K0 housePar.Lbar
      (JointComputeFactorChoice.unitCost housePar.q housePar.a) ≤ ∑ j, housePar.cap j := by
  have hPL : PatientLabour housePar houseL := by
    intro j hj k
    fin_cases j
    · fin_cases k <;> norm_num [housePar]
    · norm_num [houseL] at hj
  refine ⟨?_, ?_, hPL, patient_labour_no_borrowing house_reg hPL, fun j => ?_,
    shrinkPar_priceCapacity.2⟩
  · rw [Fh_zero house_reg]; norm_num [housePar, shrinkPar]
  · unfold Fh Sv Tw T0 den
    rw [house_omega, housePar_growth, house_S0]
    simp [Fin.sum_univ_two, housePar, shrinkPar, houseL]
    norm_num
  · rw [housePar_growth]; fin_cases j <;> norm_num [housePar]

/-! ## NEGATIVE: drop `PatientLabour` -/

/-- The same economy with the patiences swapped: the worker has patience
`1/4`, the owner `9/10`. -/
noncomputable def impPar : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { shrinkPar with β := ![1 / 4, 9 / 10], x0 := ![1 / 10, 9 / 10] }

theorem impPar_regular : Regular impPar :=
  { shrinkPar_regular with
    β_pos := fun i => by fin_cases i <;> norm_num [impPar]
    x0_pos := fun i => by fin_cases i <;> norm_num [impPar]
    x0_sum := by norm_num [impPar, Fin.sum_univ_two] }

theorem impPar_growth : growth impPar = 1 := by norm_num [growth, impPar, shrinkPar]

theorem imp_reg : HReg impPar houseL (1 / 1000) canonicalInstitutionalState where
  reg := impPar_regular
  β_lt_one := fun i => by fin_cases i <;> norm_num [impPar]
  ℓ_nonneg := fun i => by fin_cases i <;> norm_num [houseL]
  ℓ_sum := by norm_num [houseL, Fin.sum_univ_two]
  levy := by rw [phi_canonical]; norm_num [impPar, shrinkPar]

/-- **NEGATIVE (drops `PatientLabour`, keeps every other hypothesis).**
With the labour at the impatient household, its optimal plan borrows:
its claims are `-10950/3` at date 1, so no-borrowing fails. -/
theorem fails_without_patient_labour :
    HReg impPar houseL (1 / 1000) canonicalInstitutionalState ∧
    (∀ j, growth impPar * impPar.β j ≤ 1) ∧
    FirmOptimalComputeDemand.Cstar impPar.A impPar.α impPar.γ impPar.K0 impPar.Lbar
      (JointComputeFactorChoice.unitCost impPar.q impPar.a) ≤ ∑ j, impPar.cap j ∧
    ¬ PatientLabour impPar houseL ∧
    Fh impPar houseL (1 / 1000) canonicalInstitutionalState 0 1 = -10950 / 3 := by
  have hom : omega impPar (1 / 1000) canonicalInstitutionalState = 1 / 5 := by
    rw [omega, phi_canonical]; norm_num [impPar, shrinkPar]
  have hS : S0 impPar houseL (1 / 1000) canonicalInstitutionalState = 118000 / 3 := by
    unfold S0 coef den
    rw [hom, impPar_growth]
    simp [Fin.sum_univ_two, impPar, shrinkPar, houseL]
    norm_num
  refine ⟨imp_reg, fun j => ?_, shrinkPar_priceCapacity.2, fun hPL => ?_, ?_⟩
  · rw [impPar_growth]; fin_cases j <;> norm_num [impPar]
  · have := hPL 0 (by norm_num [houseL]) 1
    norm_num [impPar] at this
  · unfold Fh Sv Tw T0 den
    rw [hom, impPar_growth, hS]
    simp [Fin.sum_univ_two, impPar, shrinkPar, houseL]
    norm_num

end CompleteLoopHouseholds

#print axioms CompleteLoopHouseholds.omega_pos
#print axioms CompleteLoopHouseholds.den_pos
#print axioms CompleteLoopHouseholds.omega_lt_den
#print axioms CompleteLoopHouseholds.coef_pos
#print axioms CompleteLoopHouseholds.S0_pos
#print axioms CompleteLoopHouseholds.T0_pos
#print axioms CompleteLoopHouseholds.humanWealth_fixed_point
#print axioms CompleteLoopHouseholds.wealth_identity
#print axioms CompleteLoopHouseholds.Kh_eq
#print axioms CompleteLoopHouseholds.Kh_pos
#print axioms CompleteLoopHouseholds.Kh_zero
#print axioms CompleteLoopHouseholds.Kh_le
#print axioms CompleteLoopHouseholds.claims_clear
#print axioms CompleteLoopHouseholds.Fh_zero
#print axioms CompleteLoopHouseholds.budget
#print axioms CompleteLoopHouseholds.household_optimal
#print axioms CompleteLoopHouseholds.patient_labour_no_borrowing
#print axioms CompleteLoopHouseholds.households_close
#print axioms CompleteLoopHouseholds.housePar_regular
#print axioms CompleteLoopHouseholds.housePar_growth
#print axioms CompleteLoopHouseholds.phi_canonical
#print axioms CompleteLoopHouseholds.house_reg
#print axioms CompleteLoopHouseholds.house_omega
#print axioms CompleteLoopHouseholds.house_S0
#print axioms CompleteLoopHouseholds.household_witness
#print axioms CompleteLoopHouseholds.impPar_regular
#print axioms CompleteLoopHouseholds.impPar_growth
#print axioms CompleteLoopHouseholds.imp_reg
#print axioms CompleteLoopHouseholds.fails_without_patient_labour
