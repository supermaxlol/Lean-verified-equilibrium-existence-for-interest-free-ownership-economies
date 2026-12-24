/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CRRAValueIteration
import CRRAComputeHouseholds

/-!
# CRRA owners facing a changing return

**Status: PROVED.**

`CompleteLoopCRRA` gives CRRA owners at a constant return. On the
production core (`CompleteLoopProduction`) the return changes date by
date. This file solves the CRRA owner's problem on any return path whose
discounted factors `β R_{t+1}^{1-σ}` stay below a bound `k < 1`.

The one-step problem is Stage 768's (`CRRAValueIteration.T_hom`) at the
date's return, with one state. The dated value coefficients come from

  `z_t = 1 + ρ_t z_{t+1}`, `ρ_t = (β R_{t+1}^{1-σ})^{1/σ}`,

solved forward as `z_t = ∑_n ∏_{j<n} ρ_{t+j}`, and `A_t = z_t^σ`.

- `z_rec`, `z_bounds` (**PROVED**): the recursion holds and
  `1 ≤ z_t ≤ 1/(1 - k^{1/σ})`.
- `dated_crra_bellman` (**PROVED**): at every date and wealth the value
  `A_t W^{1-σ}/(1-σ)` is the greatest value of the one-step problem with
  continuation `A_{t+1}`, and it is attained at the saving fraction
  `sOpt t = ρ_t z_{t+1} / z_t`.
- `sOpt_const`: at a constant return `sOpt` is Stage 1178's
  `savingShare`, the rule `CompleteLoopCRRA` uses.
- `constant_rule_fails_NEGATIVE`: with `σ = 2`, `β = 1/4`, return `4`
  at date one and `1` after, the optimal fraction at date zero is `1/3`;
  Stage 1178's constant-return rule at that date's return gives `1/4`,
  and its value is strictly lower. A changing return breaks the
  constant-return rule.

The general equilibrium with CRRA owners on the production core is not
built here: the owners' saving fractions depend on future returns, and
the returns depend on the capital the saving builds, a forward-looking
fixed point.
-/

namespace CompleteLoopCRRADated

open CRRAValueIteration Finset

/-- One state with probability one and no shock. -/
abbrev one1 : Fin 1 → ℝ := fun _ => 1

/-- The discounted factor at date `t`, Stage 768's `kap` at `R_{t+1}`. -/
noncomputable def kapT (σ β : ℝ) (R : ℕ → ℝ) (t : ℕ) : ℝ := kap σ β (R (t + 1)) one1 one1

theorem kapT_eq (σ β : ℝ) (R : ℕ → ℝ) (t : ℕ) : kapT σ β R t = β * R (t + 1) ^ (1 - σ) := by
  simp [kapT, kap]

/-- `ρ_t = κ_t^{1/σ}`. -/
noncomputable def rho (σ β : ℝ) (R : ℕ → ℝ) (t : ℕ) : ℝ := kapT σ β R t ^ (1 / σ)

/-- `∏_{j<n} ρ_{t+j}`. -/
noncomputable def prodRho (σ β : ℝ) (R : ℕ → ℝ) (t n : ℕ) : ℝ :=
  ∏ j ∈ range n, rho σ β R (t + j)

/-- `z_t = ∑_n ∏_{j<n} ρ_{t+j}`. -/
noncomputable def z (σ β : ℝ) (R : ℕ → ℝ) (t : ℕ) : ℝ := ∑' n, prodRho σ β R t n

/-- The dated value coefficient `A_t = z_t^σ`. -/
noncomputable def Acoef (σ β : ℝ) (R : ℕ → ℝ) (t : ℕ) : ℝ := z σ β R t ^ σ

/-- The optimal saving fraction at date `t`. -/
noncomputable def sOpt (σ β : ℝ) (R : ℕ → ℝ) (t : ℕ) : ℝ :=
  rho σ β R t * z σ β R (t + 1) / z σ β R t

/-- The hypotheses on the return path: positive returns and discounted
factors at most `k < 1`. -/
structure PathHyp (σ β : ℝ) (R : ℕ → ℝ) (k : ℝ) : Prop where
  σ_pos : 0 < σ
  σ_ne_one : σ ≠ 1
  β_pos : 0 < β
  R_pos : ∀ t, 0 < R t
  k_lt_one : k < 1
  bound : ∀ t, β * R (t + 1) ^ (1 - σ) ≤ k

variable {σ β k : ℝ} {R : ℕ → ℝ}

theorem kapT_pos (H : PathHyp σ β R k) (t : ℕ) : 0 < kapT σ β R t := by
  rw [kapT_eq]; exact mul_pos H.β_pos (Real.rpow_pos_of_pos (H.R_pos _) _)

theorem rho_pos (H : PathHyp σ β R k) (t : ℕ) : 0 < rho σ β R t :=
  Real.rpow_pos_of_pos (kapT_pos H t) _

theorem k_pos (H : PathHyp σ β R k) : 0 < k :=
  lt_of_lt_of_le (by rw [← kapT_eq]; exact kapT_pos H 0) (H.bound 0)

/-- The bound `r = k^{1/σ}` on every `ρ_t`. -/
theorem rho_le (H : PathHyp σ β R k) (t : ℕ) : rho σ β R t ≤ k ^ (1 / σ) := by
  unfold rho
  rw [kapT_eq]
  exact Real.rpow_le_rpow (le_of_lt (by rw [← kapT_eq]; exact kapT_pos H t)) (H.bound t)
    (le_of_lt (one_div_pos.mpr H.σ_pos))

theorem r_lt_one (H : PathHyp σ β R k) : k ^ (1 / σ) < 1 :=
  Real.rpow_lt_one (k_pos H).le H.k_lt_one (one_div_pos.mpr H.σ_pos)

theorem prodRho_nonneg (H : PathHyp σ β R k) (t n : ℕ) : 0 ≤ prodRho σ β R t n :=
  prod_nonneg fun _ _ => (rho_pos H _).le

theorem prodRho_le (H : PathHyp σ β R k) (t n : ℕ) :
    prodRho σ β R t n ≤ (k ^ (1 / σ)) ^ n := by
  calc prodRho σ β R t n ≤ ∏ _j ∈ range n, k ^ (1 / σ) :=
        Finset.prod_le_prod₀ (fun j _ => (rho_pos H _).le) (fun j _ => rho_le H _)
    _ = (k ^ (1 / σ)) ^ n := by rw [prod_const, card_range]

theorem summable_prodRho (H : PathHyp σ β R k) (t : ℕ) : Summable (prodRho σ β R t) :=
  Summable.of_nonneg_of_le (prodRho_nonneg H t) (prodRho_le H t)
    (summable_geometric_of_lt_one (Real.rpow_nonneg (k_pos H).le _) (r_lt_one H))

theorem prodRho_succ (t n : ℕ) :
    prodRho σ β R t (n + 1) = rho σ β R t * prodRho σ β R (t + 1) n := by
  unfold prodRho
  rw [prod_range_succ']
  simp only [add_zero, mul_comm]
  congr 1
  exact prod_congr rfl fun j _ => by rw [add_assoc, add_comm 1 j]

/-- **The coefficient recursion (PROVED).** -/
theorem z_rec (H : PathHyp σ β R k) (t : ℕ) :
    z σ β R t = 1 + rho σ β R t * z σ β R (t + 1) := by
  unfold z
  rw [(summable_prodRho H t).tsum_eq_zero_add]
  simp_rw [prodRho_succ]
  rw [tsum_mul_left]
  simp [prodRho]

/-- **Bounds on the coefficients (PROVED).** -/
theorem z_bounds (H : PathHyp σ β R k) (t : ℕ) :
    1 ≤ z σ β R t ∧ z σ β R t ≤ 1 / (1 - k ^ (1 / σ)) := by
  have hr0 : 0 ≤ k ^ (1 / σ) := Real.rpow_nonneg (k_pos H).le _
  constructor
  · rw [z_rec H]
    have : 0 ≤ z σ β R (t + 1) := tsum_nonneg (prodRho_nonneg H _)
    nlinarith [rho_pos H t]
  · unfold z
    rw [one_div, ← tsum_geometric_of_lt_one hr0 (r_lt_one H)]
    exact (summable_prodRho H t).tsum_le_tsum (prodRho_le H t)
      (summable_geometric_of_lt_one hr0 (r_lt_one H))

theorem z_pos (H : PathHyp σ β R k) (t : ℕ) : 0 < z σ β R t :=
  lt_of_lt_of_le one_pos (z_bounds H t).1

theorem Acoef_pos (H : PathHyp σ β R k) (t : ℕ) : 0 < Acoef σ β R t :=
  Real.rpow_pos_of_pos (z_pos H t) _

/-- `(κ_t A_{t+1})^{1/σ} = ρ_t z_{t+1}`. -/
theorem root_eq (H : PathHyp σ β R k) (t : ℕ) :
    (kapT σ β R t * Acoef σ β R (t + 1)) ^ (1 / σ) = rho σ β R t * z σ β R (t + 1) := by
  unfold Acoef rho
  rw [Real.mul_rpow (kapT_pos H t).le (Real.rpow_pos_of_pos (z_pos H _) _).le,
    ← Real.rpow_mul (z_pos H _).le, mul_one_div_cancel H.σ_pos.ne', Real.rpow_one]

theorem hyp_at (H : PathHyp σ β R k) (t : ℕ) : Hyp σ β (R (t + 1)) one1 one1 where
  hγ := H.σ_pos
  hγ1 := H.σ_ne_one
  hβ := H.β_pos
  hR := H.R_pos _
  hp := fun _ => zero_le_one
  hp1 := by simp
  hρ := fun _ => one_pos
  hκ := by
    show kapT σ β R t < 1
    rw [kapT_eq]; exact lt_of_le_of_lt (H.bound t) H.k_lt_one

/-- **The dated CRRA owner (PROVED).** At every date and positive wealth,
the dated value is the greatest value of the one-step problem at that
date's return with the next date's value as continuation, and the
saving fraction `sOpt t` attains it. -/
theorem dated_crra_bellman (H : PathHyp σ β R k) (t : ℕ) {W : ℝ} (hW : 0 < W) :
    IsGreatest (obj σ β (R (t + 1)) one1 one1 (hom σ (Acoef σ β R (t + 1))) W '' Set.Ioo 0 1)
        (hom σ (Acoef σ β R t) W) ∧
      0 < sOpt σ β R t ∧ sOpt σ β R t < 1 ∧
      obj σ β (R (t + 1)) one1 one1 (hom σ (Acoef σ β R (t + 1))) W (sOpt σ β R t)
        = hom σ (Acoef σ β R t) W := by
  have hA := Acoef_pos H (t + 1)
  have hnext : next σ (kap σ β (R (t + 1)) one1 one1) (Acoef σ β R (t + 1))
      = Acoef σ β R t := by
    unfold next
    rw [show kap σ β (R (t + 1)) one1 one1 = kapT σ β R t from rfl, root_eq H t, ← z_rec H t]
    rfl
  have hG := T_hom (hyp_at H t) hA hW
  rw [hnext] at hG
  have hK : 0 < kapT σ β R t * Acoef σ β R (t + 1) := mul_pos (kapT_pos H t) hA
  obtain ⟨h0, h1, heq⟩ := attain H.σ_pos hK
  rw [root_eq H t] at h0 h1 heq
  have hs : sOpt σ β R t = rho σ β R t * z σ β R (t + 1) / (1 + rho σ β R t * z σ β R (t + 1)) := by
    unfold sOpt; rw [← z_rec H t]
  refine ⟨hG, hs ▸ h0, hs ▸ h1, ?_⟩
  rw [obj_hom (hyp_at H t) _ hW (hs ▸ h0) (hs ▸ h1), hs]
  show W ^ (1 - σ) * (((1 - _) ^ (1 - σ) + kapT σ β R t * Acoef σ β R (t + 1) * _ ^ (1 - σ))
    / (1 - σ)) = _
  rw [heq, ← z_rec H t]
  unfold hom Acoef
  ring

/-- **One date of the CRRA owner's problem (PROVED).** For any return
`R` with `β R^{1-σ} < 1` and continuation coefficient `z₁^σ`, the value
coefficient `(1 + ρ z₁)^σ`, `ρ = (β R^{1-σ})^{1/σ}`, is the greatest value
of Stage 768's one-step problem, attained at the saving fraction
`ρ z₁/(1 + ρ z₁)`. The dated and finite-horizon owners are this step
applied date by date. -/
theorem step_bellman {σ β R z1 : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hβ : 0 < β) (hR : 0 < R)
    (hk : β * R ^ (1 - σ) < 1) (hz1 : 0 < z1) {W : ℝ} (hW : 0 < W) :
    IsGreatest (obj σ β R one1 one1 (hom σ (z1 ^ σ)) W '' Set.Ioo 0 1)
        (hom σ ((1 + (β * R ^ (1 - σ)) ^ (1 / σ) * z1) ^ σ) W) ∧
      0 < (β * R ^ (1 - σ)) ^ (1 / σ) * z1 / (1 + (β * R ^ (1 - σ)) ^ (1 / σ) * z1) ∧
      (β * R ^ (1 - σ)) ^ (1 / σ) * z1 / (1 + (β * R ^ (1 - σ)) ^ (1 / σ) * z1) < 1 ∧
      obj σ β R one1 one1 (hom σ (z1 ^ σ)) W
          ((β * R ^ (1 - σ)) ^ (1 / σ) * z1 / (1 + (β * R ^ (1 - σ)) ^ (1 / σ) * z1))
        = hom σ ((1 + (β * R ^ (1 - σ)) ^ (1 / σ) * z1) ^ σ) W := by
  have hkap : kap σ β R one1 one1 = β * R ^ (1 - σ) := by simp [kap]
  have hkpos : 0 < β * R ^ (1 - σ) := mul_pos hβ (Real.rpow_pos_of_pos hR _)
  have H : Hyp σ β R one1 one1 :=
    ⟨hσ, hσ1, hβ, hR, fun _ => zero_le_one, by simp, fun _ => one_pos, by rw [hkap]; exact hk⟩
  have hA := Real.rpow_pos_of_pos hz1 σ
  have hroot : (β * R ^ (1 - σ) * z1 ^ σ) ^ (1 / σ) = (β * R ^ (1 - σ)) ^ (1 / σ) * z1 := by
    rw [Real.mul_rpow hkpos.le hA.le, ← Real.rpow_mul hz1.le, mul_one_div_cancel hσ.ne',
      Real.rpow_one]
  have hnext : next σ (kap σ β R one1 one1) (z1 ^ σ)
      = (1 + (β * R ^ (1 - σ)) ^ (1 / σ) * z1) ^ σ := by
    unfold next; rw [hkap, hroot]
  have hG := T_hom H hA hW
  rw [hnext] at hG
  have hK : 0 < β * R ^ (1 - σ) * z1 ^ σ := mul_pos hkpos hA
  obtain ⟨h0, h1, heq⟩ := attain hσ hK
  rw [hroot] at h0 h1 heq
  refine ⟨hG, h0, h1, ?_⟩
  rw [obj_hom H _ hW h0 h1, hkap, heq]
  unfold hom
  ring

/-- **At a constant return the dated rule is Stage 1178's rule.** -/
theorem sOpt_const (H : PathHyp σ β R k) {R0 : ℝ} (hR : ∀ t, R (t + 1) = R0) (t : ℕ) :
    sOpt σ β R t = CRRAComputeHouseholds.savingShare σ β R0 := by
  have hr : ∀ t, rho σ β R t = CRRAComputeHouseholds.savingShare σ β R0 := fun t => by
    unfold rho CRRAComputeHouseholds.savingShare; rw [kapT_eq, hR]
  have hz : ∀ t, z σ β R t = 1 / (1 - CRRAComputeHouseholds.savingShare σ β R0) := by
    intro t
    have hr1 : CRRAComputeHouseholds.savingShare σ β R0 < 1 := by
      rw [← hr 0]; exact lt_of_le_of_lt (rho_le H 0) (r_lt_one H)
    have hr0 : 0 ≤ CRRAComputeHouseholds.savingShare σ β R0 := by rw [← hr 0]; exact (rho_pos H 0).le
    unfold z prodRho
    simp only [hr, prod_const, card_range]
    rw [tsum_geometric_of_lt_one hr0 hr1, one_div]
  unfold sOpt
  rw [hz, hz, hr]
  have hr1 : CRRAComputeHouseholds.savingShare σ β R0 < 1 := by
    rw [← hr 0]; exact lt_of_le_of_lt (rho_le H 0) (r_lt_one H)
  have : (1 : ℝ) - CRRAComputeHouseholds.savingShare σ β R0 ≠ 0 := by linarith
  field_simp

/-! ## The NEGATIVE: a changing return breaks the constant-return rule -/

/-- Return `4` at date one and `1` at every other date. -/
noncomputable def negR : ℕ → ℝ := fun t => if t = 1 then 4 else 1

theorem negHyp : PathHyp 2 (1 / 4) negR (1 / 4) where
  σ_pos := by norm_num
  σ_ne_one := by norm_num
  β_pos := by norm_num
  R_pos := fun t => by unfold negR; split_ifs <;> norm_num
  k_lt_one := by norm_num
  bound := fun t => by
    unfold negR
    split_ifs with h
    · rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; norm_num
    · rw [Real.one_rpow]; norm_num

theorem neg_rho (t : ℕ) : rho 2 (1 / 4) negR t = if t = 0 then 1 / 4 else 1 / 2 := by
  unfold rho
  rw [kapT_eq, show (1 : ℝ) - 2 = -1 by norm_num, show (1 : ℝ) / 2 = 1 / 2 from rfl]
  unfold negR
  by_cases h : t = 0
  · subst h
    simp only [zero_add, ↓reduceIte]
    rw [Real.rpow_neg_one, show (1 / 4 : ℝ) * 4⁻¹ = (1 / 4) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  · have h1 : t + 1 ≠ 1 := by omega
    simp only [h1, h, ↓reduceIte, Real.one_rpow, mul_one]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num

theorem neg_rho0 : rho 2 (1 / 4) negR 0 = 1 / 4 := by rw [neg_rho]; simp

theorem neg_rho_succ (t : ℕ) : rho 2 (1 / 4) negR (t + 1) = 1 / 2 := by rw [neg_rho]; simp

theorem negR_one : negR 1 = 4 := by simp [negR]

theorem neg_z_succ (t : ℕ) : z 2 (1 / 4) negR (t + 1) = 2 := by
  unfold z prodRho
  have : ∀ n, ∏ j ∈ range n, rho 2 (1 / 4) negR (t + 1 + j) = (1 / 2) ^ n := fun n => by
    rw [prod_congr rfl fun j _ => by rw [show t + 1 + j = (t + j) + 1 by omega, neg_rho_succ],
      prod_const, card_range]
  simp only [this]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem neg_z0 : z 2 (1 / 4) negR 0 = 3 / 2 := by
  rw [z_rec negHyp, neg_z_succ, neg_rho0]; norm_num

/-- **NEGATIVE (drops the constant return).** With the return changing
from `4` to `1`, the optimal saving fraction at date zero is `1/3`.
Stage 1178's constant-return rule at that date's return is `1/4`, and at
any positive wealth its value is strictly below the optimum. -/
theorem constant_rule_fails_NEGATIVE :
    sOpt 2 (1 / 4) negR 0 = 1 / 3 ∧
    CRRAComputeHouseholds.savingShare 2 (1 / 4) (negR 1) = 1 / 4 ∧
    ∀ W, 0 < W →
      obj 2 (1 / 4) (negR 1) one1 one1 (hom 2 (Acoef 2 (1 / 4) negR 1)) W
          (CRRAComputeHouseholds.savingShare 2 (1 / 4) (negR 1))
        < hom 2 (Acoef 2 (1 / 4) negR 0) W := by
  have hs : sOpt 2 (1 / 4) negR 0 = 1 / 3 := by
    unfold sOpt; rw [neg_rho0, neg_z_succ, neg_z0]; norm_num
  have hss : CRRAComputeHouseholds.savingShare 2 (1 / 4) (negR 1) = 1 / 4 := by
    have := neg_rho0
    unfold rho at this
    rw [kapT_eq] at this
    exact this
  refine ⟨hs, hss, fun W hW => ?_⟩
  rw [hss, obj_hom (hyp_at negHyp 0) _ hW (by norm_num) (by norm_num)]
  have hk : kap 2 (1 / 4) (negR 1) one1 one1 = 1 / 16 := by
    rw [show kap 2 (1 / 4) (negR 1) one1 one1 = kapT 2 (1 / 4) negR 0 from rfl, kapT_eq]
    rw [show (0 : ℕ) + 1 = 1 from rfl, negR_one, show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg_one]
    norm_num
  have hA1 : Acoef 2 (1 / 4) negR 1 = 4 := by
    unfold Acoef; rw [neg_z_succ 0]; norm_num
  have hA0 : Acoef 2 (1 / 4) negR 0 = 9 / 4 := by
    unfold Acoef; rw [neg_z0]; norm_num
  rw [hk, hA1]
  unfold hom
  rw [hA0]
  have e : (1 : ℝ) - 2 = -1 := by norm_num
  rw [e, Real.rpow_neg_one, Real.rpow_neg_one, Real.rpow_neg_one]
  have hWi : 0 < W⁻¹ := inv_pos.mpr hW
  norm_num
  nlinarith

end CompleteLoopCRRADated

#print axioms CompleteLoopCRRADated.kapT_eq
#print axioms CompleteLoopCRRADated.kapT_pos
#print axioms CompleteLoopCRRADated.rho_pos
#print axioms CompleteLoopCRRADated.k_pos
#print axioms CompleteLoopCRRADated.rho_le
#print axioms CompleteLoopCRRADated.r_lt_one
#print axioms CompleteLoopCRRADated.prodRho_nonneg
#print axioms CompleteLoopCRRADated.prodRho_le
#print axioms CompleteLoopCRRADated.summable_prodRho
#print axioms CompleteLoopCRRADated.prodRho_succ
#print axioms CompleteLoopCRRADated.z_rec
#print axioms CompleteLoopCRRADated.z_bounds
#print axioms CompleteLoopCRRADated.z_pos
#print axioms CompleteLoopCRRADated.Acoef_pos
#print axioms CompleteLoopCRRADated.root_eq
#print axioms CompleteLoopCRRADated.hyp_at
#print axioms CompleteLoopCRRADated.dated_crra_bellman
#print axioms CompleteLoopCRRADated.step_bellman
#print axioms CompleteLoopCRRADated.sOpt_const
#print axioms CompleteLoopCRRADated.negHyp
#print axioms CompleteLoopCRRADated.neg_rho
#print axioms CompleteLoopCRRADated.neg_rho0
#print axioms CompleteLoopCRRADated.neg_rho_succ
#print axioms CompleteLoopCRRADated.negR_one
#print axioms CompleteLoopCRRADated.neg_z_succ
#print axioms CompleteLoopCRRADated.neg_z0
#print axioms CompleteLoopCRRADated.constant_rule_fails_NEGATIVE
