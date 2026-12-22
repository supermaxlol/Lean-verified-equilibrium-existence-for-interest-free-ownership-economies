/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopSavingWorkers

/-!
# One economy: CRRA households who work, save and own, at any depreciation

This file joins CRRA owners and saving workers on one capital path, for
any depreciation rate and any output function with the properties the
CRRA equilibrium uses. Every household `j` has curvature `σ_j`, patience
`β_j`, starting claims `x0_j K0` and labour share `ℓ_j`. It saves out of
total wealth, its claims at the date's return plus its share of human
wealth, the value of future net wages at the coming returns.

## Objects

Output is `Y K`, capital income `α Y + (1-δ) K`, and the resources left
to households `f_t = (1 - γ - λ_t) Y + (1-δ) K` (output less compute,
paid its share `γ`, and the levy `λ_t`). Capital income is the share
`a_t = R_t K_t / f_t` of resources, with `α/(1-γ) ≤ a_t < 1`.

## The map

The unknown is the capital vector `K_1..K_T`. From it come the returns,
each household's CRRA saved fraction `φ_{j,t}` (`CompleteLoopCRRAGeneric.sF`),
the ratio `g_t = 1 + h_t` of total wealth to capital income, with
`g_t = (1 + s_t (g_{t+1} - 1))/a_t` and `s_t = K_{t+1}/f_t`, and wealth
shares `θ_{j,t+1} = φ_{j,t} θ_{j,t}/B_t`, `B_t = ∑_j θ_{j,t} φ_{j,t}`,
starting from `θ_{j,0} = (x0_j + ℓ_j (g_0 - 1))/g_0`. Claims clear
exactly when `s_t = B_t/(1 + (1 - B_t)(g_{t+1} - 1))`, so the map sends
`K_{t+1}` to that rate times `f_t`. The rate never exceeds `B_t`, so
human wealth stays bounded by `gmax` with no tail argument. In the
recursion for `g` the rate is capped at `shi`, which never binds at a
fixed point.

## Results in this part

- `Phi_mem`, `Phi_contOn`: the map sends the capital box into itself and
  is continuous on it.
- `fixed_point_exists` (**PROVED**): a fixed point at every horizon.
-/

namespace CompleteLoopOneChain

open Filter Topology Finset Set
open CompleteLoopProduction CompleteLoopCRRADated CRRAValueIteration CompleteLoopCRRAGeneric
open DatedJointExistence EndogenousLoopClosure

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- **The economy's data.** -/
structure Econ (I κ J : Type*) [Fintype I] [Fintype κ] [Fintype J] where
  P : CanonicalPrimitives I κ J
  σ : I → ℝ
  ℓ : I → ℝ
  Y : ℝ → ℝ
  lam : ℕ → ℝ
  shi : ℝ

section Defs

variable (E : Econ I κ J)

/-- Capital income at capital `K`. -/
noncomputable def capI (K : ℝ) : ℝ := E.P.α * E.Y K + (1 - E.P.δ) * K

/-- Resources left to households at date `t`. -/
noncomputable def fR (t : ℕ) (K : ℝ) : ℝ := (1 - E.P.γ - E.lam t) * E.Y K + (1 - E.P.δ) * K

/-- Capital income as a share of resources. -/
noncomputable def aR (t : ℕ) (K : ℝ) : ℝ := capI E K / fR E t K

/-- The least capital-income share. -/
noncomputable def amin : ℝ := E.P.α / (1 - E.P.γ)

/-- The bound on the ratio of total wealth to capital income. -/
noncomputable def gmax : ℝ := (1 - E.shi) / (amin E - E.shi)

variable {T : ℕ} (Kv : Fin T → ℝ)

/-- The saving rate out of resources, capped at `shi`. -/
noncomputable def sC (t : ℕ) : ℝ :=
  min (kPath E.P Kv (t + 1) / fR E t (kPath E.P Kv t)) E.shi

/-- The ratio of total wealth to capital income with `n` dates to go. -/
noncomputable def gH : ℕ → ℕ → ℝ
  | 0, t => 1 / aR E t (kPath E.P Kv t)
  | n + 1, t => (1 + sC E Kv t * (gH n (t + 1) - 1)) / aR E t (kPath E.P Kv t)

/-- The ratio at date `t` at horizon `T`. -/
noncomputable def gT (t : ℕ) : ℝ := gH E Kv (T - t) t

/-- Household `j`'s saved fraction of total wealth. -/
noncomputable def phi (j : I) (t : ℕ) : ℝ := sF E.P (capI E) E.σ Kv j t

/-- Starting wealth shares. -/
noncomputable def th0 (j : I) : ℝ := (E.P.x0 j + E.ℓ j * (gT E Kv 0 - 1)) / gT E Kv 0

/-- Products of saved fractions. -/
noncomputable def pr (j : I) (t : ℕ) : ℝ := ∏ u ∈ range t, phi E Kv j u

/-- The normaliser of wealth shares. -/
noncomputable def Mn (t : ℕ) : ℝ := ∑ j, th0 E Kv j * pr E Kv j t

/-- Wealth shares. -/
noncomputable def th (j : I) (t : ℕ) : ℝ := th0 E Kv j * pr E Kv j t / Mn E Kv t

/-- The wealth-weighted saved fraction. -/
noncomputable def Bt (t : ℕ) : ℝ := ∑ j, th E Kv j t * phi E Kv j t

/-- **The map.** -/
noncomputable def Phi : Fin T → ℝ := fun t =>
  Bt E Kv t / (1 + (1 - Bt E Kv t) * (gT E Kv (t + 1) - 1)) * fR E t (kPath E.P Kv t)

end Defs

/-- **The conditions.** -/
structure OHyp (E : Econ I κ J) (m M ρlo k lbar : ℝ) : Prop where
  r : RHyp E.P (capI E) E.σ m M ρlo k
  Y_pos : ∀ {K}, 0 < K → 0 < E.Y K
  Y_mono : ∀ {K K'}, 0 < K → K ≤ K' → E.Y K ≤ E.Y K'
  Y_cont : ContinuousOn E.Y (Ioi 0)
  δ_nonneg : 0 ≤ E.P.δ
  ℓ_nonneg : ∀ j, 0 ≤ E.ℓ j
  ℓ_sum : ∑ j, E.ℓ j = 1
  lam_nonneg : ∀ t, 0 ≤ E.lam t
  lam_le : ∀ t, E.lam t ≤ lbar
  levy : E.P.α + E.P.γ + lbar < 1
  shi_ge : ∀ i, k ^ (1 / E.σ i) ≤ E.shi
  shi_lt : E.shi < amin E
  top : E.shi * ((1 - E.P.γ) * E.Y M + (1 - E.P.δ) * M) ≤ M
  bot : m ≤ ρlo / (1 + ρlo) / gmax E * ((1 - E.P.γ - lbar) * E.Y m + (1 - E.P.δ) * m)

section Bounds

variable {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar)
include H

theorem one_sub_delta : 0 ≤ 1 - E.P.δ := by linarith [H.r.base.reg.δ_le_one]

theorem lbar_nonneg : 0 ≤ lbar := le_trans (H.lam_nonneg 0) (H.lam_le 0)

theorem gap_pos (t : ℕ) : E.P.α < 1 - E.P.γ - E.lam t := by
  linarith [H.levy, H.lam_le t]

theorem fR_pos (t : ℕ) {K : ℝ} (hK : 0 < K) : 0 < fR E t K := by
  unfold fR
  have := mul_pos (lt_trans H.r.base.reg.α_pos (gap_pos H t)) (H.Y_pos hK)
  have := mul_nonneg (one_sub_delta H) hK.le
  linarith

theorem fR_mono (t : ℕ) {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') : fR E t K ≤ fR E t K' := by
  unfold fR
  have h1 := mul_le_mul_of_nonneg_left (H.Y_mono hK hKK)
    (lt_trans H.r.base.reg.α_pos (gap_pos H t)).le
  have h2 := mul_le_mul_of_nonneg_left hKK (one_sub_delta H)
  linarith

theorem fR_le (t : ℕ) {K : ℝ} (hK : 0 < K) :
    fR E t K ≤ (1 - E.P.γ) * E.Y K + (1 - E.P.δ) * K := by
  unfold fR
  have := mul_nonneg (H.lam_nonneg t) (H.Y_pos hK).le
  nlinarith

theorem fR_ge (t : ℕ) {K : ℝ} (hK : 0 < K) :
    (1 - E.P.γ - lbar) * E.Y K + (1 - E.P.δ) * K ≤ fR E t K := by
  unfold fR
  have := mul_le_mul_of_nonneg_right (H.lam_le t) (H.Y_pos hK).le
  nlinarith

theorem one_sub_gamma_pos : 0 < 1 - E.P.γ := by
  linarith [H.levy, lbar_nonneg H, H.r.base.reg.α_pos]

theorem amin_pos : 0 < amin E := div_pos H.r.base.reg.α_pos (one_sub_gamma_pos H)

theorem amin_lt_one : amin E < 1 := by
  unfold amin
  rw [div_lt_one (one_sub_gamma_pos H)]
  linarith [H.levy, lbar_nonneg H]

theorem aR_ge (t : ℕ) {K : ℝ} (hK : 0 < K) : amin E ≤ aR E t K := by
  unfold aR amin capI
  rw [div_le_div_iff₀ (one_sub_gamma_pos H) (fR_pos H t hK)]
  unfold fR
  have hY := (H.Y_pos hK).le
  have hl := H.lam_nonneg t
  have hd := mul_nonneg (one_sub_delta H) hK.le
  have hα := H.r.base.reg.α_pos
  have hγ : E.P.α ≤ 1 - E.P.γ := by linarith [gap_pos H t, H.lam_nonneg t]
  nlinarith [mul_nonneg (mul_nonneg hα.le hl) hY, mul_le_mul_of_nonneg_right hγ hd]

theorem aR_pos (t : ℕ) {K : ℝ} (hK : 0 < K) : 0 < aR E t K :=
  lt_of_lt_of_le (amin_pos H) (aR_ge H t hK)

theorem aR_lt_one (t : ℕ) {K : ℝ} (hK : 0 < K) : aR E t K < 1 := by
  unfold aR
  rw [div_lt_one (fR_pos H t hK)]
  unfold capI fR
  have := mul_lt_mul_of_pos_right (gap_pos H t) (H.Y_pos hK)
  linarith

variable [Nonempty I]

theorem k_pos' : 0 < k := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact CompleteLoopCRRADated.k_pos (pathHyp_of H.r (Kp := fun _ => E.P.K0)
    (fun _ => ⟨H.r.base.m_le, H.r.base.le_M⟩) i)

theorem shi_pos : 0 < E.shi := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos (k_pos' H) _) (H.shi_ge i)

theorem gmax_ge : 1 / amin E ≤ gmax E := by
  have ha := amin_pos H
  have ha1 := amin_lt_one H
  have hs := shi_pos H
  have hsl := H.shi_lt
  unfold gmax
  rw [div_le_div_iff₀ ha (by linarith)]
  nlinarith

omit [Nonempty I] in
theorem gmax_eq : amin E * gmax E = 1 + E.shi * (gmax E - 1) := by
  have hsl := H.shi_lt
  unfold gmax
  field_simp [show amin E - E.shi ≠ 0 by linarith]
  ring

theorem gmax_ge_one : 1 ≤ gmax E := by
  have ha := amin_pos H
  have ha1 := amin_lt_one H
  have := gmax_ge H
  have : 1 ≤ 1 / amin E := by rw [le_div_iff₀ ha]; linarith
  linarith

variable {T : ℕ} {Kv : Fin T → ℝ}

omit [Nonempty I] in
theorem kP_mem (hKv : Kv ∈ box T m M) (t : ℕ) : kPath E.P Kv t ∈ Icc m M :=
  kPath_mem H.r.base hKv t

omit [Nonempty I] in
theorem kP_pos (hKv : Kv ∈ box T m M) (t : ℕ) : 0 < kPath E.P Kv t :=
  kPath_pos H.r.base hKv t

theorem sC_nonneg (hKv : Kv ∈ box T m M) (t : ℕ) : 0 ≤ sC E Kv t :=
  le_min (div_pos (kP_pos H hKv (t + 1)) (fR_pos H t (kP_pos H hKv t))).le (shi_pos H).le

omit H [Nonempty I] in
theorem sC_le (t : ℕ) : sC E Kv t ≤ E.shi := min_le_right _ _

theorem gH_bounds (hKv : Kv ∈ box T m M) : ∀ n t, 1 ≤ gH E Kv n t ∧ gH E Kv n t ≤ gmax E
  | 0, t => by
      have ha := aR_pos H t (kP_pos H hKv t)
      have ha1 := aR_lt_one H t (kP_pos H hKv t)
      have hge := aR_ge H t (kP_pos H hKv t)
      have hamin := amin_pos H
      show 1 ≤ 1 / aR E t (kPath E.P Kv t) ∧ 1 / aR E t (kPath E.P Kv t) ≤ gmax E
      refine ⟨by rw [le_div_iff₀ ha]; linarith, le_trans ?_ (gmax_ge H)⟩
      exact one_div_le_one_div_of_le hamin hge
  | n + 1, t => by
      obtain ⟨h1, h2⟩ := gH_bounds hKv n (t + 1)
      have ha := aR_pos H t (kP_pos H hKv t)
      have ha1 := aR_lt_one H t (kP_pos H hKv t)
      have hge := aR_ge H t (kP_pos H hKv t)
      have hs0 := sC_nonneg H hKv t
      have hs1 := sC_le (E := E) (Kv := Kv) t
      have hamin := amin_pos H
      have hg := gmax_eq H
      show 1 ≤ (1 + sC E Kv t * (gH E Kv n (t + 1) - 1)) / aR E t (kPath E.P Kv t) ∧
        (1 + sC E Kv t * (gH E Kv n (t + 1) - 1)) / aR E t (kPath E.P Kv t) ≤ gmax E
      have hnum : 1 ≤ 1 + sC E Kv t * (gH E Kv n (t + 1) - 1) := by nlinarith
      have hnum2 : 1 + sC E Kv t * (gH E Kv n (t + 1) - 1) ≤ 1 + E.shi * (gmax E - 1) := by
        have := mul_le_mul hs1 (by linarith : gH E Kv n (t + 1) - 1 ≤ gmax E - 1)
          (by linarith) (shi_pos H).le
        linarith
      refine ⟨by rw [le_div_iff₀ ha]; linarith, ?_⟩
      rw [div_le_iff₀ ha]
      have : amin E * gmax E ≤ aR E t (kPath E.P Kv t) * gmax E :=
        mul_le_mul_of_nonneg_right hge (by linarith [gmax_ge_one H])
      linarith

/-- The saved fraction never exceeds `shi`. -/
theorem phi_le (hKv : Kv ∈ box T m M) (j : I) (t : ℕ) : phi E Kv j t ≤ E.shi := by
  have hPH := pathHyp_of H.r (Kp := kPath E.P Kv) (fun t => kP_mem H hKv t) j
  set r := k ^ (1 / E.σ j) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg (k_pos' H).le _
  have hr1 : r < 1 := r_lt_one hPH
  have hρ : rhoR E.P E.σ j (retG (capI E) (kPath E.P Kv (t + 1))) ≤ r := by
    rw [← rho_eq (kPath E.P Kv) j t]; exact rho_le hPH t
  have hρ0 := rhoR_pos H.r.base.reg E.σ j (retG_pos H.r.base (kP_pos H hKv (t + 1)))
  have hz : zR E.P (capI E) E.σ Kv j (T - (t + 1)) (t + 1) ≤ (1 - r)⁻¹ := by
    rw [zR_eq_sum, ← tsum_geometric_of_lt_one hr0 hr1]
    refine le_trans (Finset.sum_le_sum fun n _ => prodRho_le hPH (t + 1) n) ?_
    exact Summable.sum_le_tsum _ (fun n _ => pow_nonneg hr0 n) (summable_geometric_of_lt_one hr0 hr1)
  have hz1 := zR_ge_one H.r.base hKv j (T - (t + 1)) (t + 1)
  set a := rhoR E.P E.σ j (retG (capI E) (kPath E.P Kv (t + 1)))
    * zR E.P (capI E) E.σ Kv j (T - (t + 1)) (t + 1) with ha
  have ha0 : 0 < a := mul_pos hρ0 (by linarith)
  have hab : a * (1 - r) ≤ r := by
    have h1 : a ≤ r * (1 - r)⁻¹ := mul_le_mul hρ hz (by linarith) hr0
    have h2 : r * (1 - r)⁻¹ * (1 - r) = r := by field_simp [show (1 : ℝ) - r ≠ 0 by linarith]
    nlinarith
  have : phi E Kv j t = a / (1 + a) := rfl
  rw [this, div_le_iff₀ (by linarith)]
  have := H.shi_ge j
  nlinarith

omit [Nonempty I] in
theorem phi_ge (hKv : Kv ∈ box T m M) (j : I) (t : ℕ) : ρlo / (1 + ρlo) ≤ phi E Kv j t :=
  (sF_bounds H.r.base hKv j t).1

omit [Nonempty I] in
theorem phi_pos (hKv : Kv ∈ box T m M) (j : I) (t : ℕ) : 0 < phi E Kv j t :=
  lt_of_lt_of_le (div_pos H.r.base.ρlo_pos (by linarith [H.r.base.ρlo_pos])) (phi_ge H hKv j t)

theorem gT_bounds (hKv : Kv ∈ box T m M) (t : ℕ) : 1 ≤ gT E Kv t ∧ gT E Kv t ≤ gmax E :=
  gH_bounds H hKv _ t

theorem th0_pos (hKv : Kv ∈ box T m M) (j : I) : 0 < th0 E Kv j := by
  obtain ⟨h1, -⟩ := gT_bounds H hKv 0
  unfold th0
  have := mul_nonneg (H.ℓ_nonneg j) (by linarith : 0 ≤ gT E Kv 0 - 1)
  exact div_pos (by linarith [H.r.base.reg.x0_pos j]) (by linarith)

theorem th0_sum (hKv : Kv ∈ box T m M) : ∑ j, th0 E Kv j = 1 := by
  obtain ⟨h1, -⟩ := gT_bounds H hKv 0
  unfold th0
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, H.r.base.reg.x0_sum, H.ℓ_sum]
  field_simp [show gT E Kv 0 ≠ 0 by linarith]
  ring

theorem pr_pos (hKv : Kv ∈ box T m M) (j : I) (t : ℕ) : 0 < pr E Kv j t :=
  Finset.prod_pos fun u _ => phi_pos H hKv j u

theorem Mn_pos (hKv : Kv ∈ box T m M) (t : ℕ) : 0 < Mn E Kv t :=
  Finset.sum_pos (fun j _ => mul_pos (th0_pos H hKv j) (pr_pos H hKv j t)) Finset.univ_nonempty

theorem th_pos (hKv : Kv ∈ box T m M) (j : I) (t : ℕ) : 0 < th E Kv j t :=
  div_pos (mul_pos (th0_pos H hKv j) (pr_pos H hKv j t)) (Mn_pos H hKv t)

theorem th_sum (hKv : Kv ∈ box T m M) (t : ℕ) : ∑ j, th E Kv j t = 1 := by
  unfold th
  rw [← Finset.sum_div]
  exact div_self (Mn_pos H hKv t).ne'

theorem Bt_bounds (hKv : Kv ∈ box T m M) (t : ℕ) :
    ρlo / (1 + ρlo) ≤ Bt E Kv t ∧ Bt E Kv t ≤ E.shi := by
  unfold Bt
  constructor
  · calc ρlo / (1 + ρlo) = ∑ j, th E Kv j t * (ρlo / (1 + ρlo)) := by
          rw [← Finset.sum_mul, th_sum H hKv t, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (phi_ge H hKv j t) (th_pos H hKv j t).le
  · calc ∑ j, th E Kv j t * phi E Kv j t ≤ ∑ j, th E Kv j t * E.shi :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (phi_le H hKv j t) (th_pos H hKv j t).le
      _ = E.shi := by rw [← Finset.sum_mul, th_sum H hKv t, one_mul]

/-- The rate the map applies is between `φlo/gmax` and `B_t`. -/
theorem rate_bounds (hKv : Kv ∈ box T m M) (t : ℕ) :
    ρlo / (1 + ρlo) / gmax E
        ≤ Bt E Kv t / (1 + (1 - Bt E Kv t) * (gT E Kv (t + 1) - 1)) ∧
      Bt E Kv t / (1 + (1 - Bt E Kv t) * (gT E Kv (t + 1) - 1)) ≤ E.shi := by
  obtain ⟨hB0, hB1⟩ := Bt_bounds H hKv t
  obtain ⟨hg1, hg2⟩ := gT_bounds H hKv (t + 1)
  have hφ0 : 0 < ρlo / (1 + ρlo) := div_pos H.r.base.ρlo_pos (by linarith [H.r.base.ρlo_pos])
  have hshi1 : E.shi < 1 := lt_trans H.shi_lt (amin_lt_one H)
  have hd1 : 1 ≤ 1 + (1 - Bt E Kv t) * (gT E Kv (t + 1) - 1) := by nlinarith
  have hd2 : 1 + (1 - Bt E Kv t) * (gT E Kv (t + 1) - 1) ≤ gmax E := by nlinarith
  constructor
  · calc ρlo / (1 + ρlo) / gmax E
        ≤ Bt E Kv t / gmax E := div_le_div_of_nonneg_right hB0 (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by linarith) hd2
  · calc Bt E Kv t / (1 + (1 - Bt E Kv t) * (gT E Kv (t + 1) - 1)) ≤ Bt E Kv t / 1 :=
          div_le_div_of_nonneg_left (by linarith) one_pos hd1
      _ ≤ E.shi := by rw [div_one]; exact hB1

/-- **The map sends the box into itself.** -/
theorem Phi_mem (hKv : Kv ∈ box T m M) : Phi E Kv ∈ box T m M := by
  intro t _
  have hk := kP_mem H hKv t
  have hkpos := kP_pos H hKv t
  obtain ⟨hlo, hhi⟩ := rate_bounds H hKv t
  have hφ0 : 0 < ρlo / (1 + ρlo) / gmax E :=
    div_pos (div_pos H.r.base.ρlo_pos (by linarith [H.r.base.ρlo_pos])) (by linarith [gmax_ge_one H])
  have hf := fR_pos H t hkpos
  have hfm : (1 - E.P.γ - lbar) * E.Y m + (1 - E.P.δ) * m ≤ fR E t (kPath E.P Kv t) :=
    le_trans (fR_ge H t H.r.base.m_pos) (fR_mono H t H.r.base.m_pos hk.1)
  have hfM : fR E t (kPath E.P Kv t) ≤ (1 - E.P.γ) * E.Y M + (1 - E.P.δ) * M := by
    refine le_trans (fR_le H t hkpos) ?_
    have := H.Y_mono hkpos hk.2
    have := mul_le_mul_of_nonneg_left hk.2 (one_sub_delta H)
    nlinarith [one_sub_gamma_pos H]
  have hfm0 : 0 ≤ (1 - E.P.γ - lbar) * E.Y m + (1 - E.P.δ) * m := by
    have := H.Y_pos H.r.base.m_pos
    have := mul_nonneg (one_sub_delta H) H.r.base.m_pos.le
    nlinarith [H.levy, H.r.base.reg.α_pos]
  constructor
  · show m ≤ Bt E Kv t / (1 + (1 - Bt E Kv t) * (gT E Kv (t + 1) - 1)) * fR E t (kPath E.P Kv t)
    calc m ≤ ρlo / (1 + ρlo) / gmax E * ((1 - E.P.γ - lbar) * E.Y m + (1 - E.P.δ) * m) := H.bot
      _ ≤ _ := mul_le_mul hlo hfm hfm0 (le_trans hφ0.le hlo)
  · show Bt E Kv t / (1 + (1 - Bt E Kv t) * (gT E Kv (t + 1) - 1)) * fR E t (kPath E.P Kv t) ≤ M
    calc _ ≤ E.shi * ((1 - E.P.γ) * E.Y M + (1 - E.P.δ) * M) :=
          mul_le_mul hhi hfM hf.le (shi_pos H).le
      _ ≤ M := H.top

end Bounds

/-! ## Continuity -/

section Continuity

variable {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar) {T : ℕ}
include H

theorem fR_contOn (t : ℕ) : ContinuousOn (fR E t) (Ioi 0) :=
  (continuousOn_const.mul H.Y_cont).add (continuousOn_const.mul continuousOn_id)

theorem aR_contOn (t : ℕ) : ContinuousOn (aR E t) (Ioi 0) :=
  H.r.base.F_cont.div (fR_contOn H t) fun _ hK => (fR_pos H t hK).ne'

theorem sC_contOn (t : ℕ) : ContinuousOn (fun Kv : Fin T → ℝ => sC E Kv t) (box T m M) :=
  (((kPath_cont (t + 1)).continuousOn).div (comp_kPath H.r.base (fR_contOn H t) t)
    fun _ hKv => (fR_pos H t (kP_pos H hKv t)).ne').inf continuousOn_const

theorem gH_contOn : ∀ n t, ContinuousOn (fun Kv : Fin T → ℝ => gH E Kv n t) (box T m M)
  | 0, t => continuousOn_const.div (comp_kPath H.r.base (aR_contOn H t) t)
      fun _ hKv => (aR_pos H t (kP_pos H hKv t)).ne'
  | n + 1, t => by
      show ContinuousOn (fun Kv : Fin T → ℝ =>
        (1 + sC E Kv t * (gH E Kv n (t + 1) - 1)) / aR E t (kPath E.P Kv t)) (box T m M)
      exact (continuousOn_const.add ((sC_contOn H t).mul ((gH_contOn n (t + 1)).sub
        continuousOn_const))).div (comp_kPath H.r.base (aR_contOn H t) t)
        fun _ hKv => (aR_pos H t (kP_pos H hKv t)).ne'

theorem gT_contOn (t : ℕ) : ContinuousOn (fun Kv : Fin T → ℝ => gT E Kv t) (box T m M) :=
  gH_contOn H _ t

theorem phi_contOn (j : I) (t : ℕ) : ContinuousOn (fun Kv : Fin T → ℝ => phi E Kv j t) (box T m M) :=
  sF_contOn H.r.base j t

theorem pr_contOn (j : I) (t : ℕ) : ContinuousOn (fun Kv : Fin T → ℝ => pr E Kv j t) (box T m M) :=
  continuousOn_finsetProd _ fun u _ => phi_contOn H j u

variable [Nonempty I]

theorem th0_contOn (j : I) : ContinuousOn (fun Kv : Fin T → ℝ => th0 E Kv j) (box T m M) :=
  (continuousOn_const.add (continuousOn_const.mul ((gT_contOn H 0).sub continuousOn_const))).div
    (gT_contOn H 0) fun _ hKv => by linarith [(gT_bounds H hKv 0).1]

theorem Mn_contOn (t : ℕ) : ContinuousOn (fun Kv : Fin T → ℝ => Mn E Kv t) (box T m M) :=
  continuousOn_finsetSum _ fun j _ => (th0_contOn H j).mul (pr_contOn H j t)

theorem th_contOn (j : I) (t : ℕ) : ContinuousOn (fun Kv : Fin T → ℝ => th E Kv j t) (box T m M) :=
  ((th0_contOn H j).mul (pr_contOn H j t)).div (Mn_contOn H t) fun _ hKv => (Mn_pos H hKv t).ne'

theorem Bt_contOn (t : ℕ) : ContinuousOn (fun Kv : Fin T → ℝ => Bt E Kv t) (box T m M) :=
  continuousOn_finsetSum _ fun j _ => (th_contOn H j t).mul (phi_contOn H j t)

theorem Phi_contOn : ContinuousOn (Phi E (T := T)) (box T m M) := by
  refine continuousOn_pi.mpr fun t => ?_
  refine ((Bt_contOn H t).div (continuousOn_const.add ((continuousOn_const.sub (Bt_contOn H t)).mul
    ((gT_contOn H (t + 1)).sub continuousOn_const))) fun Kv hKv => ?_).mul
    (comp_kPath H.r.base (fR_contOn H t) t)
  obtain ⟨hB0, hB1⟩ := Bt_bounds H hKv t
  obtain ⟨hg1, -⟩ := gT_bounds H hKv (t + 1)
  have hshi1 : E.shi < 1 := lt_trans H.shi_lt (amin_lt_one H)
  have : 0 < 1 + (1 - Bt E Kv t) * (gT E Kv (t + 1) - 1) := by nlinarith
  exact this.ne'

end Continuity

/-! ## The fixed point -/

variable [Nonempty I]

/-- **A fixed point at every horizon (PROVED).** -/
theorem fixed_point_exists {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar)
    (T : ℕ) : ∃ Kv ∈ box T m M, Phi E Kv = Kv := by
  have hmM : m ≤ M := le_trans H.r.base.m_le H.r.base.le_M
  have hcvx : Convex ℝ (box T m M) := convex_pi fun _ _ => convex_Icc m M
  have hcpt : IsCompact (box T m M) := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (box T m M).Nonempty := ⟨fun _ => m, fun _ _ => ⟨le_rfl, hmM⟩⟩
  let f : C(box T m M, box T m M) :=
    ⟨fun v => ⟨Phi E v.1, Phi_mem H v.2⟩,
      ((Phi_contOn H).comp_continuous continuous_subtype_val fun v => v.2).subtype_mk _⟩
  obtain ⟨v, hv⟩ := FixedPointToolkit.brouwer_interface (box T m M) hcvx hcpt hne f
  exact ⟨v.1, v.2, congrArg Subtype.val hv⟩

end CompleteLoopOneChain
