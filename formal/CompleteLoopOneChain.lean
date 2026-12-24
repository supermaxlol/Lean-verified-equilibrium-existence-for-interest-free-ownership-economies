/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopSavingWorkers
import CrraGeneralSigma

/-!
# One economy: CRRA households who work, save and own, at any depreciation

**Status: PROVED.**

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
human wealth stays bounded by `gmax = 1/((1-shi) amin)`. In the
recursion for `g` the product `s_t h_{t+1}` is capped at `shi/(1-shi)`,
which never binds at a fixed point (`gT_fix`). In the limit the bounded
solution of `h_t = c_t + q_t h_{t+1}` is the value of the wage series
(`hasSum_of_rec`), because wages over capital income stay above a positive
constant on the capital range.

## Results

- `fixed_point_exists` (**PROVED**): a fixed point of the map at every
  horizon (Brouwer).
- `one_chain_exists` (**PROVED**): a diagonal limit gives an
  infinite-horizon equilibrium path `L` (`IsOneEq`), with human wealth in
  `[0, gmax - 1]` and the wealth-weighted saved fraction in
  `[ρlo/(1+ρlo), shi]`.
- `one_chain_closes` (**PROVED**): on that path claims clear, every
  household meets its budget, its total wealth grows at its saved fraction
  times the return, human wealth is the value of net wages, and goods
  balance. Each household's saved fraction is its CRRA one-step optimum
  (`dated_crra_bellman`), and its whole plan beats every plan with the same
  starting claims, claims never negative and the same budget, over any
  horizon, up to a tail that tends to zero. The rival plans cannot borrow,
  so a household's own plan, if it borrows, is compared only with plans
  that do not (`household_plan_optimal`,
  `tailJ_tendsto`, from the generic `crra_plan_optimal` and
  `crra_tail_le`, which reuse `CrraGeneralSigma.crra_supergradient_general`).
- `no_borrowing` (**PROVED**): no household borrows when all share one
  curvature, labour sits with the most patient, and each household with
  labour starts with claims of at least `ℓ_j (1 - 1/gmax)`.
  `FjL_nonneg_iff` gives the exact condition in general. At ordinary
  patience this start condition is weak: with `shi = 0.95` and
  `amin = 1/3`, `gmax = 60`, so a household with labour must start with
  claims of about 98% of its labour share. That is a loose bound, not an
  economic need; the exact condition uses the actual ratio of wealth to
  capital income at each date.
- `one_chain_milestone` (**PROVED**): with output `outR` (capacity-bound
  compute at its market price) and the institution's levy path `lamI`, the
  milestone chain holds at every date on the same path: events, evidence,
  recognition, the levy escrowed by ownership share, financing, compute
  clearing and its rent, positive net wages, the viable institution, and
  goods balance with the levy and compute.
- `one_chain_witness` (**PROVED**, non-vacuity): two households with
  curvature `2`, depreciation `1/2`, patience `1/8` and `1/4`, and the
  second holding all the labour and starting with `3/4` of the claims. It
  applies `one_chain_milestone`, and gives a path where that worker holds
  strictly positive claims at every date.
- `patient_witness` (**PROVED**, non-vacuity of the wider conditions):
  patience `1/2` and `3/5`, the cap `shi = 9/10` above capital's share
  `2/3`. The conditions hold, no cap below capital's share can hold for
  this economy (`witQ_beyond_capital_share`), and `one_chain_milestone`
  applies.

## NEGATIVE

- `patience_without_curvature_NEGATIVE`: drop the shared curvature and a
  more patient household can save a smaller fraction, so the
  `no_borrowing` argument fails.
- The log case `CompleteLoopSavingWorkers.impatient_worker_borrows_NEGATIVE`
  shows that labour held by an impatient household leads to borrowing. A
  CRRA instance of that failure is not built here; `FjL_nonneg_iff` states
  the exact condition.

## Assumptions (`OHyp`)

Output `Y` positive, increasing and continuous; depreciation in `[0,1]`;
labour shares nonnegative and summing to one; the levy share `λ_t` in
`[0, lbar]` with `α + γ + lbar < 1`; the cap `shi` above every
`k^{1/σ_j}` and below one; curvatures positive and not one. Saved
fractions may exceed capital's share `amin = α/(1-γ)`.
Any levy path whose share stays at most `lbar` is allowed. In the witness
`lamI` is `1/8` at every date on every disturbance path without a cost
surge, and `lbar = 1/8`.

## Remaining gap: the capital range

The capital range is assumed, not derived. `OHyp.top`, `OHyp.bot` and the
fields of `RHyp` (the box `[m, M]`, the lower factor `ρlo` and the bound
`k` on `β_j R^{1-σ_j}` over the box) say that capital starting in `[m, M]`
stays there. Deriving them from technology and patience is the next step.
An instance where the capacity bound binds is not built here.

## Remaining gap: compute's rent

When capacity binds, compute's rent is paid at the market price but no
household receives it, so goods balance counts it as a use. When capacity
does not bind, the rent is zero and nothing is lost.

**Limit.** Part of the levy goes to nobody. The maintenance action raises four times the administration cost, and one times that cost is used. The whole levy is counted as used up. The rest stays in the institution's budget until a budget cut removes it.

The later tree files close both leaks: `CompleteLoopTreeRange` pays the rent to the owners of capital,
and `CompleteLoopVoteTight` and `CompleteLoopVoteTreeJoin` name every use of the levy.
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
noncomputable def gmax : ℝ := 1 / ((1 - E.shi) * amin E)

/-- The cap on the saving rate times human wealth, `shi/(1-shi)`. It never
binds at a fixed point. -/
noncomputable def capP : ℝ := E.shi / (1 - E.shi)

variable {T : ℕ} (Kv : Fin T → ℝ)

/-- The saving rate out of resources. -/
noncomputable def sC (t : ℕ) : ℝ := kPath E.P Kv (t + 1) / fR E t (kPath E.P Kv t)

/-- The ratio of total wealth to capital income with `n` dates to go. -/
noncomputable def gH : ℕ → ℕ → ℝ
  | 0, t => 1 / aR E t (kPath E.P Kv t)
  | n + 1, t => (1 + min (sC E Kv t * (gH n (t + 1) - 1)) (capP E)) / aR E t (kPath E.P Kv t)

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
  shi_lt : E.shi < 1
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
  have hs := shi_pos H
  have hsl := H.shi_lt
  unfold gmax
  apply one_div_le_one_div_of_le (mul_pos (by linarith) ha)
  nlinarith

theorem gmax_ge_one : 1 ≤ gmax E := by
  have ha := amin_pos H
  have ha1 := amin_lt_one H
  have := gmax_ge H
  have : 1 ≤ 1 / amin E := by rw [le_div_iff₀ ha]; linarith
  linarith

theorem capP_nonneg : 0 ≤ capP E := div_nonneg (shi_pos H).le (by linarith [H.shi_lt])

omit [Nonempty I] in
/-- `(1 + capP)/amin = gmax`. -/
theorem capP_gmax : (1 + capP E) / amin E = gmax E := by
  have hsl := H.shi_lt
  have ha := amin_pos H
  unfold capP gmax
  field_simp [show 1 - E.shi ≠ 0 by linarith]
  ring

variable {T : ℕ} {Kv : Fin T → ℝ}

omit [Nonempty I] in
theorem kP_mem (hKv : Kv ∈ box T m M) (t : ℕ) : kPath E.P Kv t ∈ Icc m M :=
  kPath_mem H.r.base hKv t

omit [Nonempty I] in
theorem kP_pos (hKv : Kv ∈ box T m M) (t : ℕ) : 0 < kPath E.P Kv t :=
  kPath_pos H.r.base hKv t

omit [Nonempty I] in
theorem sC_nonneg (hKv : Kv ∈ box T m M) (t : ℕ) : 0 ≤ sC E Kv t :=
  (div_pos (kP_pos H hKv (t + 1)) (fR_pos H t (kP_pos H hKv t))).le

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
      obtain ⟨h1, -⟩ := gH_bounds hKv n (t + 1)
      have ha := aR_pos H t (kP_pos H hKv t)
      have ha1 := aR_lt_one H t (kP_pos H hKv t)
      have hge := aR_ge H t (kP_pos H hKv t)
      have hs0 := sC_nonneg H hKv t
      have hamin := amin_pos H
      have hc0 := capP_nonneg H
      show 1 ≤ (1 + min (sC E Kv t * (gH E Kv n (t + 1) - 1)) (capP E)) / aR E t (kPath E.P Kv t) ∧
        (1 + min (sC E Kv t * (gH E Kv n (t + 1) - 1)) (capP E)) / aR E t (kPath E.P Kv t)
          ≤ gmax E
      have hm0 : 0 ≤ min (sC E Kv t * (gH E Kv n (t + 1) - 1)) (capP E) :=
        le_min (mul_nonneg hs0 (by linarith)) hc0
      have hm1 : min (sC E Kv t * (gH E Kv n (t + 1) - 1)) (capP E) ≤ capP E := min_le_right _ _
      refine ⟨by rw [le_div_iff₀ ha]; linarith, ?_⟩
      rw [← capP_gmax H]
      calc (1 + min (sC E Kv t * (gH E Kv n (t + 1) - 1)) (capP E)) / aR E t (kPath E.P Kv t)
          ≤ (1 + capP E) / aR E t (kPath E.P Kv t) := div_le_div_of_nonneg_right (by linarith) ha.le
        _ ≤ (1 + capP E) / amin E := div_le_div_of_nonneg_left (by linarith) hamin hge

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

omit [Nonempty I] in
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
  have hshi1 : E.shi < 1 := H.shi_lt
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
    fun _ hKv => (fR_pos H t (kP_pos H hKv t)).ne')

theorem gH_contOn : ∀ n t, ContinuousOn (fun Kv : Fin T → ℝ => gH E Kv n t) (box T m M)
  | 0, t => continuousOn_const.div (comp_kPath H.r.base (aR_contOn H t) t)
      fun _ hKv => (aR_pos H t (kP_pos H hKv t)).ne'
  | n + 1, t => by
      show ContinuousOn (fun Kv : Fin T → ℝ =>
        (1 + min (sC E Kv t * (gH E Kv n (t + 1) - 1)) (capP E)) / aR E t (kPath E.P Kv t))
        (box T m M)
      exact (continuousOn_const.add (((sC_contOn H t).mul ((gH_contOn n (t + 1)).sub
        continuousOn_const)).inf continuousOn_const)).div (comp_kPath H.r.base (aR_contOn H t) t)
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
  have hshi1 : E.shi < 1 := H.shi_lt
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

/-! ## The cap never binds at a fixed point -/

omit [Nonempty I] in
/-- With `0 ≤ B ≤ shi < 1` and `x ≥ 0`, `B x/(1 + (1-B) x) ≤ shi/(1-shi)`. -/
theorem rate_mul_le {B shi x : ℝ} (hB0 : 0 ≤ B) (hB : B ≤ shi) (hs : shi < 1) (hx : 0 ≤ x) :
    B / (1 + (1 - B) * x) * x ≤ shi / (1 - shi) := by
  have hd : 0 < 1 + (1 - B) * x := by nlinarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hd (by linarith)]
  have h1 : B * (1 - shi) ≤ shi * (1 - B) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hx]

/-- **At a fixed point the recursion for `g` holds without the cap.** -/
theorem gT_fix {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar) {T : ℕ}
    {Kv : Fin T → ℝ} (hKv : Kv ∈ box T m M) (hfix : Phi E Kv = Kv) {t : ℕ} (ht : t < T) :
    gT E Kv t = (1 + sC E Kv t * (gT E Kv (t + 1) - 1)) / aR E t (kPath E.P Kv t) := by
  have hT : T - t = (T - (t + 1)) + 1 := by omega
  unfold gT
  rw [hT]
  show (1 + min (sC E Kv t * (gH E Kv (T - (t + 1)) (t + 1) - 1)) (capP E))
      / aR E t (kPath E.P Kv t) = _
  congr 2
  apply min_eq_left
  have hs : sC E Kv t = Bt E Kv t / (1 + (1 - Bt E Kv t) * (gT E Kv (t + 1) - 1)) := by
    have e : kPath E.P Kv (t + 1) = Kv ⟨t, ht⟩ := by simp [kPath, show t + 1 ≤ T by omega]
    unfold sC
    rw [e, ← congrFun hfix ⟨t, ht⟩]
    show Phi E Kv ⟨t, ht⟩ / _ = _
    unfold Phi
    field_simp [(fR_pos H t (kP_pos H hKv t)).ne']
  rw [hs]
  have hB := Bt_bounds H hKv t
  have hg := (gT_bounds H hKv (t + 1)).1
  show _ * (gT E Kv (t + 1) - 1) ≤ capP E
  exact rate_mul_le (le_trans (div_pos H.r.base.ρlo_pos (by linarith [H.r.base.ρlo_pos])).le hB.1)
    hB.2 H.shi_lt (by linarith)

/-- **A bounded solution of `h_t = c_t + q_t h_{t+1}` is the value of the
series**, when `c` is bounded below by a positive constant. -/
theorem hasSum_of_rec {c q h : ℕ → ℝ} {c0 Hb : ℝ} (hc0 : 0 < c0) (hc : ∀ t, c0 ≤ c t)
    (hq : ∀ t, 0 ≤ q t) (hh0 : ∀ t, 0 ≤ h t) (hhb : ∀ t, h t ≤ Hb)
    (hrec : ∀ t, h t = c t + q t * h (t + 1)) (t : ℕ) :
    HasSum (fun k => c (t + k) * ∏ u ∈ range k, q (t + u)) (h t) := by
  set P : ℕ → ℝ := fun k => ∏ u ∈ range k, q (t + u) with hP
  have hP0 : ∀ k, 0 ≤ P k := fun k => Finset.prod_nonneg fun u _ => hq _
  have hPs : ∀ k, P (k + 1) = P k * q (t + k) := fun k => by simp [hP, Finset.prod_range_succ]
  have hsplit : ∀ N, h t = (∑ k ∈ range N, c (t + k) * P k) + P N * h (t + N) := by
    intro N
    induction N with
    | zero => simp [hP]
    | succ N ih =>
      rw [Finset.sum_range_succ, hPs, ih, hrec (t + N)]
      rw [show t + (N + 1) = t + N + 1 by omega]
      ring
  have hge : ∀ s, c s ≤ h s := fun s => by
    have := mul_nonneg (hq s) (hh0 (s + 1)); rw [hrec s]; linarith
  have hHb : c0 ≤ Hb := le_trans (hc 0) (le_trans (hge 0) (hhb 0))
  have hHbp : 0 < Hb := lt_of_lt_of_le hc0 hHb
  set ρ := 1 - c0 / Hb with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ, sub_nonneg, div_le_one hHbp]; exact hHb
  have hρ1 : ρ < 1 := by rw [hρ]; have := div_pos hc0 hHbp; linarith
  have hstep : ∀ s, q s * h (s + 1) ≤ ρ * h s := fun s => by
    have e := hrec s
    have h1 : c0 / Hb * h s ≤ c0 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hHbp]
      exact mul_le_mul_of_nonneg_left (hhb s) hc0.le
    have := hc s
    rw [hρ]; nlinarith
  have htail : ∀ N, P N * h (t + N) ≤ ρ ^ N * h t := by
    intro N
    induction N with
    | zero => simp [hP]
    | succ N ih =>
      rw [hPs, show t + (N + 1) = t + N + 1 by omega, mul_assoc]
      calc P N * (q (t + N) * h (t + N + 1)) ≤ P N * (ρ * h (t + N)) :=
            mul_le_mul_of_nonneg_left (hstep _) (hP0 N)
        _ = ρ * (P N * h (t + N)) := by ring
        _ ≤ ρ * (ρ ^ N * h t) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (N + 1) * h t := by ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg (le_trans hc0.le (hc _)) (hP0 k))]
  have hlim : Tendsto (fun N => P N * h (t + N)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => mul_nonneg (hP0 N) (hh0 _)) htail ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (h t)
  have : Tendsto (fun N => h t - P N * h (t + N)) atTop (𝓝 (h t - 0)) :=
    tendsto_const_nhds.sub hlim
  rw [sub_zero] at this
  refine this.congr fun N => ?_
  have := hsplit N
  simp only [hP] at this ⊢
  linarith

/-! ## The infinite-horizon objects -/

section Inf

variable (E : Econ I κ J) (L : ℕ → ℝ)

/-- Resources along the path. -/
noncomputable def fL (t : ℕ) : ℝ := fR E t (L t)

/-- The capital-income share along the path. -/
noncomputable def aL (t : ℕ) : ℝ := aR E t (L t)

/-- The saving rate along the path. -/
noncomputable def sS (t : ℕ) : ℝ := L (t + 1) / fL E L t

/-- Wages over capital income. -/
noncomputable def cI (t : ℕ) : ℝ := 1 / aL E L t - 1

/-- The rate over the share. -/
noncomputable def qI (t : ℕ) : ℝ := sS E L t / aL E L t

/-- **Human wealth over capital income**, the value of future wages. -/
noncomputable def hI (t : ℕ) : ℝ := ∑' k, cI E L (t + k) * ∏ u ∈ range k, qI E L (t + u)

/-- Household `j`'s infinite-horizon saved fraction. -/
noncomputable def phiL (j : I) (t : ℕ) : ℝ := sL E.P (capI E) E.σ L j t

/-- Starting wealth shares. -/
noncomputable def th0L (j : I) : ℝ := (E.P.x0 j + E.ℓ j * hI E L 0) / (1 + hI E L 0)

/-- Products of saved fractions. -/
noncomputable def prL (j : I) (t : ℕ) : ℝ := ∏ u ∈ range t, phiL E L j u

/-- The normaliser. -/
noncomputable def MnL (t : ℕ) : ℝ := ∑ j, th0L E L j * prL E L j t

/-- Wealth shares. -/
noncomputable def thL (j : I) (t : ℕ) : ℝ := th0L E L j * prL E L j t / MnL E L t

/-- The wealth-weighted saved fraction. -/
noncomputable def BtL (t : ℕ) : ℝ := ∑ j, thL E L j t * phiL E L j t

/-- **An infinite-horizon equilibrium capital path.** -/
def IsOneEq (m M : ℝ) : Prop :=
  L 0 = E.P.K0 ∧ (∀ t, L t ∈ Icc m M) ∧
  (∀ t, L (t + 1) = BtL E L t / (1 + (1 - BtL E L t) * hI E L (t + 1)) * fL E L t) ∧
  -- human wealth is a convergent value
  ∀ t, Summable fun k => cI E L (t + k) * ∏ u ∈ range k, qI E L (t + u)

end Inf

/-! ## The limit -/

section Limit

variable {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar)
  {T : ℕ → ℕ} (hT : Tendsto T atTop atTop)
  {Kv : ∀ n, Fin (T n) → ℝ} (hbox : ∀ n, Kv n ∈ box (T n) m M) {L : ℕ → ℝ}
  (hL : ∀ t, Tendsto (fun n => kPath E.P (Kv n) t) atTop (𝓝 (L t)))
include H hbox hL

omit [Nonempty I] in
theorem Lm (t : ℕ) : L t ∈ Icc m M := L_mem H.r hbox hL t

omit [Nonempty I] in
theorem Lpos (t : ℕ) : 0 < L t := lt_of_lt_of_le H.r.base.m_pos (Lm H hbox hL t).1

omit [Nonempty I] in
theorem tendsto_fR (t : ℕ) :
    Tendsto (fun n => fR E t (kPath E.P (Kv n) t)) atTop (𝓝 (fL E L t)) :=
  (((fR_contOn H t).continuousAt (Ioi_mem_nhds (Lpos H hbox hL t))).tendsto).comp (hL t)

omit [Nonempty I] in
theorem tendsto_aR (t : ℕ) :
    Tendsto (fun n => aR E t (kPath E.P (Kv n) t)) atTop (𝓝 (aL E L t)) :=
  (((aR_contOn H t).continuousAt (Ioi_mem_nhds (Lpos H hbox hL t))).tendsto).comp (hL t)

omit [Nonempty I] in
theorem tendsto_sC (t : ℕ) : Tendsto (fun n => sC E (Kv n) t) atTop (𝓝 (sS E L t)) :=
  (hL (t + 1)).div (tendsto_fR H hbox hL t) (fR_pos H t (Lpos H hbox hL t)).ne'

omit [Nonempty I] hbox hL in
/-- Wages over capital income are bounded below on the capital range. -/
theorem cI_lower (L' : ℕ → ℝ) (hL' : ∀ t, L' t ∈ Icc m M) (t : ℕ) :
    (1 - E.P.γ - lbar - E.P.α) * E.Y m / capI E M ≤ cI E L' t := by
  have hm := H.r.base.m_pos
  have hK := lt_of_lt_of_le hm (hL' t).1
  have hMpos : 0 < M := lt_of_lt_of_le hK (hL' t).2
  have hcap : 0 < capI E (L' t) := by
    unfold capI
    have := mul_pos H.r.base.reg.α_pos (H.Y_pos hK)
    have := mul_nonneg (one_sub_delta H) hK.le
    linarith
  have hcapM : capI E (L' t) ≤ capI E M := by
    unfold capI
    have := H.Y_mono hK (hL' t).2
    have := mul_le_mul_of_nonneg_left (hL' t).2 (one_sub_delta H)
    nlinarith [H.r.base.reg.α_pos]
  have hYm : E.Y m ≤ E.Y (L' t) := H.Y_mono hm (hL' t).1
  have hgap : 0 ≤ 1 - E.P.γ - lbar - E.P.α := by linarith [H.levy]
  have e : cI E L' t = (1 - E.P.γ - E.lam t - E.P.α) * E.Y (L' t) / capI E (L' t) := by
    unfold cI aL aR
    rw [one_div_div, div_sub_one hcap.ne']
    congr 1
    unfold fR capI; ring
  rw [e]
  have hlam := H.lam_le t
  have h1 : (1 - E.P.γ - lbar - E.P.α) * E.Y m ≤ (1 - E.P.γ - E.lam t - E.P.α) * E.Y (L' t) :=
    mul_le_mul (by linarith) hYm (le_of_lt (H.Y_pos hm)) (by linarith [gap_pos H t])
  calc (1 - E.P.γ - lbar - E.P.α) * E.Y m / capI E M
      ≤ (1 - E.P.γ - lbar - E.P.α) * E.Y m / capI E (L' t) :=
        div_le_div_of_nonneg_left (mul_nonneg hgap (H.Y_pos hm).le) hcap hcapM
    _ ≤ _ := div_le_div_of_nonneg_right h1 hcap.le

omit [Nonempty I] hbox hL in
theorem cI_lower_pos : 0 < (1 - E.P.γ - lbar - E.P.α) * E.Y m / capI E M := by
  have hm := H.r.base.m_pos
  have hMpos : 0 < M := lt_of_lt_of_le hm (le_trans H.r.base.m_le H.r.base.le_M)
  refine div_pos (mul_pos (by linarith [H.levy]) (H.Y_pos hm)) ?_
  unfold capI
  have := mul_pos H.r.base.reg.α_pos (H.Y_pos hMpos)
  have := mul_nonneg (one_sub_delta H) hMpos.le
  linarith

variable (hfix : ∀ n, Phi E (Kv n) = Kv n) {G : ℕ → ℝ}
  (hG : ∀ t, Tendsto (fun n => gT E (Kv n) t) atTop (𝓝 (G t)))
include hfix hG

omit hfix hL in
theorem G_bounds (t : ℕ) : 1 ≤ G t ∧ G t ≤ gmax E :=
  ⟨ge_of_tendsto (hG t) (Eventually.of_forall fun n => (gT_bounds H (hbox n) t).1),
    le_of_tendsto (hG t) (Eventually.of_forall fun n => (gT_bounds H (hbox n) t).2)⟩

include hT in
theorem G_rec (t : ℕ) :
    G t = (1 + sS E L t * (G (t + 1) - 1)) / aL E L t := by
  have hlim : Tendsto (fun n => (1 + sC E (Kv n) t * (gT E (Kv n) (t + 1) - 1))
      / aR E t (kPath E.P (Kv n) t)) atTop (𝓝 ((1 + sS E L t * (G (t + 1) - 1)) / aL E L t)) :=
    (tendsto_const_nhds.add ((tendsto_sC H hbox hL t).mul ((hG (t + 1)).sub tendsto_const_nhds))).div
      (tendsto_aR H hbox hL t) (aR_pos H t (Lpos H hbox hL t)).ne'
  refine tendsto_nhds_unique (hG t) (hlim.congr' ?_)
  filter_upwards [hT.eventually_ge_atTop (t + 1)] with n hn
  exact (gT_fix H (hbox n) (hfix n) (t := t) (by omega)).symm


include hT in
/-- **Human wealth is the limit of the horizon ratios, and the value of the
wage series.** -/
theorem hI_hasSum (t : ℕ) :
    HasSum (fun k => cI E L (t + k) * ∏ u ∈ range k, qI E L (t + u)) (G t - 1) := by
  refine hasSum_of_rec (c := cI E L) (q := qI E L) (h := fun t => G t - 1)
    (cI_lower_pos H) (cI_lower H L (Lm H hbox hL)) (fun t => ?_)
    (fun t => by linarith [(G_bounds H hbox hG t).1]) (fun t => sub_le_sub_right (G_bounds H hbox hG t).2 1)
    (fun t => ?_) t
  · exact div_nonneg (div_nonneg (Lpos H hbox hL (t + 1)).le (fR_pos H t (Lpos H hbox hL t)).le)
      (aR_pos H t (Lpos H hbox hL t)).le
  · have hr := G_rec H hT hbox hL hfix hG t
    have ha := aR_pos H t (Lpos H hbox hL t)
    unfold cI qI
    show G t - 1 = 1 / aL E L t - 1 + sS E L t / aL E L t * (G (t + 1) - 1)
    rw [hr]
    unfold aL at ha ⊢
    field_simp
    ring

include hT in
/-- **Human wealth converges.** -/
theorem tendsto_gT (t : ℕ) :
    Tendsto (fun n => gT E (Kv n) t) atTop (𝓝 (1 + hI E L t)) := by
  have e : hI E L t = G t - 1 := (hI_hasSum H hT hbox hL hfix hG t).tsum_eq
  rw [e, add_sub_cancel]
  exact hG t

include hT in
theorem hI_bounds (t : ℕ) : 0 ≤ hI E L t ∧ 1 + hI E L t ≤ gmax E := by
  have h1 := tendsto_gT H hT hbox hL hfix hG t
  have hlo : 1 ≤ 1 + hI E L t :=
    ge_of_tendsto h1 (Eventually.of_forall fun n => (gT_bounds H (hbox n) t).1)
  have hhi : 1 + hI E L t ≤ gmax E :=
    le_of_tendsto h1 (Eventually.of_forall fun n => (gT_bounds H (hbox n) t).2)
  exact ⟨by linarith, hhi⟩

omit hfix hG in
include hT in
omit [Nonempty I] in
theorem tendsto_phi (j : I) (t : ℕ) :
    Tendsto (fun n => phi E (Kv n) j t) atTop (𝓝 (phiL E L j t)) :=
  tendsto_sF H.r hT hbox hL j t

omit hfix hG in
omit [Nonempty I] in
theorem phiL_pos (j : I) (t : ℕ) : 0 < phiL E L j t := sL_pos H.r hbox hL j t

include hT in
theorem tendsto_th0 (j : I) : Tendsto (fun n => th0 E (Kv n) j) atTop (𝓝 (th0L E L j)) := by
  have hg := tendsto_gT H hT hbox hL hfix hG 0
  have hpos : 0 < 1 + hI E L 0 := by linarith [(hI_bounds H hT hbox hL hfix hG 0).1]
  have h := (tendsto_const_nhds (x := E.P.x0 j)).add
    ((tendsto_const_nhds (x := E.ℓ j)).mul (hg.sub (tendsto_const_nhds (x := (1 : ℝ)))))
  have := h.div hg hpos.ne'
  rw [add_sub_cancel_left] at this
  exact this

omit hfix hG in
omit [Nonempty I] hbox hL in
theorem th0L_pos (hh : 0 ≤ hI E L 0) (j : I) : 0 < th0L E L j := by
  unfold th0L
  have := mul_nonneg (H.ℓ_nonneg j) hh
  exact div_pos (by linarith [H.r.base.reg.x0_pos j]) (by linarith)

omit hfix hG in
include hT in
omit [Nonempty I] in
theorem tendsto_pr (j : I) (t : ℕ) : Tendsto (fun n => pr E (Kv n) j t) atTop (𝓝 (prL E L j t)) :=
  tendsto_finsetProd _ fun u _ => tendsto_phi H hT hbox hL j u

omit hfix hG in
omit [Nonempty I] in
theorem prL_pos (j : I) (t : ℕ) : 0 < prL E L j t :=
  Finset.prod_pos fun u _ => phiL_pos H hbox hL j u

include hT in
theorem MnL_pos (t : ℕ) : 0 < MnL E L t :=
  Finset.sum_pos (fun j _ => mul_pos (th0L_pos H (hI_bounds H hT hbox hL hfix hG 0).1 j)
    (prL_pos H hbox hL j t)) Finset.univ_nonempty

include hT in
theorem tendsto_Mn (t : ℕ) : Tendsto (fun n => Mn E (Kv n) t) atTop (𝓝 (MnL E L t)) :=
  tendsto_finsetSum _ fun j _ => (tendsto_th0 H hT hbox hL hfix hG j).mul (tendsto_pr H hT hbox hL j t)

include hT in
theorem tendsto_th (j : I) (t : ℕ) : Tendsto (fun n => th E (Kv n) j t) atTop (𝓝 (thL E L j t)) :=
  ((tendsto_th0 H hT hbox hL hfix hG j).mul (tendsto_pr H hT hbox hL j t)).div (tendsto_Mn H hT hbox hL hfix hG t)
    (MnL_pos H hT hbox hL hfix hG t).ne'

include hT in
theorem tendsto_Bt (t : ℕ) : Tendsto (fun n => Bt E (Kv n) t) atTop (𝓝 (BtL E L t)) :=
  tendsto_finsetSum _ fun j _ => (tendsto_th H hT hbox hL hfix hG j t).mul (tendsto_phi H hT hbox hL j t)

include hT in
theorem BtL_bounds (t : ℕ) : ρlo / (1 + ρlo) ≤ BtL E L t ∧ BtL E L t ≤ E.shi :=
  ⟨ge_of_tendsto (tendsto_Bt H hT hbox hL hfix hG t) (Eventually.of_forall fun n =>
      (Bt_bounds H (hbox n) t).1),
    le_of_tendsto (tendsto_Bt H hT hbox hL hfix hG t) (Eventually.of_forall fun n =>
      (Bt_bounds H (hbox n) t).2)⟩

include hT in
/-- **The limit of fixed points is an equilibrium (PROVED).** -/
theorem limit_is_eq : IsOneEq E L m M := by
  refine ⟨?_, Lm H hbox hL, fun t => ?_, fun t => (hI_hasSum H hT hbox hL hfix hG t).summable⟩
  · have h0 : ∀ n, kPath E.P (Kv n) 0 = E.P.K0 := fun n => by simp [kPath]
    exact tendsto_nhds_unique (hL 0) (by simp only [h0]; exact tendsto_const_nhds)
  · obtain ⟨hB0, hB1⟩ := BtL_bounds H hT hbox hL hfix hG t
    have hh := (hI_bounds H hT hbox hL hfix hG (t + 1)).1
    have hshi1 : E.shi < 1 := H.shi_lt
    have hden : 0 < 1 + (1 - BtL E L t) * hI E L (t + 1) := by nlinarith
    have hg := tendsto_gT H hT hbox hL hfix hG (t + 1)
    have hrhs : Tendsto (fun n => Bt E (Kv n) t / (1 + (1 - Bt E (Kv n) t) * (gT E (Kv n) (t + 1) - 1))
        * fR E t (kPath E.P (Kv n) t)) atTop
        (𝓝 (BtL E L t / (1 + (1 - BtL E L t) * (1 + hI E L (t + 1) - 1)) * fL E L t)) := by
      refine ((tendsto_Bt H hT hbox hL hfix hG t).div (tendsto_const_nhds.add
        ((tendsto_const_nhds.sub (tendsto_Bt H hT hbox hL hfix hG t)).mul
          (hg.sub tendsto_const_nhds))) ?_).mul (tendsto_fR H hbox hL t)
      simpa using hden.ne'
    simp only [add_sub_cancel_left] at hrhs
    refine tendsto_nhds_unique (hL (t + 1)) (hrhs.congr' ?_)
    filter_upwards [hT.eventually_ge_atTop (t + 1)] with n hn
    have e : kPath E.P (Kv n) (t + 1) = Kv n ⟨t, by omega⟩ := by
      simp [kPath, show t + 1 ≤ T n by omega]
    rw [e, ← congrFun (hfix n) ⟨t, by omega⟩]
    rfl

end Limit

/-! ## Existence -/

/-- **An infinite-horizon equilibrium exists (PROVED).** -/
theorem one_chain_exists {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar) :
    ∃ L : ℕ → ℝ, IsOneEq E L m M ∧ (∀ t, 0 ≤ hI E L t ∧ 1 + hI E L t ≤ gmax E) ∧
      ∀ t, ρlo / (1 + ρlo) ≤ BtL E L t ∧ BtL E L t ≤ E.shi := by
  have hex := fun T => fixed_point_exists H T
  choose Kv hbox hfix using hex
  set B := max M (gmax E) with hB
  -- capital at even indices, the horizon ratio at odd ones
  set a : ℕ → ℕ → ℝ := fun T t =>
    if t % 2 = 0 then kPath E.P (Kv T) (t / 2) else gT E (Kv T) (t / 2) with ha
  have hbd : ∀ T t, |a T t| ≤ B := fun T t => by
    simp only [ha]
    split_ifs
    · have := kP_mem H (hbox T) (t / 2)
      rw [abs_le]; constructor <;> linarith [H.r.base.m_pos, this.1, this.2, le_max_left M (gmax E)]
    · have := gT_bounds H (hbox T) (t / 2)
      rw [abs_le]; constructor <;> linarith [this.1, this.2, le_max_right M (gmax E)]
  obtain ⟨φ, Z, hφ, hZ⟩ := StochasticCRRAInfinite.diagonal_subsequence hbd
  have hL : ∀ t, Tendsto (fun n => kPath E.P (Kv (φ n)) t) atTop (𝓝 (Z (2 * t))) := fun t => by
    have := hZ (2 * t)
    simpa [ha, Nat.mul_mod_right, Nat.mul_div_cancel_left t two_pos] using this
  have hG : ∀ t, Tendsto (fun n => gT E (Kv (φ n)) t) atTop (𝓝 (Z (2 * t + 1))) := fun t => by
    have := hZ (2 * t + 1)
    have e1 : (2 * t + 1) % 2 = 1 := by omega
    have e2 : (2 * t + 1) / 2 = t := by omega
    simpa [ha, e1, e2] using this
  have hT : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hboxφ : ∀ n, Kv (φ n) ∈ box (φ n) m M := fun n => hbox (φ n)
  have hfixφ : ∀ n, Phi E (Kv (φ n)) = Kv (φ n) := fun n => hfix (φ n)
  exact ⟨fun t => Z (2 * t), limit_is_eq (Kv := fun n => Kv (φ n)) H hT hboxφ hL hfixφ hG,
    fun t => hI_bounds (Kv := fun n => Kv (φ n)) H hT hboxφ hL hfixφ hG t,
    fun t => BtL_bounds (Kv := fun n => Kv (φ n)) H hT hboxφ hL hfixφ hG t⟩

/-! ## The households on an equilibrium path -/

section House

variable (E : Econ I κ J) (L : ℕ → ℝ)

/-- The gross return on claims. -/
noncomputable def RL1 (t : ℕ) : ℝ := retG (capI E) (L t)

/-- Total wealth: capital income plus human wealth. -/
noncomputable def OmL (t : ℕ) : ℝ := aL E L t * fL E L t * (1 + hI E L t)

/-- Aggregate human wealth. -/
noncomputable def HhL (t : ℕ) : ℝ := aL E L t * fL E L t * hI E L t

/-- Aggregate net wages. -/
noncomputable def WwL (t : ℕ) : ℝ := fL E L t - capI E (L t)

/-- Household `j`'s claims entering date `t`. -/
noncomputable def FjL (j : I) (t : ℕ) : ℝ := (thL E L j t * OmL E L t - E.ℓ j * HhL E L t) / RL1 E L t

/-- Household `j`'s consumption. -/
noncomputable def cjL (j : I) (t : ℕ) : ℝ := (1 - phiL E L j t) * (thL E L j t * OmL E L t)

end House

section HouseProps

variable {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar) {L : ℕ → ℝ}
  (hEq : IsOneEq E L m M) (hh : ∀ t, 0 ≤ hI E L t ∧ 1 + hI E L t ≤ gmax E)
  (hB : ∀ t, ρlo / (1 + ρlo) ≤ BtL E L t ∧ BtL E L t ≤ E.shi)
include H hEq

omit [Nonempty I] in
theorem Lp (t : ℕ) : 0 < L t := lt_of_lt_of_le H.r.base.m_pos (hEq.2.1 t).1

omit [Nonempty I] in
theorem fL_pos (t : ℕ) : 0 < fL E L t := fR_pos H t (Lp H hEq t)

omit [Nonempty I] in
theorem aL_pos (t : ℕ) : 0 < aL E L t := aR_pos H t (Lp H hEq t)

omit [Nonempty I] in
theorem RL1_pos (t : ℕ) : 0 < RL1 E L t := retG_pos H.r.base (Lp H hEq t)

omit [Nonempty I] in
theorem capI_eq (t : ℕ) : capI E (L t) = aL E L t * fL E L t := by
  unfold aL fL aR; field_simp [(fR_pos H t (Lp H hEq t)).ne']

omit [Nonempty I] in
theorem RL1_mul (t : ℕ) : RL1 E L t * L t = capI E (L t) := by
  unfold RL1 retG; field_simp [(Lp H hEq t).ne']

omit [Nonempty I] in
theorem phiL_pos' (j : I) (t : ℕ) : 0 < phiL E L j t :=
  (dated_crra_bellman (pathHyp_of H.r hEq.2.1 j) t one_pos).2.1

omit [Nonempty I] in
theorem phiL_lt (j : I) (t : ℕ) : phiL E L j t < 1 :=
  (dated_crra_bellman (pathHyp_of H.r hEq.2.1 j) t one_pos).2.2.1

include hh

omit [Nonempty I] hh in
theorem cI_bounds (t : ℕ) : 0 ≤ cI E L t ∧ cI E L t ≤ 1 / amin E - 1 := by
  have hK := Lp H hEq t
  have ha := aR_pos H t hK
  have ha1 := aR_lt_one H t hK
  have hge := aR_ge H t hK
  unfold cI aL
  refine ⟨by rw [sub_nonneg, le_div_iff₀ ha]; linarith, ?_⟩
  have := one_div_le_one_div_of_le (amin_pos H) hge
  linarith

omit [Nonempty I] hh in
theorem rate_eq (t : ℕ) :
    L (t + 1) / fL E L t = BtL E L t / (1 + (1 - BtL E L t) * hI E L (t + 1)) := by
  rw [hEq.2.2.1 t]; field_simp [(fL_pos H hEq t).ne']

omit [Nonempty I] H hh in
/-- **Human wealth is the value of future wages:** `h_t = c_t + q_t h_{t+1}`. -/
theorem hI_rec (t : ℕ) : hI E L t = cI E L t + qI E L t * hI E L (t + 1) := by
  unfold hI
  rw [(hEq.2.2.2 t).tsum_eq_zero_add]
  simp only [add_zero, Finset.prod_range_zero, mul_one]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [Finset.prod_range_succ']
  have h1 : t + (k + 1) = t + 1 + k := by omega
  have h2 : ∏ u ∈ range k, qI E L (t + (u + 1)) = ∏ u ∈ range k, qI E L (t + 1 + u) :=
    Finset.prod_congr rfl fun u _ => by congr 1; omega
  rw [h1, h2]
  simp only [add_zero]
  ring

omit [Nonempty I] hh in
/-- The ratio of total wealth to capital income: `g_t = (1 + s_t h_{t+1})/a_t`. -/
theorem g_rec (t : ℕ) :
    aL E L t * (1 + hI E L t) = 1 + L (t + 1) / fL E L t * hI E L (t + 1) := by
  rw [hI_rec hEq t]
  unfold cI qI sS
  field_simp [(aL_pos H hEq t).ne']
  ring

include hB in
omit [Nonempty I] in
theorem settle (t : ℕ) :
    L (t + 1) * (1 + hI E L (t + 1))
      = BtL E L t * (fL E L t + L (t + 1) * hI E L (t + 1)) := by
  have hr := rate_eq H hEq t
  have hf := fL_pos H hEq t
  obtain ⟨hh0, -⟩ := hh (t + 1)
  have hshi1 : E.shi < 1 := H.shi_lt
  have hd : 0 < 1 + (1 - BtL E L t) * hI E L (t + 1) := by nlinarith [(hB t).2]
  rw [div_eq_div_iff hf.ne' hd.ne'] at hr
  nlinarith [hr]

include hh in
omit [Nonempty I] hEq in
theorem th0L_pos' (j : I) : 0 < th0L E L j := th0L_pos H (hh 0).1 j

omit [Nonempty I] hh in
theorem prL_pos' (j : I) (t : ℕ) : 0 < prL E L j t :=
  Finset.prod_pos fun u _ => phiL_pos' H hEq j u

include hh in
theorem MnL_pos' (t : ℕ) : 0 < MnL E L t :=
  Finset.sum_pos (fun j _ => mul_pos (th0L_pos' H hh j) (prL_pos' H hEq j t)) Finset.univ_nonempty

include hh in
theorem thL_pos (j : I) (t : ℕ) : 0 < thL E L j t :=
  div_pos (mul_pos (th0L_pos' H hh j) (prL_pos' H hEq j t)) (MnL_pos' H hEq hh t)

include hh in
theorem thL_sum (t : ℕ) : ∑ j, thL E L j t = 1 := by
  unfold thL; rw [← Finset.sum_div]; exact div_self (MnL_pos' H hEq hh t).ne'

include hh in
theorem thL_succ (j : I) (t : ℕ) :
    thL E L j (t + 1) * BtL E L t = thL E L j t * phiL E L j t := by
  have hB : BtL E L t = MnL E L (t + 1) / MnL E L t := by
    unfold BtL thL MnL prL
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.prod_range_succ]; ring
  rw [hB]
  unfold thL prL
  have h1 := (MnL_pos' H hEq hh t).ne'
  have h2 := (MnL_pos' H hEq hh (t + 1)).ne'
  rw [Finset.prod_range_succ]
  field_simp

omit [Nonempty I] hh in
theorem OmL_eq (t : ℕ) : OmL E L t = fL E L t + L (t + 1) * hI E L (t + 1) := by
  have hg := g_rec H hEq t
  have hf := (fL_pos H hEq t).ne'
  unfold OmL
  calc aL E L t * fL E L t * (1 + hI E L t) = (aL E L t * (1 + hI E L t)) * fL E L t := by ring
    _ = _ := by rw [hg]; field_simp

include hh hB in
omit [Nonempty I] in
/-- **Total wealth grows at the return times the wealth-weighted saved fraction.** -/
theorem OmL_succ (t : ℕ) : OmL E L (t + 1) = RL1 E L (t + 1) * BtL E L t * OmL E L t := by
  have e : OmL E L (t + 1) = capI E (L (t + 1)) * (1 + hI E L (t + 1)) := by
    unfold OmL; rw [capI_eq H hEq]
  rw [e, ← RL1_mul H hEq (t + 1), OmL_eq H hEq t]
  have := settle H hEq hh hB t
  calc RL1 E L (t + 1) * L (t + 1) * (1 + hI E L (t + 1))
      = RL1 E L (t + 1) * (L (t + 1) * (1 + hI E L (t + 1))) := by ring
    _ = _ := by rw [this]; ring

include hh hB in
/-- **Each household's wealth grows at `φ_{j,t} R_{t+1}`.** -/
theorem Omj_succ (j : I) (t : ℕ) :
    thL E L j (t + 1) * OmL E L (t + 1)
      = phiL E L j t * RL1 E L (t + 1) * (thL E L j t * OmL E L t) := by
  rw [OmL_succ H hEq hh hB t]
  calc thL E L j (t + 1) * (RL1 E L (t + 1) * BtL E L t * OmL E L t)
      = RL1 E L (t + 1) * (thL E L j (t + 1) * BtL E L t) * OmL E L t := by ring
    _ = _ := by rw [thL_succ H hEq hh j t]; ring

include hh hB in
omit [Nonempty I] hh hB in
/-- **Human wealth is the value of net wages.** -/
theorem HhL_succ (t : ℕ) : HhL E L (t + 1) = RL1 E L (t + 1) * (HhL E L t - WwL E L t) := by
  have e : HhL E L (t + 1) = capI E (L (t + 1)) * hI E L (t + 1) := by
    unfold HhL; rw [capI_eq H hEq]
  have e2 : HhL E L t - WwL E L t = OmL E L t - fL E L t := by
    unfold HhL WwL OmL; rw [capI_eq H hEq]; ring
  rw [e, e2, OmL_eq H hEq t, ← RL1_mul H hEq (t + 1)]
  ring

include hh in
omit [Nonempty I] in
theorem HhL_nonneg (t : ℕ) : 0 ≤ HhL E L t :=
  mul_nonneg (mul_pos (aL_pos H hEq t) (fL_pos H hEq t)).le (hh t).1

omit [Nonempty I] hh in
theorem RFjL (j : I) (t : ℕ) :
    RL1 E L t * FjL E L j t = thL E L j t * OmL E L t - E.ℓ j * HhL E L t := by
  unfold FjL; field_simp [(RL1_pos H hEq t).ne']

include hh hB in
/-- **The budget:** `c_{j,t} + F_{j,t+1} = R_t F_{j,t} + ℓ_j W_t`. -/
theorem budgetL (j : I) (t : ℕ) :
    cjL E L j t + FjL E L j (t + 1) = RL1 E L t * FjL E L j t + E.ℓ j * WwL E L t := by
  have hF : FjL E L j (t + 1)
      = phiL E L j t * (thL E L j t * OmL E L t) - E.ℓ j * (HhL E L t - WwL E L t) := by
    unfold FjL
    rw [Omj_succ H hEq hh hB, HhL_succ H hEq]
    field_simp [(RL1_pos H hEq (t + 1)).ne']
  rw [hF, RFjL H hEq]
  unfold cjL
  ring

include hh in
/-- **Claims clear.** -/
theorem claimsL (t : ℕ) : ∑ j, FjL E L j t = L t := by
  unfold FjL
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    thL_sum H hEq hh, H.ℓ_sum, div_eq_iff (RL1_pos H hEq t).ne', mul_comm (L t), RL1_mul H hEq,
    capI_eq H hEq]
  unfold OmL HhL
  ring

include hh in
omit [Nonempty I] in
/-- **Claims start at `x0_j K0`.** -/
theorem FjL_zero (j : I) : FjL E L j 0 = E.P.x0 j * E.P.K0 := by
  have hsum : ∑ i, th0L E L i = 1 := by
    have hh0 := (hh 0).1
    unfold th0L
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, H.r.base.reg.x0_sum, H.ℓ_sum]
    field_simp [show 1 + hI E L 0 ≠ 0 by linarith]
  have hth : thL E L j 0 = th0L E L j := by simp [thL, prL, MnL, hsum]
  have hR := RL1_mul H hEq 0
  rw [capI_eq H hEq 0] at hR
  have hh0 := (hh 0).1
  unfold FjL
  rw [hth, div_eq_iff (RL1_pos H hEq 0).ne']
  unfold th0L OmL HhL
  rw [← hEq.1]
  have key : (E.P.x0 j + E.ℓ j * hI E L 0) / (1 + hI E L 0)
      * (aL E L 0 * fL E L 0 * (1 + hI E L 0))
      = (E.P.x0 j + E.ℓ j * hI E L 0) * (aL E L 0 * fL E L 0) := by
    field_simp [show 1 + hI E L 0 ≠ 0 by linarith]
  rw [key]
  linear_combination (-E.P.x0 j) * hR

include hh hB in
/-- **Consumption and new capital use up the resources.** -/
theorem goodsL (t : ℕ) : (∑ j, cjL E L j t) + L (t + 1) = fL E L t := by
  have hsum : ∑ j, cjL E L j t = (1 - BtL E L t) * OmL E L t := by
    unfold cjL BtL
    rw [show (1 - ∑ j, thL E L j t * phiL E L j t) = ∑ j, thL E L j t - ∑ j, thL E L j t * phiL E L j t
      by rw [thL_sum H hEq hh], ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hO := OmL_eq H hEq t
  have hs := settle H hEq hh hB t
  rw [hO]
  nlinarith [hs]

include hh in
theorem BtL_le_phi (j : I) (t : ℕ) (hj : ∀ i, phiL E L i t ≤ phiL E L j t) :
    BtL E L t ≤ phiL E L j t := by
  unfold BtL
  calc ∑ i, thL E L i t * phiL E L i t ≤ ∑ i, thL E L i t * phiL E L j t :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hj i) (thL_pos H hEq hh i t).le
    _ = phiL E L j t := by rw [← Finset.sum_mul, thL_sum H hEq hh, one_mul]

theorem BtL_pos (t : ℕ) : 0 < BtL E L t :=
  Finset.sum_pos (fun j _ => mul_pos (thL_pos H hEq hh j t) (phiL_pos' H hEq j t))
    Finset.univ_nonempty

/-- The most patient household's wealth share never falls. -/
theorem thL_mono (j : I) (hj : ∀ t i, phiL E L i t ≤ phiL E L j t) :
    ∀ t, thL E L j 0 ≤ thL E L j t
  | 0 => le_rfl
  | t + 1 => by
      have ih := thL_mono j hj t
      have hs := thL_succ H hEq hh j t
      have hBp := BtL_pos H hEq hh t
      have hBle := BtL_le_phi H hEq hh j t (hj t)
      have hth := thL_pos H hEq hh j t
      have : thL E L j t ≤ thL E L j (t + 1) := by
        by_contra hc
        push Not at hc
        have := mul_lt_mul_of_pos_right hc hBp
        nlinarith [mul_le_mul_of_nonneg_left hBle hth.le]
      linarith

omit [Nonempty I] hh in
/-- Claims are never negative exactly when the wealth share covers the
labour share of human wealth. -/
theorem FjL_nonneg_iff (j : I) (t : ℕ) :
    0 ≤ FjL E L j t ↔ E.ℓ j * hI E L t ≤ thL E L j t * (1 + hI E L t) := by
  unfold FjL OmL HhL
  rw [div_nonneg_iff]
  have hR := RL1_pos H hEq t
  have haf := mul_pos (aL_pos H hEq t) (fL_pos H hEq t)
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
    · nlinarith
    · linarith
  · intro h
    left
    refine ⟨?_, hR.le⟩
    nlinarith

end HouseProps

/-! ## Patience orders saved fractions -/

/-- With the same curvature, a more patient household saves a larger
fraction of total wealth at every date, on every return path. -/
theorem sOpt_mono {σ β β' k : ℝ} {R : ℕ → ℝ} (H : PathHyp σ β R k) (H' : PathHyp σ β' R k)
    (hb : β ≤ β') (t : ℕ) : sOpt σ β R t ≤ sOpt σ β' R t := by
  have hz : z σ β R t ≤ z σ β' R t := by
    unfold z
    refine (summable_prodRho H t).tsum_le_tsum (fun n => ?_) (summable_prodRho H' t)
    unfold prodRho
    refine Finset.prod_le_prod₀ (fun s _ => (rho_pos H _).le) fun s _ => ?_
    unfold rho
    rw [kapT_eq, kapT_eq]
    exact Real.rpow_le_rpow (mul_pos H.β_pos (Real.rpow_pos_of_pos (H.R_pos _) _)).le
      (mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos (H.R_pos _) _).le)
      (one_div_pos.mpr H.σ_pos).le
  have e : ∀ {b : ℝ} (Hb : PathHyp σ b R k), sOpt σ b R t = 1 - 1 / z σ b R t := by
    intro b Hb
    unfold sOpt
    have hz1 := z_pos Hb t
    have hr := z_rec Hb t
    field_simp
    linarith
  rw [e H, e H']
  have := z_pos H t
  have : 1 / z σ β' R t ≤ 1 / z σ β R t := one_div_le_one_div_of_le this hz
  linarith

/-! ## No borrowing -/

/-- **No household borrows (PROVED)**, when all share one curvature, labour
sits with the most patient households, and each household with labour
starts with claims of at least `ℓ_j (1 - 1/gmax)`. -/
theorem no_borrowing {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar)
    {L : ℕ → ℝ} (hEq : IsOneEq E L m M) (hh : ∀ t, 0 ≤ hI E L t ∧ 1 + hI E L t ≤ gmax E)
    (hσ : ∀ i j, E.σ i = E.σ j) (hPL : CompleteLoopHouseholds.PatientLabour E.P E.ℓ)
    (hstart : ∀ j, 0 < E.ℓ j → E.ℓ j * (1 - 1 / gmax E) ≤ E.P.x0 j) (j : I) (t : ℕ) :
    0 ≤ FjL E L j t := by
  rw [FjL_nonneg_iff H hEq]
  have hth := thL_pos H hEq hh j t
  obtain ⟨hh0, hhg⟩ := hh t
  rcases (H.ℓ_nonneg j).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; nlinarith
  · have hphi : ∀ t i, phiL E L i t ≤ phiL E L j t := fun t i => by
      have Hi := pathHyp_of H.r hEq.2.1 i
      have Hj := pathHyp_of H.r hEq.2.1 j
      unfold phiL sL
      rw [hσ i j] at Hi ⊢
      exact sOpt_mono Hi Hj (hPL j hpos i) t
    have hmono := thL_mono H hEq hh j hphi t
    have hsum : ∑ i, th0L E L i = 1 := by
      have := (hh 0).1
      unfold th0L
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, H.r.base.reg.x0_sum, H.ℓ_sum]
      field_simp [show 1 + hI E L 0 ≠ 0 by linarith]
    have h0 : thL E L j 0 = th0L E L j := by simp [thL, prL, MnL, hsum]
    have hg1 : 1 ≤ gmax E := le_trans (by linarith) hhg
    have hc0 : E.ℓ j * (1 - 1 / gmax E) ≤ th0L E L j := by
      have hx := hstart j hpos
      have hz := (hh 0).1
      unfold th0L
      rw [le_div_iff₀ (by linarith)]
      have h1g : 0 ≤ 1 - 1 / gmax E := by
        rw [sub_nonneg, div_le_one (by linarith)]; exact hg1
      have h1g' : 1 - 1 / gmax E ≤ 1 := by
        have : 0 ≤ 1 / gmax E := by positivity
        linarith
      nlinarith [mul_le_mul_of_nonneg_left h1g' (mul_nonneg hpos.le hz)]
    -- ℓ h ≤ ℓ (1 - 1/gmax)(1 + h) ≤ θ (1 + h)
    have hstep : E.ℓ j * hI E L t ≤ E.ℓ j * (1 - 1 / gmax E) * (1 + hI E L t) := by
      have hgpos : 0 < gmax E := by linarith
      have : hI E L t ≤ (1 - 1 / gmax E) * (1 + hI E L t) := by
        rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
        have : (1 + hI E L t) / gmax E ≤ 1 := by rw [div_le_one hgpos]; exact hhg
        linarith
      nlinarith [mul_le_mul_of_nonneg_left this hpos.le]
    have : E.ℓ j * (1 - 1 / gmax E) * (1 + hI E L t) ≤ thL E L j t * (1 + hI E L t) :=
      mul_le_mul_of_nonneg_right (le_trans hc0 (h0 ▸ hmono)) (by linarith)
    linarith


/-! ## Patience alone does not order saving -/

/-- At a constant return the saved fraction is `ρ`. -/
theorem sOpt_const {σ β k : ℝ} (H : PathHyp σ β (fun _ => (9 : ℝ)) k) :
    sOpt σ β (fun _ => 9) 0 = (β * 9 ^ (1 - σ)) ^ (1 / σ) := by
  have hz : z σ β (fun _ => (9 : ℝ)) 1 = z σ β (fun _ => 9) 0 := by
    simp [z, prodRho, rho, kapT_eq]
  unfold sOpt
  rw [hz, mul_div_assoc, div_self (z_pos H 0).ne', mul_one]
  simp [rho, kapT_eq]

/-- **NEGATIVE: drop the shared curvature in `no_borrowing`.** With
different curvatures a more patient household can save a smaller fraction.
At the constant return `9`, a household with `σ = 1/2`, `β = 1/4` saves
`9/16` of total wealth, while one with `σ = 2` and the larger `β = 1/2`
saves `(1/18)^{1/2} < 9/16`. So `sOpt_mono`, and with it the step of
`no_borrowing` that puts labour with the highest savers, needs one
curvature. -/
theorem patience_without_curvature_NEGATIVE :
    ∃ σ β σ' β' : ℝ, PathHyp σ β (fun _ => 9) (3 / 4) ∧ PathHyp σ' β' (fun _ => 9) (1 / 18) ∧
      β < β' ∧ sOpt σ' β' (fun _ => 9) 0 < sOpt σ β (fun _ => 9) 0 := by
  have h9 : (9 : ℝ) ^ (1 - 1 / 2 : ℝ) = 3 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h9' : (9 : ℝ) ^ (1 - 2 : ℝ) = 1 / 9 := by
    rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have H : PathHyp (1 / 2) (1 / 4) (fun _ => (9 : ℝ)) (3 / 4) :=
    ⟨by norm_num, by norm_num, by norm_num, fun _ => by norm_num, by norm_num,
      fun _ => by rw [h9]; norm_num⟩
  have H' : PathHyp 2 (1 / 2) (fun _ => (9 : ℝ)) (1 / 18) :=
    ⟨by norm_num, by norm_num, by norm_num, fun _ => by norm_num, by norm_num,
      fun _ => by rw [h9']; norm_num⟩
  refine ⟨1 / 2, 1 / 4, 2, 1 / 2, H, H', by norm_num, ?_⟩
  rw [sOpt_const H, sOpt_const H', h9, h9']
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.rpow_two,
    show (1 / 2 * (1 / 9) : ℝ) = 1 / 18 by norm_num, ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-! ## Whole-plan CRRA optimality -/

/-- The closed-form saved fraction is `1 - 1/z_t`. -/
theorem sOpt_eq {σ β k : ℝ} {R : ℕ → ℝ} (H : PathHyp σ β R k) (t : ℕ) :
    sOpt σ β R t = 1 - 1 / z σ β R t := by
  unfold sOpt
  have hz1 := z_pos H t
  have hr := z_rec H t
  field_simp
  linarith

/-- The saved fraction is at most `r = k^{1/σ}`. -/
theorem sOpt_le_r {σ β k : ℝ} {R : ℕ → ℝ} (H : PathHyp σ β R k) (t : ℕ) :
    sOpt σ β R t ≤ k ^ (1 / σ) := by
  rw [sOpt_eq H]
  have hr := r_lt_one H
  have hz := z_bounds H t
  have hzp := z_pos H t
  have : 1 - k ^ (1 / σ) ≤ 1 / z σ β R t := by
    rw [le_div_iff₀ hzp]
    have := (le_div_iff₀ (by linarith : (0:ℝ) < 1 - k ^ (1 / σ))).mp hz.2
    linarith
  linarith

/-- Discounted CRRA utility of a plan over its first `T` dates. -/
noncomputable def utilC (σ β : ℝ) (c : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, β ^ t * CrraGeneralSigma.crraUtility σ (c t)

/-- **The CRRA Euler equation along the closed-form plan.** Consumption
`c_t = Ω_t / z_t` with `Ω_{t+1} = s_t R_{t+1} Ω_t` satisfies
`R_{t+1} β c_{t+1}^{-σ} = c_t^{-σ}`. -/
theorem crra_euler {σ β k : ℝ} {R Om : ℕ → ℝ} (H : PathHyp σ β R k) (hOm : ∀ t, 0 < Om t)
    (hgrow : ∀ t, Om (t + 1) = sOpt σ β R t * R (t + 1) * Om t) (t : ℕ) :
    R (t + 1) * β * (Om (t + 1) / z σ β R (t + 1)) ^ (-σ) = (Om t / z σ β R t) ^ (-σ) := by
  have hR := H.R_pos (t + 1)
  have hz := z_pos H t
  have hz1 := z_pos H (t + 1)
  have hκ := kapT_pos H t
  have hρ := rho_pos H t
  have hx := div_pos (hOm t) hz
  have hσ := H.σ_pos
  have e1 : Om (t + 1) / z σ β R (t + 1) = R (t + 1) * rho σ β R t * (Om t / z σ β R t) := by
    rw [hgrow t]; unfold sOpt; field_simp
  have e2 : rho σ β R t ^ (-σ) = (kapT σ β R t)⁻¹ := by
    unfold rho
    rw [← Real.rpow_mul hκ.le, show 1 / σ * -σ = -1 by field_simp, Real.rpow_neg_one]
  have e3 : R (t + 1) ^ (1 - σ) = R (t + 1) * R (t + 1) ^ (-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]
  rw [e1, Real.mul_rpow (mul_pos hR hρ).le hx.le, Real.mul_rpow hR.le hρ.le, e2, kapT_eq, e3]
  have hRs := Real.rpow_pos_of_pos hR (-σ)
  have hβ := H.β_pos
  field_simp

/-- **Whole-plan CRRA optimality (PROVED).** Along the closed-form plan,
consumption `Ω_t/z_t` out of total wealth `Ω_t`, claims `Fs` and income
`y`, no plan with the same starting claims, claims never negative, and
the same budget gives more discounted CRRA utility over the first `T`
dates, up to the tail `β^T c_T^{-σ} Ω_T` (`crra_tail_tendsto`). -/
theorem crra_plan_optimal {σ β k : ℝ} {R Om y Fs c F : ℕ → ℝ} (H : PathHyp σ β R k)
    (hOm : ∀ t, 0 < Om t)
    (hgrow : ∀ t, Om (t + 1) = sOpt σ β R t * R (t + 1) * Om t)
    (hbs : ∀ t, Om t / z σ β R t + Fs (t + 1) = R t * Fs t + y t)
    (hcap : ∀ t, R t * Fs t ≤ Om t)
    (T : ℕ) (hF0 : F 0 = Fs 0) (hFn : ∀ t, 0 ≤ F t) (hc : ∀ t, t < T → 0 < c t)
    (hb : ∀ t, t < T → c t + F (t + 1) = R t * F t + y t) :
    utilC σ β c T ≤ utilC σ β (fun t => Om t / z σ β R t) T
      + β ^ T * (Om T / z σ β R T) ^ (-σ) * Om T := by
  set cs : ℕ → ℝ := fun t => Om t / z σ β R t with hcs
  have hcsp : ∀ t, 0 < cs t := fun t => div_pos (hOm t) (z_pos H t)
  set lam : ℕ → ℝ := fun t => β ^ t * cs t ^ (-σ) with hlam
  have hlam_pos : ∀ t, 0 ≤ lam t := fun t =>
    (mul_pos (pow_pos H.β_pos t) (Real.rpow_pos_of_pos (hcsp t) _)).le
  have hlam_succ : ∀ t, R (t + 1) * lam (t + 1) = lam t := by
    intro t
    have he := crra_euler H hOm hgrow t
    simp only [hlam, hcs]
    rw [← he, pow_succ]; ring
  set D : ℕ → ℝ := fun t => F t - Fs t with hD
  have htel : ∀ n, n ≤ T →
      (∑ t ∈ Finset.range n, lam t * (c t - cs t)) = -(R n * lam n * D n) := by
    intro n
    induction n with
    | zero => intro _; simp [hD, hF0]
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega)]
      have hbn := hb n (by omega)
      have hbs' := hbs n
      have e : c n - cs n = R n * D n - D (n + 1) := by
        simp only [hD, hcs]; linarith
      rw [e]
      have e2 : R (n + 1) * lam (n + 1) * D (n + 1) = lam n * D (n + 1) := by
        rw [hlam_succ n]
      rw [e2]
      ring
  have hgap := htel T le_rfl
  have hu : ∀ t ∈ Finset.range T, β ^ t * CrraGeneralSigma.crraUtility σ (c t)
      ≤ β ^ t * CrraGeneralSigma.crraUtility σ (cs t) + lam t * (c t - cs t) := by
    intro t ht
    have h := (CrraGeneralSigma.crra_supergradient_general H.σ_pos H.σ_ne_one (hcsp t)).2 (c t)
      (hc t (Finset.mem_range.mp ht))
    have hbt := pow_pos H.β_pos t
    have := mul_le_mul_of_nonneg_left h hbt.le
    simp only [hlam]
    nlinarith
  have hsum := Finset.sum_le_sum hu
  rw [Finset.sum_add_distrib, hgap] at hsum
  have htail : -(R T * lam T * D T) ≤ lam T * Om T := by
    simp only [hD]
    have hFT := hFn T
    have h1 : -(R T * lam T * (F T - Fs T)) ≤ lam T * (R T * Fs T) := by
      have := mul_nonneg (mul_nonneg (H.R_pos T).le (hlam_pos T)) hFT
      nlinarith
    have h2 : lam T * (R T * Fs T) ≤ lam T * Om T :=
      mul_le_mul_of_nonneg_left (hcap T) (hlam_pos T)
    linarith
  unfold utilC
  simp only [hlam, hcs] at hsum htail ⊢
  linarith

/-- The tail shrinks by the saved fraction each date. -/
theorem crra_tail_succ {σ β k : ℝ} {R Om : ℕ → ℝ} (H : PathHyp σ β R k) (hOm : ∀ t, 0 < Om t)
    (hgrow : ∀ t, Om (t + 1) = sOpt σ β R t * R (t + 1) * Om t) (t : ℕ) :
    β ^ (t + 1) * (Om (t + 1) / z σ β R (t + 1)) ^ (-σ) * Om (t + 1)
      = sOpt σ β R t * (β ^ t * (Om t / z σ β R t) ^ (-σ) * Om t) := by
  have he := crra_euler H hOm hgrow t
  have hg := hgrow t
  rw [pow_succ]
  linear_combination (β ^ t * β * (Om (t + 1) / z σ β R (t + 1)) ^ (-σ)) * hg
    + (sOpt σ β R t * β ^ t * Om t) * he

/-- **The tail term vanishes (PROVED):** it is at most its date-0 value
times `r^T`, with `r = k^{1/σ} < 1`. -/
theorem crra_tail_le {σ β k : ℝ} {R Om : ℕ → ℝ} (H : PathHyp σ β R k) (hOm : ∀ t, 0 < Om t)
    (hgrow : ∀ t, Om (t + 1) = sOpt σ β R t * R (t + 1) * Om t) (T : ℕ) :
    β ^ T * (Om T / z σ β R T) ^ (-σ) * Om T
      ≤ (Om 0 / z σ β R 0) ^ (-σ) * Om 0 * (k ^ (1 / σ)) ^ T := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [crra_tail_succ H hOm hgrow n, pow_succ]
    have hτ : 0 ≤ β ^ n * (Om n / z σ β R n) ^ (-σ) * Om n :=
      (mul_pos (mul_pos (pow_pos H.β_pos n)
        (Real.rpow_pos_of_pos (div_pos (hOm n) (z_pos H n)) _)) (hOm n)).le
    have hs0 : 0 ≤ sOpt σ β R n := by
      unfold sOpt
      exact div_nonneg (mul_nonneg (rho_pos H n).le (z_pos H _).le) (z_pos H n).le
    have hs := sOpt_le_r H n
    have hr0 : 0 ≤ k ^ (1 / σ) := Real.rpow_nonneg (k_pos H).le _
    calc sOpt σ β R n * (β ^ n * (Om n / z σ β R n) ^ (-σ) * Om n)
        ≤ k ^ (1 / σ) * (β ^ n * (Om n / z σ β R n) ^ (-σ) * Om n) :=
          mul_le_mul_of_nonneg_right hs hτ
      _ ≤ k ^ (1 / σ) * ((Om 0 / z σ β R 0) ^ (-σ) * Om 0 * (k ^ (1 / σ)) ^ n) :=
          mul_le_mul_of_nonneg_left ih hr0
      _ = _ := by ring

theorem crra_tail_tendsto {σ β k : ℝ} {R Om : ℕ → ℝ} (H : PathHyp σ β R k)
    (hOm : ∀ t, 0 < Om t) (hgrow : ∀ t, Om (t + 1) = sOpt σ β R t * R (t + 1) * Om t) :
    Tendsto (fun T => β ^ T * (Om T / z σ β R T) ^ (-σ) * Om T) atTop (𝓝 0) := by
  have hr0 : 0 ≤ k ^ (1 / σ) := Real.rpow_nonneg (k_pos H).le _
  have hlim : Tendsto (fun T => (Om 0 / z σ β R 0) ^ (-σ) * Om 0 * (k ^ (1 / σ)) ^ T)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 (r_lt_one H)).const_mul
      ((Om 0 / z σ β R 0) ^ (-σ) * Om 0)
  refine squeeze_zero (fun T => ?_) (fun T => crra_tail_le H hOm hgrow T) hlim
  exact (mul_pos (mul_pos (pow_pos H.β_pos T)
    (Real.rpow_pos_of_pos (div_pos (hOm T) (z_pos H T)) _)) (hOm T)).le

/-! ## Whole-plan optimality for each household on the path -/

/-- Household `j`'s tail term. -/
noncomputable def tailJ (E : Econ I κ J) (L : ℕ → ℝ) (j : I) (T : ℕ) : ℝ :=
  E.P.β j ^ T * cjL E L j T ^ (-E.σ j) * (thL E L j T * OmL E L T)

section PlanProps

variable {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar) {L : ℕ → ℝ}
  (hEq : IsOneEq E L m M) (hh : ∀ t, 0 ≤ hI E L t ∧ 1 + hI E L t ≤ gmax E)
  (hB : ∀ t, ρlo / (1 + ρlo) ≤ BtL E L t ∧ BtL E L t ≤ E.shi)
include H hEq hh

omit [Nonempty I] hh in
theorem cjL_eq (j : I) (t : ℕ) :
    cjL E L j t = thL E L j t * OmL E L t / z (E.σ j) (E.P.β j) (RL (capI E) L) t := by
  have Hj : PathHyp (E.σ j) (E.P.β j) (RL (capI E) L) k := pathHyp_of H.r hEq.2.1 j
  unfold cjL phiL sL
  rw [sOpt_eq Hj]
  ring

theorem OmjL_pos (j : I) (t : ℕ) : 0 < thL E L j t * OmL E L t := by
  refine mul_pos (thL_pos H hEq hh j t) ?_
  unfold OmL
  exact mul_pos (mul_pos (aL_pos H hEq t) (fL_pos H hEq t)) (by linarith [(hh t).1])

include hB in
/-- **Every household's plan beats every feasible plan (PROVED)**, over
any horizon `T`, up to the tail `tailJ`, which tends to zero. -/
theorem household_plan_optimal (j : I) (T : ℕ) (c F : ℕ → ℝ) (hF0 : F 0 = FjL E L j 0)
    (hFn : ∀ t, 0 ≤ F t) (hc : ∀ t, t < T → 0 < c t)
    (hb : ∀ t, t < T → c t + F (t + 1) = RL1 E L t * F t + E.ℓ j * WwL E L t) :
    utilC (E.σ j) (E.P.β j) c T ≤ utilC (E.σ j) (E.P.β j) (cjL E L j) T + tailJ E L j T := by
  have Hj : PathHyp (E.σ j) (E.P.β j) (RL (capI E) L) k := pathHyp_of H.r hEq.2.1 j
  have hce : cjL E L j = fun t => thL E L j t * OmL E L t / z (E.σ j) (E.P.β j) (RL (capI E) L) t :=
    funext fun t => cjL_eq H hEq j t
  have hgrow : ∀ t, thL E L j (t + 1) * OmL E L (t + 1)
      = sOpt (E.σ j) (E.P.β j) (RL (capI E) L) t * RL (capI E) L (t + 1)
        * (thL E L j t * OmL E L t) := fun t => Omj_succ H hEq hh hB j t
  have hbs : ∀ t, thL E L j t * OmL E L t / z (E.σ j) (E.P.β j) (RL (capI E) L) t
      + FjL E L j (t + 1) = RL (capI E) L t * FjL E L j t + E.ℓ j * WwL E L t := fun t => by
    rw [← cjL_eq H hEq j t]; exact budgetL H hEq hh hB j t
  have hcap : ∀ t, RL (capI E) L t * FjL E L j t ≤ thL E L j t * OmL E L t := fun t => by
    have := RFjL H hEq j t
    have := mul_nonneg (H.ℓ_nonneg j) (HhL_nonneg H hEq hh t)
    show RL1 E L t * FjL E L j t ≤ _
    linarith
  have := crra_plan_optimal Hj (OmjL_pos H hEq hh j) hgrow hbs hcap T hF0 hFn hc hb
  rw [hce]
  unfold tailJ
  rw [cjL_eq H hEq j T]
  exact this

include hB in
theorem tailJ_tendsto (j : I) : Tendsto (tailJ E L j) atTop (𝓝 0) := by
  have Hj : PathHyp (E.σ j) (E.P.β j) (RL (capI E) L) k := pathHyp_of H.r hEq.2.1 j
  have h := crra_tail_tendsto Hj (OmjL_pos H hEq hh j) (fun t => Omj_succ H hEq hh hB j t)
  refine h.congr fun T => ?_
  unfold tailJ
  rw [cjL_eq H hEq j T]

end PlanProps

/-! ## The headline -/

/-- Everything the economy delivers on an equilibrium path. -/
def OneProps (E : Econ I κ J) (L : ℕ → ℝ) : Prop :=
  (∀ j, FjL E L j 0 = E.P.x0 j * E.P.K0) ∧
  -- every household's whole plan beats every feasible plan, up to a tail that vanishes
  (∀ j, Tendsto (tailJ E L j) atTop (𝓝 0) ∧
    ∀ T (c F : ℕ → ℝ), F 0 = FjL E L j 0 → (∀ t, 0 ≤ F t) → (∀ t, t < T → 0 < c t) →
      (∀ t, t < T → c t + F (t + 1) = RL1 E L t * F t + E.ℓ j * WwL E L t) →
      utilC (E.σ j) (E.P.β j) c T ≤ utilC (E.σ j) (E.P.β j) (cjL E L j) T + tailJ E L j T) ∧
  ∀ t,
    0 < L t ∧
    -- claims clear
    ∑ j, FjL E L j t = L t ∧
    -- every budget
    (∀ j, cjL E L j t + FjL E L j (t + 1) = RL1 E L t * FjL E L j t + E.ℓ j * WwL E L t) ∧
    -- each household's wealth grows at its saved fraction times the return
    (∀ j, thL E L j (t + 1) * OmL E L (t + 1)
      = phiL E L j t * RL1 E L (t + 1) * (thL E L j t * OmL E L t)) ∧
    -- human wealth is the value of net wages, and is nonnegative
    (HhL E L (t + 1) = RL1 E L (t + 1) * (HhL E L t - WwL E L t) ∧ 0 ≤ HhL E L t) ∧
    -- consumption and new capital use up the resources left to households
    ((∑ j, cjL E L j t) + L (t + 1) = fL E L t) ∧
    -- every household's saved fraction is its CRRA optimum at every date
    (∀ j W, 0 < W →
      IsGreatest (obj (E.σ j) (E.P.β j) (RL (capI E) L (t + 1)) one1 one1
          (hom (E.σ j) (Acoef (E.σ j) (E.P.β j) (RL (capI E) L) (t + 1))) W '' Ioo 0 1)
        (hom (E.σ j) (Acoef (E.σ j) (E.P.β j) (RL (capI E) L) t) W) ∧
      obj (E.σ j) (E.P.β j) (RL (capI E) L (t + 1)) one1 one1
          (hom (E.σ j) (Acoef (E.σ j) (E.P.β j) (RL (capI E) L) (t + 1))) W (phiL E L j t)
        = hom (E.σ j) (Acoef (E.σ j) (E.P.β j) (RL (capI E) L) t) W) ∧
    -- no borrowing with one curvature, labour with the most patient, and the start condition
    ((∀ i j, E.σ i = E.σ j) → CompleteLoopHouseholds.PatientLabour E.P E.ℓ →
      (∀ j, 0 < E.ℓ j → E.ℓ j * (1 - 1 / gmax E) ≤ E.P.x0 j) → ∀ j, 0 ≤ FjL E L j t)

/-- The properties hold on every equilibrium path with the bounds `one_chain_exists` gives. -/
theorem oneProps_of {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar)
    {L : ℕ → ℝ} (hEq : IsOneEq E L m M) (hh : ∀ t, 0 ≤ hI E L t ∧ 1 + hI E L t ≤ gmax E)
    (hB : ∀ t, ρlo / (1 + ρlo) ≤ BtL E L t ∧ BtL E L t ≤ E.shi) : OneProps E L := by
  refine ⟨fun j => FjL_zero H hEq hh j,
    fun j => ⟨tailJ_tendsto H hEq hh hB j, fun T c F hF0 hFn hc hb =>
      household_plan_optimal H hEq hh hB j T c F hF0 hFn hc hb⟩,
    fun t => ⟨Lp H hEq t, claimsL H hEq hh t,
    fun j => budgetL H hEq hh hB j t, fun j => Omj_succ H hEq hh hB j t,
    ⟨HhL_succ H hEq t, HhL_nonneg H hEq hh t⟩, goodsL H hEq hh hB t, fun j W hW => ?_,
    fun hσ hPL hst j => no_borrowing H hEq hh hσ hPL hst j t⟩⟩
  obtain ⟨hG, -, -, hval⟩ := dated_crra_bellman (pathHyp_of H.r hEq.2.1 j) t hW
  exact ⟨hG, hval⟩

/-- **CRRA owners and saving workers on one path (PROVED).** -/
theorem one_chain_closes {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar) :
    ∃ L : ℕ → ℝ, IsOneEq E L m M ∧ OneProps E L := by
  obtain ⟨L, hEq, hh, hB⟩ := one_chain_exists H
  exact ⟨L, hEq, oneProps_of H hEq hh hB⟩

/-! ## The milestone chain on rationed output -/

open InstitutionalAccessControl EndogenousLoopGaps EndogenousLoopKappa CompleteLoopCore
  CompleteLoopRationed CompleteLoopJoins CompleteLoopSavingWorkers

/-- The milestone chain at date `t` on the path `L`. -/
def OneChainAt [DecidableEq J] (E : Econ I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (L : ℕ → ℝ) (t : ℕ) : Prop :=
  -- Events, Evidence, Recognition
  instPath x0 d (t + 1) = successorState (instPath x0 d t)
    (maintenanceAction (instPath x0 d t)) (d t) ∧
  KEvidence (instPath x0 d t) ∧
  ((instPath x0 d t).spec = x0.spec ∧
    InteroperableUnder (instPath x0 d t).standard (instPath x0 d t).spec
      (instPath x0 d t).financingSpec) ∧
  -- Contracts: the levy escrowed by ownership share
  (∑ j, FjL E L j t / L t * (lamI u x0 d t * outR E.P (L t)) = lamI u x0 d t * outR E.P (L t)) ∧
  -- Financing
  (lamI u x0 d t * outR E.P (L t)
    = u * outR E.P (L t) * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧
  -- Production: compute clears at the market price, is paid its share, and earns its rent
  (ClearsAt E.P (L t) (clearPC E.P (L t)).1 (clearPC E.P (L t)).2 ∧
    (clearPC E.P (L t)).1 * (clearPC E.P (L t)).2 = E.P.γ * outR E.P (L t) ∧
    0 ≤ rent E.P (L t) ∧ (0 < rent E.P (L t) ↔ ¬ computeAt E.P (L t) ≤ capTot E.P)) ∧
  -- Household income: positive net wages
  0 < WwL E L t ∧
  -- the institution
  (InstitutionalViability (instPath x0 d t) ∧
    instPath x0 d t ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
  -- Settlement: goods balance with the levy and compute at the market price
  ((∑ j, cjL E L j t) + L (t + 1) + lamI u x0 d t * outR E.P (L t)
      + (clearPC E.P (L t)).1 * (clearPC E.P (L t)).2
    = outR E.P (L t) + (1 - E.P.δ) * L t)

omit [Nonempty I] in
/-- The chain follows from the economy's properties on any equilibrium path. -/
theorem chain_of_props [DecidableEq J] {E : Econ I κ J} {m M ρlo k lbar : ℝ}
    (H : OHyp E m M ρlo k lbar) {u : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (hY : E.Y = outR E.P) (hlam : E.lam = lamI u x0 d) (hx0 : InstitutionalViability x0)
    {L : ℕ → ℝ} (hP : OneProps E L) (t : ℕ) : OneChainAt E u x0 d L t := by
  obtain ⟨-, -, hall⟩ := hP
  obtain ⟨hK, hclear, -, -, -, hgoods, -, -⟩ := hall t
  have hαγ : E.P.α + E.P.γ < 1 := by linarith [H.levy, lbar_nonneg H]
  obtain ⟨hc, -, -, hnn, hrent⟩ := clearing_at H.r.base.reg hK
  have hviab := instPath_viable x0 hx0 d t
  refine ⟨rfl, hviab.1, ⟨CompleteLoopChain.spec_instPath x0 d t, hviab.2.1.2.2.2.2.1⟩, ?_, ?_,
    ⟨hc, compute_share H.r.base.reg hαγ hK, hnn, hrent⟩, ?_,
    ⟨hviab, viable_subset_kernel hviab⟩, ?_⟩
  · rw [← Finset.sum_mul, ← Finset.sum_div, hclear, div_self hK.ne', one_mul]
  · unfold lamI
    show u * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ) * _ = _
    ring
  · unfold WwL fL fR capI
    rw [hY]
    have := mul_pos (by linarith [gap_pos H t] : 0 < 1 - E.P.γ - E.lam t - E.P.α)
      (outR_pos H.r.base.reg hK)
    nlinarith
  · rw [compute_share H.r.base.reg hαγ hK, hgoods]
    unfold fL fR
    rw [hY, hlam]
    ring

/-- **The milestone chain with CRRA owners and saving workers (PROVED).** -/
theorem one_chain_milestone [DecidableEq J] {E : Econ I κ J} {m M ρlo k lbar : ℝ}
    (H : OHyp E m M ρlo k lbar) {u : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (hY : E.Y = outR E.P) (hlam : E.lam = lamI u x0 d) (hx0 : InstitutionalViability x0) :
    ∃ L : ℕ → ℝ, IsOneEq E L m M ∧ OneProps E L ∧ ∀ t, OneChainAt E u x0 d L t := by
  obtain ⟨L, hEq, hP⟩ := one_chain_closes H
  exact ⟨L, hEq, hP, chain_of_props H hY hlam hx0 hP⟩

/-! ## Strictly positive claims -/

/-- A household with labour that starts with claims above `ℓ_j (1 - 1/gmax)`
holds strictly positive claims at every date. -/
theorem claims_pos {E : Econ I κ J} {m M ρlo k lbar : ℝ} (H : OHyp E m M ρlo k lbar)
    {L : ℕ → ℝ} (hEq : IsOneEq E L m M) (hh : ∀ t, 0 ≤ hI E L t ∧ 1 + hI E L t ≤ gmax E)
    (hσ : ∀ i j, E.σ i = E.σ j) (hPL : CompleteLoopHouseholds.PatientLabour E.P E.ℓ)
    (j : I) (hpos : 0 < E.ℓ j) (hst : E.ℓ j * (1 - 1 / gmax E) < E.P.x0 j) (t : ℕ) :
    0 < FjL E L j t := by
  have hphi : ∀ t i, phiL E L i t ≤ phiL E L j t := fun t i => by
    have Hi := pathHyp_of H.r hEq.2.1 i
    have Hj := pathHyp_of H.r hEq.2.1 j
    unfold phiL sL
    rw [hσ i j] at Hi ⊢
    exact sOpt_mono Hi Hj (hPL j hpos i) t
  have hmono := thL_mono H hEq hh j hphi t
  have hsum : ∑ i, th0L E L i = 1 := by
    have := (hh 0).1
    unfold th0L
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, H.r.base.reg.x0_sum, H.ℓ_sum]
    field_simp [show 1 + hI E L 0 ≠ 0 by linarith]
  have h0 : thL E L j 0 = th0L E L j := by simp [thL, prL, MnL, hsum]
  obtain ⟨hh0, hhg⟩ := hh t
  have hg1 : 1 ≤ gmax E := le_trans (by linarith) hhg
  have hgpos : 0 < gmax E := by linarith
  set c0 := E.ℓ j * (1 - 1 / gmax E) with hc0d
  have h1g : 0 ≤ 1 - 1 / gmax E := by rw [sub_nonneg, div_le_one hgpos]; exact hg1
  have h1g' : 1 - 1 / gmax E ≤ 1 := by
    have : 0 ≤ 1 / gmax E := by positivity
    linarith
  have hc0 : c0 < th0L E L j := by
    have hz := (hh 0).1
    unfold th0L
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h1g' (mul_nonneg hpos.le hz)]
  have hstep : E.ℓ j * hI E L t ≤ c0 * (1 + hI E L t) := by
    have : hI E L t ≤ (1 - 1 / gmax E) * (1 + hI E L t) := by
      rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
      have : (1 + hI E L t) / gmax E ≤ 1 := by rw [div_le_one hgpos]; exact hhg
      linarith
    rw [hc0d]; nlinarith [mul_le_mul_of_nonneg_left this hpos.le]
  have hlt : c0 * (1 + hI E L t) < thL E L j t * (1 + hI E L t) :=
    mul_lt_mul_of_pos_right (lt_of_lt_of_le hc0 (h0 ▸ hmono)) (by linarith)
  unfold FjL OmL HhL
  refine div_pos ?_ (RL1_pos H hEq t)
  have haf := mul_pos (aL_pos H hEq t) (fL_pos H hEq t)
  nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_lt hstep hlt) haf]

/-! ## Witness -/

/-- The witness economy's primitives: `witY` with patience `1/8, 1/4`,
starting claims `1/4, 3/4` and depreciation `1/2`. -/
noncomputable def witW : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { witY with β := ![1 / 8, 1 / 4], x0 := ![1 / 4, 3 / 4], δ := 1 / 2 }

theorem witW_regular : Regular witW :=
  { witY_regular with
    β_pos := fun i => by fin_cases i <;> norm_num [witW]
    x0_pos := fun i => by fin_cases i <;> norm_num [witW]
    x0_sum := by norm_num [witW, Fin.sum_univ_two]
    δ_le_one := by norm_num [witW] }

/-- **The witness economy**: curvature 2 for both households, all labour
with the patient household, rationed output, and the levy of the
canonical institution at rate `1/3200` along the disturbance path `d`. -/
noncomputable def witE (d : ℕ → Disturbance) : Econ (Fin 2) (Fin 1) (Fin 1) where
  P := witW
  σ := fun _ => 2
  ℓ := ![0, 1]
  Y := outR witW
  lam := lamI uW canonicalInstitutionalState d
  shi := 1 / 2

theorem witW_outR256 : outR witW 256 = 512 := by
  have h : resR witY 256 = (1 - witY.δ) * 256 + witY.α * outR witY 256 := rfl
  rw [witY_resR256, show witY.δ = 1 from rfl, show witY.α = 1 / 2 from rfl] at h
  show outR witY 256 = 512
  linarith

theorem witW_outRm : outR witW (1 / 262144) = 1 / 256 := by
  show outR witY (1 / 262144) = 1 / 256
  unfold outR capY
  rw [witY_out (by norm_num), witY_bse (by norm_num), witY_capTot,
    show (1 / 262144 : ℝ) ^ (2 / 3 : ℝ) = 1 / 4096 by
      rw [show (1 / 262144 : ℝ) = (1 / 64) ^ (3 : ℕ) by norm_num,
        CompleteLoopProduction.cube_rpow (by norm_num)]; norm_num,
    show (1 / 262144 : ℝ) ^ (1 / 2 : ℝ) = 1 / 512 by
      rw [show (1 / 262144 : ℝ) = (1 / 512) ^ (2 : ℕ) by norm_num,
        CompleteLoopProduction.cube_rpow (by norm_num)]; norm_num,
    min_eq_left (by norm_num)]
  norm_num

theorem witE_capI (d : ℕ → Disturbance) : capI (witE d) = resR witW :=
  funext fun K => by unfold capI resR; simp only [witE]; ring

theorem witW_outR_mono {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') : outR witW K ≤ outR witW K' := by
  unfold outR
  refine min_le_min (outY_mono witW_regular hK hKK) ?_
  unfold capY
  exact mul_le_mul_of_nonneg_right (bse_mono witW_regular hK hKK)
    (Real.rpow_nonneg (capTot_pos witW_regular).le _)

theorem witE_ohyp {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    OHyp (witE d) (1 / 262144) 256 (1 / 65) (1 / 6) (1 / 8) := by
  have hl : (witE d).lam = fun _ => 1 / 8 := witY_lamI hd
  have hP := witW_regular
  have hαγ : witW.α + witW.γ < 1 := by norm_num [witW, witY]
  obtain ⟨hpos, hmono, hcont, hanti⟩ := resR_props hP hαγ
  have hM : retG (resR witW) 256 = 3 / 2 := by
    unfold retG resR; rw [witW_outR256]; norm_num [witW, witY]
  have hm : retG (resR witW) (1 / 262144) = 1025 / 2 := by
    unfold retG resR; rw [witW_outRm]; norm_num [witW, witY]
  have hβ : ∀ i : Fin 2, 1 / 8 ≤ witW.β i ∧ witW.β i ≤ 1 / 4 := fun i => by
    fin_cases i <;> norm_num [witW]
  have hamin : amin (witE d) = 2 / 3 := by norm_num [amin, witE, witW, witY]
  have hgmax : gmax (witE d) = 3 := by rw [gmax, hamin]; norm_num [witE]
  have hR : RHyp (witE d).P (capI (witE d)) (witE d).σ (1 / 262144) 256 (1 / 65) (1 / 6) := by
    rw [witE_capI]
    refine ⟨⟨hP, hpos, hmono, hcont, hanti, fun _ => by norm_num [witE],
      fun _ => by norm_num [witE], by norm_num, by norm_num [witE, witW, witY],
      by norm_num [witE, witW, witY], by norm_num, fun i R h1 _ => ?_, fun i R h1 h2 => ?_⟩,
      by norm_num, fun i R h1 _ => ?_⟩
    · rw [hM] at h1
      show witW.β i * R ^ (1 - (2 : ℝ)) < 1
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
        div_lt_one (by linarith)]
      linarith [(hβ i).2]
    · rw [hM] at h1
      rw [hm] at h2
      have hRp : 0 < R := by linarith
      unfold rhoR
      show (1 / 65 : ℝ) ≤ (witW.β i * R ^ (1 - (2 : ℝ))) ^ (1 / (2 : ℝ))
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      have h3 : (1 / 4225 : ℝ) ≤ witW.β i * R⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hRp]; nlinarith [(hβ i).1]
      calc (1 / 65 : ℝ) = (1 / 4225) ^ (1 / (2 : ℝ)) := by
            rw [show (1 / 4225 : ℝ) = (1 / 65) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) h3 (by norm_num)
    · rw [hM] at h1
      show witW.β i * R ^ (1 - (2 : ℝ)) ≤ 1 / 6
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
        div_le_iff₀ (by linarith)]
      nlinarith [(hβ i).2]
  refine ⟨hR, fun hK => outR_pos hP hK, fun hK hKK => witW_outR_mono hK hKK,
    (outY_contOn hP).inf capY_contOn, by norm_num [witE, witW, witY],
    fun j => by fin_cases j <;> norm_num [witE], by simp [witE, Fin.sum_univ_two],
    fun t => by rw [hl]; norm_num, fun t => by rw [hl], by norm_num [witE, witW, witY],
    fun i => ?_, ?_, ?_, ?_⟩
  · show (1 / 6 : ℝ) ^ (1 / (2 : ℝ)) ≤ 1 / 2
    calc (1 / 6 : ℝ) ^ (1 / (2 : ℝ)) ≤ (1 / 4) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 2 := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  · norm_num [witE]
  · show (1 / 2 : ℝ) * ((1 - witW.γ) * outR witW 256 + (1 - witW.δ) * 256) ≤ 256
    rw [witW_outR256]; norm_num [witW, witY]
  · rw [hgmax]
    show (1 / 262144 : ℝ) ≤ 1 / 65 / (1 + 1 / 65) / 3 * ((1 - witW.γ - 1 / 8) * outR witW (1 / 262144)
      + (1 - witW.δ) * (1 / 262144))
    rw [witW_outRm]; norm_num [witW, witY]

/-- **Witness.** On `witE` with any disturbance path without a cost surge:
an infinite-horizon equilibrium where every property and the whole
milestone chain hold at every date, households share curvature 2,
labour sits with the patient household, and that worker holds strictly
positive claims at every date. -/
theorem one_chain_witness {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    -- the levy share stays at `1/8`, within the bound, at every date
    (∀ t, lamI uW canonicalInstitutionalState d t = 1 / 8) ∧
    -- the household with all the labour meets the start condition
    (witE d).ℓ 1 * (1 - 1 / gmax (witE d)) < (witE d).P.x0 1 ∧
    -- `one_chain_milestone` at this economy
    (∃ L : ℕ → ℝ, IsOneEq (witE d) L (1 / 262144) 256 ∧ OneProps (witE d) L ∧
      ∀ t, OneChainAt (witE d) uW canonicalInstitutionalState d L t) ∧
    -- and an equilibrium where that worker holds strictly positive claims at every date
    ∃ L : ℕ → ℝ, IsOneEq (witE d) L (1 / 262144) 256 ∧ OneProps (witE d) L ∧
      (∀ t, OneChainAt (witE d) uW canonicalInstitutionalState d L t) ∧
      ∀ t, 0 < FjL (witE d) L 1 t := by
  have H := witE_ohyp hd
  obtain ⟨L, hEq, hh, hB⟩ := one_chain_exists H
  have hP : OneProps (witE d) L := oneProps_of H hEq hh hB
  have hPL : CompleteLoopHouseholds.PatientLabour (witE d).P (witE d).ℓ := by
    intro j hj i
    fin_cases j
    · simp [witE] at hj
    · fin_cases i <;> norm_num [witE, witW]
  have hgmax : gmax (witE d) = 3 := by
    rw [gmax, show amin (witE d) = 2 / 3 by norm_num [amin, witE, witW, witY]]; norm_num [witE]
  have hst : (witE d).ℓ 1 * (1 - 1 / gmax (witE d)) < (witE d).P.x0 1 := by
    rw [hgmax]; norm_num [witE, witW]
  refine ⟨fun t => congrFun (witY_lamI hd) t, hst,
    one_chain_milestone H rfl rfl canonical_institutional_viability,
    L, hEq, hP, chain_of_props H rfl rfl canonical_institutional_viability hP, fun t => ?_⟩
  exact claims_pos H hEq hh (fun _ _ => rfl) hPL 1 (by norm_num [witE]) hst t

/-! ## A witness with saved fractions above capital's share -/

/-- More patient households: patience `1/2` and `3/5`. -/
noncomputable def witP : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { witY with β := ![1 / 2, 3 / 5], x0 := ![1 / 4, 3 / 4], δ := 1 / 2 }

theorem witP_regular : Regular witP :=
  { witY_regular with
    β_pos := fun i => by fin_cases i <;> norm_num [witP]
    x0_pos := fun i => by fin_cases i <;> norm_num [witP]
    x0_sum := by norm_num [witP, Fin.sum_univ_two]
    δ_le_one := by norm_num [witP] }

/-- The patient witness economy, with the cap `shi = 9/10`. -/
noncomputable def witQ (d : ℕ → Disturbance) : Econ (Fin 2) (Fin 1) (Fin 1) where
  P := witP
  σ := fun _ => 2
  ℓ := ![0, 1]
  Y := outR witP
  lam := lamI uW canonicalInstitutionalState d
  shi := 9 / 10

theorem witP_outRM : outR witP 4096 = 2048 := by
  show outR witY 4096 = 2048
  unfold outR capY
  rw [witY_out (by norm_num), witY_bse (by norm_num), witY_capTot,
    show (4096 : ℝ) ^ (2 / 3 : ℝ) = 256 by
      rw [show (4096 : ℝ) = 16 ^ (3 : ℕ) by norm_num,
        CompleteLoopProduction.cube_rpow (by norm_num)]; norm_num,
    show (4096 : ℝ) ^ (1 / 2 : ℝ) = 64 by
      rw [show (4096 : ℝ) = 64 ^ (2 : ℕ) by norm_num,
        CompleteLoopProduction.cube_rpow (by norm_num)]; norm_num,
    min_eq_right (by norm_num)]
  norm_num

theorem witP_outRm : outR witP (1 / 262144) = 1 / 256 := witW_outRm

theorem witQ_capI (d : ℕ → Disturbance) : capI (witQ d) = resR witP :=
  funext fun K => by unfold capI resR; simp only [witQ]; ring

theorem witP_outR_mono {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') : outR witP K ≤ outR witP K' := by
  unfold outR
  refine min_le_min (outY_mono witP_regular hK hKK) ?_
  unfold capY
  exact mul_le_mul_of_nonneg_right (bse_mono witP_regular hK hKK)
    (Real.rpow_nonneg (capTot_pos witP_regular).le _)

theorem witQ_amin (d : ℕ → Disturbance) : amin (witQ d) = 2 / 3 := by
  norm_num [amin, witQ, witP, witY]

theorem witQ_retM : retG (resR witP) 4096 = 3 / 4 := by
  unfold retG resR; rw [witP_outRM]; norm_num [witP, witY]

theorem witQ_ohyp {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    OHyp (witQ d) (1 / 262144) 4096 (1 / 33) (4 / 5) (1 / 8) := by
  have hl : (witQ d).lam = fun _ => 1 / 8 := witY_lamI hd
  have hP := witP_regular
  have hαγ : witP.α + witP.γ < 1 := by norm_num [witP, witY]
  obtain ⟨hpos, hmono, hcont, hanti⟩ := resR_props hP hαγ
  have hM := witQ_retM
  have hm : retG (resR witP) (1 / 262144) = 1025 / 2 := by
    unfold retG resR; rw [witP_outRm]; norm_num [witP, witY]
  have hβ : ∀ i : Fin 2, 1 / 2 ≤ witP.β i ∧ witP.β i ≤ 3 / 5 := fun i => by
    fin_cases i <;> norm_num [witP]
  have hgmax : gmax (witQ d) = 15 := by rw [gmax, witQ_amin]; norm_num [witQ]
  have hR : RHyp (witQ d).P (capI (witQ d)) (witQ d).σ (1 / 262144) 4096 (1 / 33) (4 / 5) := by
    rw [witQ_capI]
    refine ⟨⟨hP, hpos, hmono, hcont, hanti, fun _ => by norm_num [witQ],
      fun _ => by norm_num [witQ], by norm_num, by norm_num [witQ, witP, witY],
      by norm_num [witQ, witP, witY], by norm_num, fun i R h1 _ => ?_, fun i R h1 h2 => ?_⟩,
      by norm_num, fun i R h1 _ => ?_⟩
    · rw [hM] at h1
      show witP.β i * R ^ (1 - (2 : ℝ)) < 1
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
        div_lt_one (by linarith)]
      linarith [(hβ i).2]
    · rw [hM] at h1
      rw [hm] at h2
      have hRp : 0 < R := by linarith
      unfold rhoR
      show (1 / 33 : ℝ) ≤ (witP.β i * R ^ (1 - (2 : ℝ))) ^ (1 / (2 : ℝ))
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      have h3 : (1 / 1089 : ℝ) ≤ witP.β i * R⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hRp]; nlinarith [(hβ i).1]
      calc (1 / 33 : ℝ) = (1 / 1089) ^ (1 / (2 : ℝ)) := by
            rw [show (1 / 1089 : ℝ) = (1 / 33) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) h3 (by norm_num)
    · rw [hM] at h1
      show witP.β i * R ^ (1 - (2 : ℝ)) ≤ 4 / 5
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
        div_le_iff₀ (by linarith)]
      nlinarith [(hβ i).2]
  refine ⟨hR, fun hK => outR_pos hP hK, fun hK hKK => witP_outR_mono hK hKK,
    (outY_contOn hP).inf capY_contOn, by norm_num [witQ, witP, witY],
    fun j => by fin_cases j <;> norm_num [witQ], by simp [witQ, Fin.sum_univ_two],
    fun t => by rw [hl]; norm_num, fun t => by rw [hl], by norm_num [witQ, witP, witY],
    fun i => ?_, ?_, ?_, ?_⟩
  · show (4 / 5 : ℝ) ^ (1 / (2 : ℝ)) ≤ 9 / 10
    calc (4 / 5 : ℝ) ^ (1 / (2 : ℝ)) ≤ (81 / 100) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 9 / 10 := by
          rw [show (81 / 100 : ℝ) = (9 / 10) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
  · norm_num [witQ]
  · show (9 / 10 : ℝ) * ((1 - witP.γ) * outR witP 4096 + (1 - witP.δ) * 4096) ≤ 4096
    rw [witP_outRM]; norm_num [witP, witY]
  · rw [hgmax]
    show (1 / 262144 : ℝ) ≤ 1 / 33 / (1 + 1 / 33) / 15 * ((1 - witP.γ - 1 / 8) * outR witP (1 / 262144)
      + (1 - witP.δ) * (1 / 262144))
    rw [witP_outRm]; norm_num [witP, witY]

/-- **The old cap below capital's share is impossible here.** Any bound
`k'` on `β R^{1-σ}` at the top of the capital range has `k'^{1/2}` above
capital's share `2/3`, so no `shi` with `k'^{1/σ} ≤ shi < amin` exists. -/
theorem witQ_beyond_capital_share (d : ℕ → Disturbance) (k' : ℝ)
    (hk : witP.β 1 * retG (capI (witQ d)) 4096 ^ (1 - (2 : ℝ)) ≤ k') :
    amin (witQ d) < k' ^ (1 / (2 : ℝ)) := by
  rw [witQ_capI, witQ_retM, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one] at hk
  have hk' : (4 / 5 : ℝ) ≤ k' := by norm_num [witP] at hk; linarith
  rw [witQ_amin]
  calc (2 / 3 : ℝ) < (4 / 5) ^ (1 / (2 : ℝ)) := by
        rw [show (2 / 3 : ℝ) = (4 / 9) ^ (1 / (2 : ℝ)) by
          rw [show (4 / 9 : ℝ) = (2 / 3) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num]
        exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) hk' (by norm_num)

/-- **Witness with patience above capital's share (PROVED).** Patience
`1/2` and `3/5`, curvature 2, depreciation `1/2`, the cap `shi = 9/10`
above capital's share `2/3`, all labour with the more patient household,
and no cost surge. The conditions hold, the old cap below capital's share
cannot, and `one_chain_milestone` applies. -/
theorem patient_witness {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    amin (witQ d) < (witQ d).shi ∧
    (∀ k', witP.β 1 * retG (capI (witQ d)) 4096 ^ (1 - (2 : ℝ)) ≤ k' →
      amin (witQ d) < k' ^ (1 / (2 : ℝ))) ∧
    ∃ L : ℕ → ℝ, IsOneEq (witQ d) L (1 / 262144) 4096 ∧ OneProps (witQ d) L ∧
      ∀ t, OneChainAt (witQ d) uW canonicalInstitutionalState d L t := by
  refine ⟨by rw [witQ_amin]; norm_num [witQ], witQ_beyond_capital_share d,
    one_chain_milestone (witQ_ohyp hd) rfl rfl canonical_institutional_viability⟩

end CompleteLoopOneChain

#print axioms CompleteLoopOneChain.one_sub_delta
#print axioms CompleteLoopOneChain.lbar_nonneg
#print axioms CompleteLoopOneChain.gap_pos
#print axioms CompleteLoopOneChain.fR_pos
#print axioms CompleteLoopOneChain.fR_mono
#print axioms CompleteLoopOneChain.fR_le
#print axioms CompleteLoopOneChain.fR_ge
#print axioms CompleteLoopOneChain.one_sub_gamma_pos
#print axioms CompleteLoopOneChain.amin_pos
#print axioms CompleteLoopOneChain.amin_lt_one
#print axioms CompleteLoopOneChain.aR_ge
#print axioms CompleteLoopOneChain.aR_pos
#print axioms CompleteLoopOneChain.aR_lt_one
#print axioms CompleteLoopOneChain.k_pos'
#print axioms CompleteLoopOneChain.shi_pos
#print axioms CompleteLoopOneChain.gmax_ge
#print axioms CompleteLoopOneChain.gmax_ge_one
#print axioms CompleteLoopOneChain.capP_nonneg
#print axioms CompleteLoopOneChain.capP_gmax
#print axioms CompleteLoopOneChain.kP_mem
#print axioms CompleteLoopOneChain.kP_pos
#print axioms CompleteLoopOneChain.sC_nonneg
#print axioms CompleteLoopOneChain.gH_bounds
#print axioms CompleteLoopOneChain.phi_le
#print axioms CompleteLoopOneChain.phi_ge
#print axioms CompleteLoopOneChain.phi_pos
#print axioms CompleteLoopOneChain.gT_bounds
#print axioms CompleteLoopOneChain.th0_pos
#print axioms CompleteLoopOneChain.th0_sum
#print axioms CompleteLoopOneChain.pr_pos
#print axioms CompleteLoopOneChain.Mn_pos
#print axioms CompleteLoopOneChain.th_pos
#print axioms CompleteLoopOneChain.th_sum
#print axioms CompleteLoopOneChain.Bt_bounds
#print axioms CompleteLoopOneChain.rate_bounds
#print axioms CompleteLoopOneChain.Phi_mem
#print axioms CompleteLoopOneChain.fR_contOn
#print axioms CompleteLoopOneChain.aR_contOn
#print axioms CompleteLoopOneChain.sC_contOn
#print axioms CompleteLoopOneChain.gH_contOn
#print axioms CompleteLoopOneChain.gT_contOn
#print axioms CompleteLoopOneChain.phi_contOn
#print axioms CompleteLoopOneChain.pr_contOn
#print axioms CompleteLoopOneChain.th0_contOn
#print axioms CompleteLoopOneChain.Mn_contOn
#print axioms CompleteLoopOneChain.th_contOn
#print axioms CompleteLoopOneChain.Bt_contOn
#print axioms CompleteLoopOneChain.Phi_contOn
#print axioms CompleteLoopOneChain.fixed_point_exists
#print axioms CompleteLoopOneChain.rate_mul_le
#print axioms CompleteLoopOneChain.gT_fix
#print axioms CompleteLoopOneChain.hasSum_of_rec
#print axioms CompleteLoopOneChain.Lm
#print axioms CompleteLoopOneChain.Lpos
#print axioms CompleteLoopOneChain.tendsto_fR
#print axioms CompleteLoopOneChain.tendsto_aR
#print axioms CompleteLoopOneChain.tendsto_sC
#print axioms CompleteLoopOneChain.cI_lower
#print axioms CompleteLoopOneChain.cI_lower_pos
#print axioms CompleteLoopOneChain.G_bounds
#print axioms CompleteLoopOneChain.G_rec
#print axioms CompleteLoopOneChain.hI_hasSum
#print axioms CompleteLoopOneChain.tendsto_gT
#print axioms CompleteLoopOneChain.hI_bounds
#print axioms CompleteLoopOneChain.tendsto_phi
#print axioms CompleteLoopOneChain.phiL_pos
#print axioms CompleteLoopOneChain.tendsto_th0
#print axioms CompleteLoopOneChain.th0L_pos
#print axioms CompleteLoopOneChain.tendsto_pr
#print axioms CompleteLoopOneChain.prL_pos
#print axioms CompleteLoopOneChain.MnL_pos
#print axioms CompleteLoopOneChain.tendsto_Mn
#print axioms CompleteLoopOneChain.tendsto_th
#print axioms CompleteLoopOneChain.tendsto_Bt
#print axioms CompleteLoopOneChain.BtL_bounds
#print axioms CompleteLoopOneChain.limit_is_eq
#print axioms CompleteLoopOneChain.one_chain_exists
#print axioms CompleteLoopOneChain.Lp
#print axioms CompleteLoopOneChain.fL_pos
#print axioms CompleteLoopOneChain.aL_pos
#print axioms CompleteLoopOneChain.RL1_pos
#print axioms CompleteLoopOneChain.capI_eq
#print axioms CompleteLoopOneChain.RL1_mul
#print axioms CompleteLoopOneChain.phiL_pos'
#print axioms CompleteLoopOneChain.phiL_lt
#print axioms CompleteLoopOneChain.cI_bounds
#print axioms CompleteLoopOneChain.rate_eq
#print axioms CompleteLoopOneChain.hI_rec
#print axioms CompleteLoopOneChain.g_rec
#print axioms CompleteLoopOneChain.settle
#print axioms CompleteLoopOneChain.th0L_pos'
#print axioms CompleteLoopOneChain.prL_pos'
#print axioms CompleteLoopOneChain.MnL_pos'
#print axioms CompleteLoopOneChain.thL_pos
#print axioms CompleteLoopOneChain.thL_sum
#print axioms CompleteLoopOneChain.thL_succ
#print axioms CompleteLoopOneChain.OmL_eq
#print axioms CompleteLoopOneChain.OmL_succ
#print axioms CompleteLoopOneChain.Omj_succ
#print axioms CompleteLoopOneChain.HhL_succ
#print axioms CompleteLoopOneChain.HhL_nonneg
#print axioms CompleteLoopOneChain.RFjL
#print axioms CompleteLoopOneChain.budgetL
#print axioms CompleteLoopOneChain.claimsL
#print axioms CompleteLoopOneChain.FjL_zero
#print axioms CompleteLoopOneChain.goodsL
#print axioms CompleteLoopOneChain.BtL_le_phi
#print axioms CompleteLoopOneChain.BtL_pos
#print axioms CompleteLoopOneChain.thL_mono
#print axioms CompleteLoopOneChain.FjL_nonneg_iff
#print axioms CompleteLoopOneChain.sOpt_mono
#print axioms CompleteLoopOneChain.no_borrowing
#print axioms CompleteLoopOneChain.sOpt_const
#print axioms CompleteLoopOneChain.patience_without_curvature_NEGATIVE
#print axioms CompleteLoopOneChain.sOpt_eq
#print axioms CompleteLoopOneChain.sOpt_le_r
#print axioms CompleteLoopOneChain.crra_euler
#print axioms CompleteLoopOneChain.crra_plan_optimal
#print axioms CompleteLoopOneChain.crra_tail_succ
#print axioms CompleteLoopOneChain.crra_tail_le
#print axioms CompleteLoopOneChain.crra_tail_tendsto
#print axioms CompleteLoopOneChain.cjL_eq
#print axioms CompleteLoopOneChain.OmjL_pos
#print axioms CompleteLoopOneChain.household_plan_optimal
#print axioms CompleteLoopOneChain.tailJ_tendsto
#print axioms CompleteLoopOneChain.oneProps_of
#print axioms CompleteLoopOneChain.one_chain_closes
#print axioms CompleteLoopOneChain.chain_of_props
#print axioms CompleteLoopOneChain.one_chain_milestone
#print axioms CompleteLoopOneChain.claims_pos
#print axioms CompleteLoopOneChain.witW_regular
#print axioms CompleteLoopOneChain.witW_outR256
#print axioms CompleteLoopOneChain.witW_outRm
#print axioms CompleteLoopOneChain.witE_capI
#print axioms CompleteLoopOneChain.witW_outR_mono
#print axioms CompleteLoopOneChain.witE_ohyp
#print axioms CompleteLoopOneChain.one_chain_witness
#print axioms CompleteLoopOneChain.witP_regular
#print axioms CompleteLoopOneChain.witP_outRM
#print axioms CompleteLoopOneChain.witP_outRm
#print axioms CompleteLoopOneChain.witQ_capI
#print axioms CompleteLoopOneChain.witP_outR_mono
#print axioms CompleteLoopOneChain.witQ_amin
#print axioms CompleteLoopOneChain.witQ_retM
#print axioms CompleteLoopOneChain.witQ_ohyp
#print axioms CompleteLoopOneChain.witQ_beyond_capital_share
#print axioms CompleteLoopOneChain.patient_witness
