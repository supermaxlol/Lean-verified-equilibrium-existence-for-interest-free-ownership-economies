/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopJoins
import CompleteLoopCRRADated
import FixedPointToolkit

/-!
# CRRA owners in equilibrium on the production core

**Status: PROVED.**

On the production core (`CompleteLoopProduction`) the return
`R_t = res(K_t)/K_t` changes with capital. CRRA owners' saving fractions
depend on future returns (`CompleteLoopCRRADated`), and the returns
depend on the capital their saving builds. This file proves an
equilibrium exists at every finite horizon `T`, by Brouwer's theorem
(Stage 1277's `brouwer_interface`) on the capital path `K_1..K_T`.

Owners have patience `β_i` and curvature `σ_i`, consume all wealth at
date `T`, and at each earlier date choose the saving fraction of Stage
768's one-step problem (`CompleteLoopCRRADated.step_bellman`) given the
date's return. Shares move by saving fractions; new capital is the
owners' saving, bought at book value.

- `crra_production_equilibrium` (**PROVED**): under `CBase` and the band
  condition `m ≤ ρ/(1+ρ) res(m)`, for every horizon `T` some capital path
  in `[m, M]` is an equilibrium: the capital law (saving equals
  investment), share dynamics, every owner's saving fraction optimal at
  every date at the equilibrium returns with terminal value
  `W^{1-σ}/(1-σ)`, and the compute market clearing at every date (B1).
  The output formula uses compute bought at unit cost, which is the
  market's quantity only when capacity has room
  (`CompleteLoopCRRAInfinite.crra_slack`).
- `crra_production_witness`: the production witness `witY` with `σ = 2`
  for both owners, band `[1/64, 512]`.
- `crra_production_fails_without_bot_NEGATIVE`: the same economy with
  `m = 64`. Every other condition holds, and at horizon one no
  equilibrium path stays in `[64, 512]`.

The infinite-horizon limit is taken in `CompleteLoopCRRAInfinite`.
-/

namespace CompleteLoopCRRAProduction

open CompleteLoopProduction CompleteLoopCRRADated CRRAValueIteration CompleteLoopJoins Finset Set
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  EndogenousLoopKappa CompleteLoopCore

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## The objects -/

/-- The gross return at capital `K`. -/
noncomputable def retK (P : CanonicalPrimitives I κ J) (K : ℝ) : ℝ := res P K / K

/-- Owner `i`'s factor `ρ = (β_i R^{1-σ_i})^{1/σ_i}` at return `R`. -/
noncomputable def rhoR (P : CanonicalPrimitives I κ J) (σ : I → ℝ) (i : I) (R : ℝ) : ℝ :=
  (P.β i * R ^ (1 - σ i)) ^ (1 / σ i)

/-- The capital path from the vector `K_1..K_T`; `K_0` and dates past `T` are `K0`. -/
noncomputable def kPath (P : CanonicalPrimitives I κ J) {T : ℕ} (Kv : Fin T → ℝ) (t : ℕ) : ℝ :=
  if h : 0 < t ∧ t ≤ T then Kv ⟨t - 1, by omega⟩ else P.K0

/-- Owner `i`'s value coefficient with `n` dates to go, from date `t`. -/
noncomputable def zR (P : CanonicalPrimitives I κ J) (σ : I → ℝ) {T : ℕ} (Kv : Fin T → ℝ)
    (i : I) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, t => 1 + rhoR P σ i (retK P (kPath P Kv (t + 1))) * zR P σ Kv i n (t + 1)

/-- Owner `i`'s saving fraction at date `t`. -/
noncomputable def sF (P : CanonicalPrimitives I κ J) (σ : I → ℝ) {T : ℕ} (Kv : Fin T → ℝ)
    (i : I) (t : ℕ) : ℝ :=
  rhoR P σ i (retK P (kPath P Kv (t + 1))) * zR P σ Kv i (T - (t + 1)) (t + 1)
    / (1 + rhoR P σ i (retK P (kPath P Kv (t + 1))) * zR P σ Kv i (T - (t + 1)) (t + 1))

/-- Ownership shares. -/
noncomputable def xF (P : CanonicalPrimitives I κ J) (σ : I → ℝ) {T : ℕ} (Kv : Fin T → ℝ) :
    ℕ → I → ℝ
  | 0 => P.x0
  | t + 1 => fun i => sF P σ Kv i t * xF P σ Kv t i / ∑ j, sF P σ Kv j t * xF P σ Kv t j

/-- The aggregate saving fraction. -/
noncomputable def SF (P : CanonicalPrimitives I κ J) (σ : I → ℝ) {T : ℕ} (Kv : Fin T → ℝ)
    (t : ℕ) : ℝ :=
  ∑ j, sF P σ Kv j t * xF P σ Kv t j

/-- The update: next capital is the owners' saving out of resources. -/
noncomputable def Phi (P : CanonicalPrimitives I κ J) (σ : I → ℝ) {T : ℕ} (Kv : Fin T → ℝ) :
    Fin T → ℝ :=
  fun t => SF P σ Kv t * res P (kPath P Kv t)

/-- The capital box. -/
def box (T : ℕ) (m M : ℝ) : Set (Fin T → ℝ) := Set.pi univ fun _ => Icc m M

/-- **The conditions on primitives** (all but the lower band). -/
structure CBase (P : CanonicalPrimitives I κ J) (σ : I → ℝ) (m M ρlo : ℝ) : Prop where
  reg : Regular P
  αγ : P.α + P.γ < 1
  σ_pos : ∀ i, 0 < σ i
  σ_ne_one : ∀ i, σ i ≠ 1
  m_pos : 0 < m
  m_le : m ≤ P.K0
  le_M : P.K0 ≤ M
  top : res P M ≤ M
  ρlo_pos : 0 < ρlo
  hk : ∀ i R, retK P M ≤ R → R ≤ retK P m → P.β i * R ^ (1 - σ i) < 1
  hρ : ∀ i R, retK P M ≤ R → R ≤ retK P m → ρlo ≤ rhoR P σ i R

/-- The lower band: the least saving out of resources at `m` stays above `m`. -/
def Bot (P : CanonicalPrimitives I κ J) (m ρlo : ℝ) : Prop := m ≤ ρlo / (1 + ρlo) * res P m

/-! ## Returns -/

theorem retK_formula {P : CanonicalPrimitives I κ J} (hP : Regular P) {K : ℝ} (hK : 0 < K) :
    retK P K = (1 - P.δ) + P.α * Atil P * K ^ (theta P - 1) := by
  unfold retK res
  rw [outY_power hP hK, Real.rpow_sub_one hK.ne']
  field_simp

theorem retK_anti {P : CanonicalPrimitives I κ J} (hP : Regular P) (hαγ : P.α + P.γ < 1)
    {K K' : ℝ} (hK : 0 < K) (hKK : K ≤ K') : retK P K' ≤ retK P K := by
  rw [retK_formula hP hK, retK_formula hP (lt_of_lt_of_le hK hKK)]
  have hθ : theta P - 1 ≤ 0 := by
    have : theta P < 1 := by
      unfold theta; rw [div_lt_one (by linarith [hP.γ_lt_one])]; linarith
    linarith
  have := Real.rpow_le_rpow_of_nonpos hK hKK hθ
  have hc : 0 ≤ P.α * Atil P := (mul_pos hP.α_pos (Atil_pos hP)).le
  nlinarith

theorem retK_pos {P : CanonicalPrimitives I κ J} (hP : Regular P) {K : ℝ} (hK : 0 < K) :
    0 < retK P K := div_pos (res_pos hP hK) hK

theorem rhoR_pos {P : CanonicalPrimitives I κ J} (hP : Regular P) (σ : I → ℝ) (i : I) {R : ℝ}
    (hR : 0 < R) : 0 < rhoR P σ i R :=
  Real.rpow_pos_of_pos (mul_pos (hP.β_pos i) (Real.rpow_pos_of_pos hR _)) _

/-! ## Bounds on the box -/

section Bounds

variable {P : CanonicalPrimitives I κ J} {σ : I → ℝ} {m M ρlo : ℝ} {T : ℕ} {Kv : Fin T → ℝ}

theorem kPath_mem (H : CBase P σ m M ρlo) (hKv : Kv ∈ box T m M) (t : ℕ) :
    kPath P Kv t ∈ Icc m M := by
  unfold kPath
  split_ifs with h
  · exact hKv _ (mem_univ _)
  · exact ⟨H.m_le, H.le_M⟩

theorem kPath_pos (H : CBase P σ m M ρlo) (hKv : Kv ∈ box T m M) (t : ℕ) :
    0 < kPath P Kv t := lt_of_lt_of_le H.m_pos (kPath_mem H hKv t).1

theorem ret_range (H : CBase P σ m M ρlo) (hKv : Kv ∈ box T m M) (t : ℕ) :
    retK P M ≤ retK P (kPath P Kv t) ∧ retK P (kPath P Kv t) ≤ retK P m :=
  ⟨retK_anti H.reg H.αγ (kPath_pos H hKv t) (kPath_mem H hKv t).2,
    retK_anti H.reg H.αγ H.m_pos (kPath_mem H hKv t).1⟩

theorem rho_ge (H : CBase P σ m M ρlo) (hKv : Kv ∈ box T m M) (i : I) (t : ℕ) :
    ρlo ≤ rhoR P σ i (retK P (kPath P Kv t)) :=
  H.hρ i _ (ret_range H hKv t).1 (ret_range H hKv t).2

theorem zR_ge_one (H : CBase P σ m M ρlo) (hKv : Kv ∈ box T m M) (i : I) :
    ∀ n t, 1 ≤ zR P σ Kv i n t
  | 0, _ => le_rfl
  | n + 1, t => by
      have h1 := zR_ge_one H hKv i n (t + 1)
      have hρ := rhoR_pos H.reg σ i (retK_pos H.reg (kPath_pos H hKv (t + 1)))
      show 1 ≤ 1 + _ * _
      nlinarith

theorem sF_bounds (H : CBase P σ m M ρlo) (hKv : Kv ∈ box T m M) (i : I) (t : ℕ) :
    ρlo / (1 + ρlo) ≤ sF P σ Kv i t ∧ sF P σ Kv i t < 1 := by
  set a := rhoR P σ i (retK P (kPath P Kv (t + 1))) * zR P σ Kv i (T - (t + 1)) (t + 1)
  have ha : ρlo ≤ a := by
    have := rho_ge H hKv i (t + 1)
    have hz := zR_ge_one H hKv i (T - (t + 1)) (t + 1)
    have hρ := H.ρlo_pos
    nlinarith
  have hapos : 0 < a := lt_of_lt_of_le H.ρlo_pos ha
  show ρlo / (1 + ρlo) ≤ a / (1 + a) ∧ a / (1 + a) < 1
  constructor
  · rw [div_le_div_iff₀ (by linarith [H.ρlo_pos]) (by linarith)]; nlinarith
  · rw [div_lt_one (by linarith)]; linarith

theorem xF_spec [Nonempty I] (H : CBase P σ m M ρlo) (hKv : Kv ∈ box T m M) :
    ∀ t, (∀ i, 0 < xF P σ Kv t i) ∧ ∑ i, xF P σ Kv t i = 1
  | 0 => ⟨H.reg.x0_pos, H.reg.x0_sum⟩
  | t + 1 => by
      obtain ⟨hpos, hsum⟩ := xF_spec H hKv t
      have hs : ∀ j, 0 < sF P σ Kv j t := fun j =>
        lt_of_lt_of_le (div_pos H.ρlo_pos (by linarith [H.ρlo_pos])) (sF_bounds H hKv j t).1
      have hS : 0 < ∑ j, sF P σ Kv j t * xF P σ Kv t j :=
        sum_pos (fun j _ => mul_pos (hs j) (hpos j)) Finset.univ_nonempty
      refine ⟨fun i => div_pos (mul_pos (hs i) (hpos i)) hS, ?_⟩
      show ∑ i, sF P σ Kv i t * xF P σ Kv t i / ∑ j, sF P σ Kv j t * xF P σ Kv t j = 1
      rw [← sum_div, div_self hS.ne']

theorem SF_bounds [Nonempty I] (H : CBase P σ m M ρlo) (hKv : Kv ∈ box T m M) (t : ℕ) :
    ρlo / (1 + ρlo) ≤ SF P σ Kv t ∧ SF P σ Kv t ≤ 1 := by
  obtain ⟨hpos, hsum⟩ := xF_spec H hKv t
  unfold SF
  constructor
  · calc ρlo / (1 + ρlo) = ∑ j, ρlo / (1 + ρlo) * xF P σ Kv t j := by rw [← mul_sum, hsum, mul_one]
      _ ≤ _ := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (sF_bounds H hKv j t).1 (hpos j).le
  · calc ∑ j, sF P σ Kv j t * xF P σ Kv t j ≤ ∑ j, 1 * xF P σ Kv t j :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (sF_bounds H hKv j t).2.le (hpos j).le
      _ = 1 := by simp [hsum]

theorem Phi_mem [Nonempty I] (H : CBase P σ m M ρlo) (hbot : Bot P m ρlo) (hKv : Kv ∈ box T m M) :
    Phi P σ Kv ∈ box T m M := by
  intro t _
  have hk := kPath_mem H hKv t
  have hkpos := kPath_pos H hKv t
  obtain ⟨hlo, hhi⟩ := SF_bounds H hKv t
  have hres := res_pos H.reg hkpos
  have hrm : res P m ≤ res P (kPath P Kv t) := res_mono H.reg H.m_pos hk.1
  have hrM : res P (kPath P Kv t) ≤ res P M := res_mono H.reg hkpos hk.2
  have hl0 : 0 ≤ ρlo / (1 + ρlo) := (div_pos H.ρlo_pos (by linarith [H.ρlo_pos])).le
  constructor
  · show m ≤ SF P σ Kv t * res P (kPath P Kv t)
    calc m ≤ ρlo / (1 + ρlo) * res P m := hbot
      _ ≤ SF P σ Kv t * res P (kPath P Kv t) :=
        mul_le_mul hlo hrm (res_pos H.reg H.m_pos).le (le_trans hl0 hlo)
  · show SF P σ Kv t * res P (kPath P Kv t) ≤ M
    calc SF P σ Kv t * res P (kPath P Kv t) ≤ 1 * res P M :=
          mul_le_mul hhi hrM hres.le zero_le_one
      _ ≤ M := by rw [one_mul]; exact H.top

end Bounds

/-! ## Continuity -/

section Continuity

variable {P : CanonicalPrimitives I κ J} {σ : I → ℝ} {m M ρlo : ℝ} {T : ℕ}

theorem res_contOn {P : CanonicalPrimitives I κ J} (hP : Regular P) :
    ContinuousOn (res P) (Ioi 0) := by
  have hf : ContinuousOn (fun K : ℝ => (1 - P.δ) * K + P.α * (Atil P * K ^ theta P)) (Ioi 0) :=
    (continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx))))
  refine hf.congr fun K hK => ?_
  unfold res; rw [outY_power hP hK]

theorem retK_contOn (hP : Regular P) : ContinuousOn (retK P) (Ioi 0) :=
  (res_contOn hP).div continuousOn_id fun _ hx => ne_of_gt hx

theorem rhoR_contOn (hP : Regular P) (σ : I → ℝ) (i : I) :
    ContinuousOn (rhoR P σ i) (Ioi 0) :=
  (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hx => Or.inl (ne_of_gt hx))).rpow_const
    fun _ hx => Or.inl (mul_pos (hP.β_pos i) (Real.rpow_pos_of_pos hx _)).ne'

omit [Fintype I] [Fintype κ] [Fintype J] in
theorem kPath_cont (t : ℕ) : Continuous fun Kv : Fin T → ℝ => kPath P Kv t := by
  by_cases h : 0 < t ∧ t ≤ T
  · have e : (fun Kv : Fin T → ℝ => kPath P Kv t) = fun Kv => Kv ⟨t - 1, by omega⟩ :=
      funext fun Kv => by simp [kPath, h]
    rw [e]; exact continuous_apply _
  · have e : (fun Kv : Fin T → ℝ => kPath P Kv t) = fun _ => P.K0 :=
      funext fun Kv => by simp [kPath, h]
    rw [e]; exact continuous_const

theorem comp_kPath (H : CBase P σ m M ρlo) {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) (t : ℕ) :
    ContinuousOn (fun Kv : Fin T → ℝ => f (kPath P Kv t)) (box T m M) :=
  hf.comp (kPath_cont t).continuousOn fun _ hKv => mem_Ioi.mpr (kPath_pos H hKv t)

theorem rho_contOn (H : CBase P σ m M ρlo) (i : I) (t : ℕ) :
    ContinuousOn (fun Kv : Fin T → ℝ => rhoR P σ i (retK P (kPath P Kv t))) (box T m M) :=
  (rhoR_contOn H.reg σ i).comp (comp_kPath H (retK_contOn H.reg) t)
    fun _ hKv => mem_Ioi.mpr (retK_pos H.reg (kPath_pos H hKv t))

theorem zR_contOn (H : CBase P σ m M ρlo) (i : I) :
    ∀ n t, ContinuousOn (fun Kv : Fin T → ℝ => zR P σ Kv i n t) (box T m M)
  | 0, _ => continuousOn_const
  | n + 1, t => continuousOn_const.add ((rho_contOn H i (t + 1)).mul (zR_contOn H i n (t + 1)))

theorem sF_contOn (H : CBase P σ m M ρlo) (i : I) (t : ℕ) :
    ContinuousOn (fun Kv : Fin T → ℝ => sF P σ Kv i t) (box T m M) := by
  have h := (rho_contOn (T := T) H i (t + 1)).mul (zR_contOn (T := T) H i (T - (t + 1)) (t + 1))
  refine h.div (continuousOn_const.add h) fun Kv hKv => ?_
  have := zR_ge_one H hKv i (T - (t + 1)) (t + 1)
  have := rhoR_pos H.reg σ i (retK_pos H.reg (kPath_pos H hKv (t + 1)))
  positivity

variable [Nonempty I]

theorem xF_contOn (H : CBase P σ m M ρlo) :
    ∀ t i, ContinuousOn (fun Kv : Fin T → ℝ => xF P σ Kv t i) (box T m M)
  | 0, _ => continuousOn_const
  | t + 1, i => by
      have hnum := (sF_contOn H i t).mul (xF_contOn H t i)
      have hden : ContinuousOn (fun Kv : Fin T → ℝ => ∑ j, sF P σ Kv j t * xF P σ Kv t j)
          (box T m M) := continuousOn_finsetSum _ fun j _ => (sF_contOn H j t).mul (xF_contOn H t j)
      refine hnum.div hden fun Kv hKv => ?_
      have := SF_bounds H hKv t
      have := div_pos H.ρlo_pos (by linarith [H.ρlo_pos] : (0 : ℝ) < 1 + ρlo)
      exact (lt_of_lt_of_le this (SF_bounds H hKv t).1).ne'

theorem Phi_contOn (H : CBase P σ m M ρlo) :
    ContinuousOn (Phi P σ (T := T)) (box T m M) := by
  refine continuousOn_pi.mpr fun t => ?_
  exact (continuousOn_finsetSum _ fun j _ => (sF_contOn H j t).mul (xF_contOn H t j)).mul
    (comp_kPath H (res_contOn H.reg) t)

end Continuity

/-! ## The fixed point and the equilibrium -/

variable [Nonempty I]

theorem fixed_point_exists {P : CanonicalPrimitives I κ J} {σ : I → ℝ} {m M ρlo : ℝ}
    (H : CBase P σ m M ρlo) (hbot : Bot P m ρlo) (T : ℕ) :
    ∃ Kv ∈ box T m M, Phi P σ Kv = Kv := by
  have hmM : m ≤ M := le_trans H.m_le H.le_M
  have hcvx : Convex ℝ (box T m M) := convex_pi fun _ _ => convex_Icc m M
  have hcpt : IsCompact (box T m M) := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (box T m M).Nonempty := ⟨fun _ => m, fun _ _ => ⟨le_rfl, hmM⟩⟩
  let f : C(box T m M, box T m M) :=
    ⟨fun v => ⟨Phi P σ v.1, Phi_mem H hbot v.2⟩,
      ((Phi_contOn H).comp_continuous continuous_subtype_val fun v => v.2).subtype_mk _⟩
  obtain ⟨v, hv⟩ := FixedPointToolkit.brouwer_interface (box T m M) hcvx hcpt hne f
  exact ⟨v.1, v.2, congrArg Subtype.val hv⟩

/-- **CRRA owners in equilibrium on the production core (PROVED).** -/
theorem crra_production_equilibrium [DecidableEq J] {P : CanonicalPrimitives I κ J}
    {σ : I → ℝ} {m M ρlo : ℝ} (H : CBase P σ m M ρlo) (hbot : Bot P m ρlo) (T : ℕ) :
    ∃ Kv : Fin T → ℝ,
      -- capital in the band
      (∀ t, kPath P Kv t ∈ Icc m M) ∧
      -- capital law: new capital is the owners' saving out of resources
      (∀ t, t < T → kPath P Kv (t + 1)
        = ∑ i, sF P σ Kv i t * (xF P σ Kv t i * res P (kPath P Kv t))) ∧
      -- shares
      (∀ t, (∀ i, 0 < xF P σ Kv t i) ∧ ∑ i, xF P σ Kv t i = 1) ∧
      -- every owner optimal at every date at the equilibrium return
      (∀ i t, t < T → ∀ W, 0 < W →
        IsGreatest (obj (σ i) (P.β i) (retK P (kPath P Kv (t + 1))) one1 one1
            (hom (σ i) (zR P σ Kv i (T - (t + 1)) (t + 1) ^ σ i)) W '' Ioo 0 1)
          (hom (σ i) (zR P σ Kv i (T - t) t ^ σ i) W) ∧
        obj (σ i) (P.β i) (retK P (kPath P Kv (t + 1))) one1 one1
            (hom (σ i) (zR P σ Kv i (T - (t + 1)) (t + 1) ^ σ i)) W (sF P σ Kv i t)
          = hom (σ i) (zR P σ Kv i (T - t) t ^ σ i) W) ∧
      -- terminal: consume all wealth at the horizon
      (∀ i, zR P σ Kv i (T - T) T = 1) ∧
      -- the compute market clears at every date (B1)
      (∀ t, ClearsAt P (kPath P Kv t) (clearPC P (kPath P Kv t)).1
        (clearPC P (kPath P Kv t)).2) := by
  obtain ⟨Kv, hKv, hfix⟩ := fixed_point_exists H hbot T
  refine ⟨Kv, kPath_mem H hKv, fun t ht => ?_, xF_spec H hKv, fun i t ht W hW => ?_,
    fun i => by simp [zR], fun t => (clearing_at H.reg (kPath_pos H hKv t)).1⟩
  · have e : kPath P Kv (t + 1) = Kv ⟨t, ht⟩ := by
      simp [kPath, show t + 1 ≤ T by omega]
    rw [e, ← congrFun hfix ⟨t, ht⟩]
    show SF P σ Kv t * res P (kPath P Kv t) = _
    unfold SF
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  · have hR := retK_pos H.reg (kPath_pos H hKv (t + 1))
    have hrng := ret_range H hKv (t + 1)
    have hk := H.hk i _ hrng.1 hrng.2
    have hz1 := lt_of_lt_of_le one_pos (zR_ge_one H hKv i (T - (t + 1)) (t + 1))
    obtain ⟨hG, -, -, hval⟩ := step_bellman (H.σ_pos i) (H.σ_ne_one i) (H.reg.β_pos i) hR hk hz1 hW
    have hz : zR P σ Kv i (T - t) t
        = 1 + rhoR P σ i (retK P (kPath P Kv (t + 1))) * zR P σ Kv i (T - (t + 1)) (t + 1) := by
      rw [show T - t = (T - (t + 1)) + 1 by omega]; rfl
    rw [hz]
    exact ⟨hG, hval⟩

/-! ## Witness -/

theorem rpow_two_thirds_512 : (512 : ℝ) ^ (2 / 3 : ℝ) = 64 := by
  rw [show (512 : ℝ) = 8 ^ (3 : ℕ) by norm_num, cube_rpow (by norm_num)]; norm_num

theorem rpow_two_thirds_inv64 : (1 / 64 : ℝ) ^ (2 / 3 : ℝ) = 1 / 16 := by
  rw [show (1 / 64 : ℝ) = (1 / 4) ^ (3 : ℕ) by norm_num, cube_rpow (by norm_num)]; norm_num

theorem witY_ret {K : ℝ} (hK : 0 < K) : retK witY K = 8 * K ^ (2 / 3 : ℝ) / K := by
  unfold retK; rw [witY_res hK]

theorem witY_retM : retK witY 512 = 1 := by
  rw [witY_ret (by norm_num), rpow_two_thirds_512]; norm_num

theorem witY_retm : retK witY (1 / 64) = 32 := by
  rw [witY_ret (by norm_num), rpow_two_thirds_inv64]; norm_num

theorem witY_ret64 : retK witY 64 = 2 := by
  rw [witY_ret (by norm_num), rpow64]; norm_num

/-- The witness's factors: with `σ = 2`, `ρ = (β/R)^{1/2}`. -/
theorem wit_rho (i : Fin 2) {R : ℝ} (_hR : 0 < R) :
    rhoR witY (fun _ => 2) i R = (witY.β i / R) ^ (1 / 2 : ℝ) := by
  unfold rhoR
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  simp only [div_eq_mul_inv, one_mul]

theorem wit_beta_le (i : Fin 2) : 1 / 8 ≤ witY.β i ∧ witY.β i ≤ 1 / 2 := by
  fin_cases i <;> norm_num [witY]

/-- The witness conditions, for any lower band edge `m` between `1/64`
and `64`, with `ρlo = 1/16`. -/
theorem wit_base {m : ℝ} (hm0 : 1 / 64 ≤ m) (hm1 : m ≤ 64) :
    CBase witY (fun _ => 2) m 512 (1 / 16) where
  reg := witY_regular
  αγ := by norm_num [witY]
  σ_pos := fun _ => by norm_num
  σ_ne_one := fun _ => by norm_num
  m_pos := by linarith
  m_le := by norm_num [witY]; linarith
  le_M := by norm_num [witY]
  top := by rw [witY_res (by norm_num), rpow_two_thirds_512]; norm_num
  ρlo_pos := by norm_num
  hk := fun i R hR1 _ => by
    rw [witY_retM] at hR1
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    have := wit_beta_le i
    rw [← div_eq_mul_inv, div_lt_one (by linarith)]
    linarith
  hρ := fun i R hR1 hR2 => by
    rw [witY_retM] at hR1
    have hRm : R ≤ 32 := le_trans hR2 (by
      rw [← witY_retm]; exact retK_anti witY_regular (by norm_num [witY]) (by norm_num) hm0)
    have hR : 0 < R := by linarith
    rw [wit_rho i hR]
    have hb := wit_beta_le i
    have h1 : (1 / 256 : ℝ) ≤ witY.β i / R := by
      rw [le_div_iff₀ hR]; nlinarith
    calc (1 / 16 : ℝ) = (1 / 256) ^ (1 / 2 : ℝ) := by
          rw [show (1 / 256 : ℝ) = (1 / 16) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)

/-- **Witness.** The production witness with CRRA curvature 2 for both
owners and band `[1/64, 512]` meets every condition, so it has an
equilibrium at every horizon. -/
theorem crra_production_witness (T : ℕ) :
    CBase witY (fun _ => 2) (1 / 64) 512 (1 / 16) ∧ Bot witY (1 / 64) (1 / 16) ∧
    ∃ Kv : Fin T → ℝ, Kv ∈ box T (1 / 64) 512 ∧ Phi witY (fun _ => 2) Kv = Kv := by
  have hB := wit_base (m := 1 / 64) le_rfl (by norm_num)
  have hbot : Bot witY (1 / 64) (1 / 16) := by
    unfold Bot; rw [witY_res (by norm_num), rpow_two_thirds_inv64]; norm_num
  exact ⟨hB, hbot, fixed_point_exists hB hbot T⟩

/-- **NEGATIVE (drops the lower band).** With the lower edge at `64`,
every condition of `CBase` still holds and the lower band fails; at
horizon one no capital path in `[64, 512]` is an equilibrium: owners
facing a return of at least one with patience at most `1/2` save less
than half their resources, so date-one capital falls below `64`. -/
theorem crra_production_fails_without_bot_NEGATIVE :
    CBase witY (fun _ => 2) 64 512 (1 / 16) ∧ ¬ Bot witY 64 (1 / 16) ∧
    ¬ ∃ Kv : Fin 1 → ℝ, Kv ∈ box 1 64 512 ∧ Phi witY (fun _ => 2) Kv = Kv := by
  have hB := wit_base (m := 64) (by norm_num) le_rfl
  refine ⟨hB, ?_, ?_⟩
  · unfold Bot; rw [witY_res (by norm_num), rpow64]; norm_num
  · rintro ⟨Kv, hKv, hfix⟩
    have hmem := hKv 0 (mem_univ _)
    have hpos : 0 < Kv 0 := by linarith [hmem.1]
    have hk1 : kPath witY Kv 1 = Kv 0 := by simp [kPath]
    have hk0 : kPath witY Kv 0 = 64 := by simp [kPath, witY]
    have hR : 1 ≤ retK witY (Kv 0) := by
      rw [← witY_retM]; exact retK_anti witY_regular (by norm_num [witY]) hpos hmem.2
    have hRpos : 0 < retK witY (Kv 0) := by linarith
    have hs : ∀ i, sF witY (fun _ => 2) Kv i 0 < 1 / 2 := by
      intro i
      unfold sF
      simp only [zero_add, hk1, show (1 : ℕ) - 1 = 0 from rfl, zR, mul_one]
      have hb := wit_beta_le i
      have hρ1 : rhoR witY (fun _ => 2) i (retK witY (Kv 0)) < 1 := by
        rw [wit_rho i hRpos]
        apply Real.rpow_lt_one (div_pos (by linarith) hRpos).le
        · rw [div_lt_one hRpos]; linarith
        · norm_num
      have hρ0 := rhoR_pos witY_regular (fun _ => 2) i hRpos
      rw [div_lt_iff₀ (by linarith)]
      linarith
    obtain ⟨hxpos, hxsum⟩ := xF_spec hB hKv 0
    have hSF : SF witY (fun _ => 2) Kv 0 < 1 / 2 := by
      unfold SF
      calc ∑ j, sF witY (fun _ => 2) Kv j 0 * xF witY (fun _ => 2) Kv 0 j
          < ∑ j, 1 / 2 * xF witY (fun _ => 2) Kv 0 j :=
            sum_lt_sum_of_nonempty univ_nonempty fun j _ =>
              mul_lt_mul_of_pos_right (hs j) (hxpos j)
        _ = 1 / 2 := by rw [← mul_sum, hxsum, mul_one]
    have hSF0 : 0 ≤ SF witY (fun _ => 2) Kv 0 := (SF_bounds hB hKv 0).1.trans' (by norm_num)
    have e := congrFun hfix 0
    change SF witY (fun _ => 2) Kv 0 * res witY (kPath witY Kv 0) = Kv 0 at e
    rw [hk0, witY_res (by norm_num), rpow64] at e
    linarith [hmem.1]

end CompleteLoopCRRAProduction

#print axioms CompleteLoopCRRAProduction.retK_formula
#print axioms CompleteLoopCRRAProduction.retK_anti
#print axioms CompleteLoopCRRAProduction.retK_pos
#print axioms CompleteLoopCRRAProduction.rhoR_pos
#print axioms CompleteLoopCRRAProduction.kPath_mem
#print axioms CompleteLoopCRRAProduction.kPath_pos
#print axioms CompleteLoopCRRAProduction.ret_range
#print axioms CompleteLoopCRRAProduction.rho_ge
#print axioms CompleteLoopCRRAProduction.zR_ge_one
#print axioms CompleteLoopCRRAProduction.sF_bounds
#print axioms CompleteLoopCRRAProduction.xF_spec
#print axioms CompleteLoopCRRAProduction.SF_bounds
#print axioms CompleteLoopCRRAProduction.Phi_mem
#print axioms CompleteLoopCRRAProduction.res_contOn
#print axioms CompleteLoopCRRAProduction.retK_contOn
#print axioms CompleteLoopCRRAProduction.rhoR_contOn
#print axioms CompleteLoopCRRAProduction.kPath_cont
#print axioms CompleteLoopCRRAProduction.comp_kPath
#print axioms CompleteLoopCRRAProduction.rho_contOn
#print axioms CompleteLoopCRRAProduction.zR_contOn
#print axioms CompleteLoopCRRAProduction.sF_contOn
#print axioms CompleteLoopCRRAProduction.xF_contOn
#print axioms CompleteLoopCRRAProduction.Phi_contOn
#print axioms CompleteLoopCRRAProduction.fixed_point_exists
#print axioms CompleteLoopCRRAProduction.crra_production_equilibrium
#print axioms CompleteLoopCRRAProduction.rpow_two_thirds_512
#print axioms CompleteLoopCRRAProduction.rpow_two_thirds_inv64
#print axioms CompleteLoopCRRAProduction.witY_ret
#print axioms CompleteLoopCRRAProduction.witY_retM
#print axioms CompleteLoopCRRAProduction.witY_retm
#print axioms CompleteLoopCRRAProduction.witY_ret64
#print axioms CompleteLoopCRRAProduction.wit_rho
#print axioms CompleteLoopCRRAProduction.wit_beta_le
#print axioms CompleteLoopCRRAProduction.wit_base
#print axioms CompleteLoopCRRAProduction.crra_production_witness
#print axioms CompleteLoopCRRAProduction.crra_production_fails_without_bot_NEGATIVE
