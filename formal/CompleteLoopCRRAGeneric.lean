/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopCRRAInfinite

/-!
# CRRA owners in equilibrium for any resource function

**Status: PROVED.**

`CompleteLoopCRRAProduction` and `CompleteLoopCRRAInfinite` prove the CRRA
equilibrium on the production core's resources `res P`. Their proofs use
only four properties of the resource function: positive, increasing,
continuous, and resources per unit of capital falling with capital. This
file states the same results for any resource function `F` with those
properties (`CBase` now carries them as fields), so that the equilibrium
applies to other technologies, such as output at rationed compute
(`CompleteLoopRationed`). The proofs are those of the two files above,
with `res P` replaced by `F`.

- `crra_production_equilibrium` (**PROVED**): an equilibrium at every
  finite horizon.
- `crra_infinite_equilibrium` (**PROVED**): an infinite-horizon
  equilibrium.
-/

namespace CompleteLoopCRRAGeneric

open Filter Topology Finset Set
open CompleteLoopProduction CompleteLoopCRRADated CRRAValueIteration CompleteLoopJoins
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  EndogenousLoopKappa CompleteLoopCore

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## The objects -/

/-- The gross return at capital `K`. -/
noncomputable def retG (F : ℝ → ℝ) (K : ℝ) : ℝ := F K / K

/-- Owner `i`'s factor `ρ = (β_i R^{1-σ_i})^{1/σ_i}` at return `R`. -/
noncomputable def rhoR (P : CanonicalPrimitives I κ J) (σ : I → ℝ) (i : I) (R : ℝ) : ℝ :=
  (P.β i * R ^ (1 - σ i)) ^ (1 / σ i)

/-- The capital path from the vector `K_1..K_T`; `K_0` and dates past `T` are `K0`. -/
noncomputable def kPath (P : CanonicalPrimitives I κ J) {T : ℕ} (Kv : Fin T → ℝ) (t : ℕ) : ℝ :=
  if h : 0 < t ∧ t ≤ T then Kv ⟨t - 1, by omega⟩ else P.K0

/-- Owner `i`'s value coefficient with `n` dates to go, from date `t`. -/
noncomputable def zR (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) {T : ℕ} (Kv : Fin T → ℝ)
    (i : I) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, t => 1 + rhoR P σ i (retG F (kPath P Kv (t + 1))) * zR P F σ Kv i n (t + 1)

/-- Owner `i`'s saving fraction at date `t`. -/
noncomputable def sF (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) {T : ℕ} (Kv : Fin T → ℝ)
    (i : I) (t : ℕ) : ℝ :=
  rhoR P σ i (retG F (kPath P Kv (t + 1))) * zR P F σ Kv i (T - (t + 1)) (t + 1)
    / (1 + rhoR P σ i (retG F (kPath P Kv (t + 1))) * zR P F σ Kv i (T - (t + 1)) (t + 1))

/-- Ownership shares. -/
noncomputable def xF (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) {T : ℕ} (Kv : Fin T → ℝ) :
    ℕ → I → ℝ
  | 0 => P.x0
  | t + 1 => fun i => sF P F σ Kv i t * xF P F σ Kv t i / ∑ j, sF P F σ Kv j t * xF P F σ Kv t j

/-- The aggregate saving fraction. -/
noncomputable def SF (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) {T : ℕ} (Kv : Fin T → ℝ)
    (t : ℕ) : ℝ :=
  ∑ j, sF P F σ Kv j t * xF P F σ Kv t j

/-- The update: next capital is the owners' saving out of resources. -/
noncomputable def Phi (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) {T : ℕ} (Kv : Fin T → ℝ) :
    Fin T → ℝ :=
  fun t => SF P F σ Kv t * F (kPath P Kv t)

/-- The capital box. -/
def box (T : ℕ) (m M : ℝ) : Set (Fin T → ℝ) := Set.pi univ fun _ => Icc m M

/-- The conditions on primitives used for returns, saving fractions and
continuity (no band). -/
structure GBase (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) (m M ρlo : ℝ) : Prop where
  reg : Regular P
  F_pos : ∀ {K}, 0 < K → 0 < F K
  F_mono : ∀ {K K'}, 0 < K → K ≤ K' → F K ≤ F K'
  F_cont : ContinuousOn F (Ioi 0)
  ret_anti : ∀ {K K'}, 0 < K → K ≤ K' → retG F K' ≤ retG F K
  σ_pos : ∀ i, 0 < σ i
  σ_ne_one : ∀ i, σ i ≠ 1
  m_pos : 0 < m
  m_le : m ≤ P.K0
  le_M : P.K0 ≤ M
  ρlo_pos : 0 < ρlo
  hk : ∀ i R, retG F M ≤ R → R ≤ retG F m → P.β i * R ^ (1 - σ i) < 1
  hρ : ∀ i R, retG F M ≤ R → R ≤ retG F m → ρlo ≤ rhoR P σ i R

/-- **The conditions on primitives** (all but the lower band). -/
structure CBase (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) (m M ρlo : ℝ) : Prop where
  reg : Regular P
  F_pos : ∀ {K}, 0 < K → 0 < F K
  F_mono : ∀ {K K'}, 0 < K → K ≤ K' → F K ≤ F K'
  F_cont : ContinuousOn F (Ioi 0)
  ret_anti : ∀ {K K'}, 0 < K → K ≤ K' → retG F K' ≤ retG F K
  σ_pos : ∀ i, 0 < σ i
  σ_ne_one : ∀ i, σ i ≠ 1
  m_pos : 0 < m
  m_le : m ≤ P.K0
  le_M : P.K0 ≤ M
  top : F M ≤ M
  ρlo_pos : 0 < ρlo
  hk : ∀ i R, retG F M ≤ R → R ≤ retG F m → P.β i * R ^ (1 - σ i) < 1
  hρ : ∀ i R, retG F M ≤ R → R ≤ retG F m → ρlo ≤ rhoR P σ i R

theorem CBase.toG {P : CanonicalPrimitives I κ J} {F : ℝ → ℝ} {σ : I → ℝ} {m M ρlo : ℝ}
    (H : CBase P F σ m M ρlo) : GBase P F σ m M ρlo :=
  ⟨H.reg, H.F_pos, H.F_mono, H.F_cont, H.ret_anti, H.σ_pos, H.σ_ne_one, H.m_pos, H.m_le, H.le_M,
    H.ρlo_pos, H.hk, H.hρ⟩

/-- The lower band: the least saving out of resources at `m` stays above `m`. -/
def Bot (F : ℝ → ℝ) (m ρlo : ℝ) : Prop := m ≤ ρlo / (1 + ρlo) * F m


theorem retG_pos {P : CanonicalPrimitives I κ J} {F : ℝ → ℝ} {σ : I → ℝ} {m M ρlo : ℝ}
    (H : GBase P F σ m M ρlo) {K : ℝ} (hK : 0 < K) : 0 < retG F K := div_pos (H.F_pos hK) hK

theorem retG_contOn {P : CanonicalPrimitives I κ J} {F : ℝ → ℝ} {σ : I → ℝ} {m M ρlo : ℝ}
    (H : GBase P F σ m M ρlo) : ContinuousOn (retG F) (Ioi 0) :=
  H.F_cont.div continuousOn_id fun _ hx => ne_of_gt hx

theorem rhoR_pos {P : CanonicalPrimitives I κ J} (hP : Regular P) (σ : I → ℝ) (i : I) {R : ℝ}
    (hR : 0 < R) : 0 < rhoR P σ i R :=
  Real.rpow_pos_of_pos (mul_pos (hP.β_pos i) (Real.rpow_pos_of_pos hR _)) _

/-! ## Bounds on the box -/

section Bounds

variable {P : CanonicalPrimitives I κ J} {F : ℝ → ℝ} {σ : I → ℝ} {m M ρlo : ℝ} {T : ℕ} {Kv : Fin T → ℝ}

theorem kPath_mem (H : GBase P F σ m M ρlo) (hKv : Kv ∈ box T m M) (t : ℕ) :
    kPath P Kv t ∈ Icc m M := by
  unfold kPath
  split_ifs with h
  · exact hKv _ (mem_univ _)
  · exact ⟨H.m_le, H.le_M⟩

theorem kPath_pos (H : GBase P F σ m M ρlo) (hKv : Kv ∈ box T m M) (t : ℕ) :
    0 < kPath P Kv t := lt_of_lt_of_le H.m_pos (kPath_mem H hKv t).1

theorem ret_range (H : GBase P F σ m M ρlo) (hKv : Kv ∈ box T m M) (t : ℕ) :
    retG F M ≤ retG F (kPath P Kv t) ∧ retG F (kPath P Kv t) ≤ retG F m :=
  ⟨H.ret_anti (kPath_pos H hKv t) (kPath_mem H hKv t).2,
    H.ret_anti H.m_pos (kPath_mem H hKv t).1⟩

theorem rho_ge (H : GBase P F σ m M ρlo) (hKv : Kv ∈ box T m M) (i : I) (t : ℕ) :
    ρlo ≤ rhoR P σ i (retG F (kPath P Kv t)) :=
  H.hρ i _ (ret_range H hKv t).1 (ret_range H hKv t).2

theorem zR_ge_one (H : GBase P F σ m M ρlo) (hKv : Kv ∈ box T m M) (i : I) :
    ∀ n t, 1 ≤ zR P F σ Kv i n t
  | 0, _ => le_rfl
  | n + 1, t => by
      have h1 := zR_ge_one H hKv i n (t + 1)
      have hρ := rhoR_pos H.reg σ i (retG_pos H (kPath_pos H hKv (t + 1)))
      show 1 ≤ 1 + _ * _
      nlinarith

theorem sF_bounds (H : GBase P F σ m M ρlo) (hKv : Kv ∈ box T m M) (i : I) (t : ℕ) :
    ρlo / (1 + ρlo) ≤ sF P F σ Kv i t ∧ sF P F σ Kv i t < 1 := by
  set a := rhoR P σ i (retG F (kPath P Kv (t + 1))) * zR P F σ Kv i (T - (t + 1)) (t + 1)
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

theorem xF_spec [Nonempty I] (H : GBase P F σ m M ρlo) (hKv : Kv ∈ box T m M) :
    ∀ t, (∀ i, 0 < xF P F σ Kv t i) ∧ ∑ i, xF P F σ Kv t i = 1
  | 0 => ⟨H.reg.x0_pos, H.reg.x0_sum⟩
  | t + 1 => by
      obtain ⟨hpos, hsum⟩ := xF_spec H hKv t
      have hs : ∀ j, 0 < sF P F σ Kv j t := fun j =>
        lt_of_lt_of_le (div_pos H.ρlo_pos (by linarith [H.ρlo_pos])) (sF_bounds H hKv j t).1
      have hS : 0 < ∑ j, sF P F σ Kv j t * xF P F σ Kv t j :=
        sum_pos (fun j _ => mul_pos (hs j) (hpos j)) Finset.univ_nonempty
      refine ⟨fun i => div_pos (mul_pos (hs i) (hpos i)) hS, ?_⟩
      show ∑ i, sF P F σ Kv i t * xF P F σ Kv t i / ∑ j, sF P F σ Kv j t * xF P F σ Kv t j = 1
      rw [← sum_div, div_self hS.ne']

theorem SF_bounds [Nonempty I] (H : GBase P F σ m M ρlo) (hKv : Kv ∈ box T m M) (t : ℕ) :
    ρlo / (1 + ρlo) ≤ SF P F σ Kv t ∧ SF P F σ Kv t ≤ 1 := by
  obtain ⟨hpos, hsum⟩ := xF_spec H hKv t
  unfold SF
  constructor
  · calc ρlo / (1 + ρlo) = ∑ j, ρlo / (1 + ρlo) * xF P F σ Kv t j := by rw [← mul_sum, hsum, mul_one]
      _ ≤ _ := sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (sF_bounds H hKv j t).1 (hpos j).le
  · calc ∑ j, sF P F σ Kv j t * xF P F σ Kv t j ≤ ∑ j, 1 * xF P F σ Kv t j :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (sF_bounds H hKv j t).2.le (hpos j).le
      _ = 1 := by simp [hsum]

theorem Phi_mem [Nonempty I] (H : CBase P F σ m M ρlo) (hbot : Bot F m ρlo) (hKv : Kv ∈ box T m M) :
    Phi P F σ Kv ∈ box T m M := by
  intro t _
  have hk := kPath_mem H.toG hKv t
  have hkpos := kPath_pos H.toG hKv t
  obtain ⟨hlo, hhi⟩ := SF_bounds H.toG hKv t
  have hres := H.F_pos hkpos
  have hrm : F m ≤ F (kPath P Kv t) := H.F_mono H.m_pos hk.1
  have hrM : F (kPath P Kv t) ≤ F M := H.F_mono hkpos hk.2
  have hl0 : 0 ≤ ρlo / (1 + ρlo) := (div_pos H.ρlo_pos (by linarith [H.ρlo_pos])).le
  constructor
  · show m ≤ SF P F σ Kv t * F (kPath P Kv t)
    calc m ≤ ρlo / (1 + ρlo) * F m := hbot
      _ ≤ SF P F σ Kv t * F (kPath P Kv t) :=
        mul_le_mul hlo hrm (H.F_pos H.m_pos).le (le_trans hl0 hlo)
  · show SF P F σ Kv t * F (kPath P Kv t) ≤ M
    calc SF P F σ Kv t * F (kPath P Kv t) ≤ 1 * F M :=
          mul_le_mul hhi hrM hres.le zero_le_one
      _ ≤ M := by rw [one_mul]; exact H.top

end Bounds

/-! ## Continuity -/

section Continuity

variable {P : CanonicalPrimitives I κ J} {F : ℝ → ℝ} {σ : I → ℝ} {m M ρlo : ℝ} {T : ℕ}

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

theorem comp_kPath (H : GBase P F σ m M ρlo) {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) (t : ℕ) :
    ContinuousOn (fun Kv : Fin T → ℝ => f (kPath P Kv t)) (box T m M) :=
  hf.comp (kPath_cont t).continuousOn fun _ hKv => mem_Ioi.mpr (kPath_pos H hKv t)

theorem rho_contOn (H : GBase P F σ m M ρlo) (i : I) (t : ℕ) :
    ContinuousOn (fun Kv : Fin T → ℝ => rhoR P σ i (retG F (kPath P Kv t))) (box T m M) :=
  (rhoR_contOn H.reg σ i).comp (comp_kPath H (retG_contOn H) t)
    fun _ hKv => mem_Ioi.mpr (retG_pos H (kPath_pos H hKv t))

theorem zR_contOn (H : GBase P F σ m M ρlo) (i : I) :
    ∀ n t, ContinuousOn (fun Kv : Fin T → ℝ => zR P F σ Kv i n t) (box T m M)
  | 0, _ => continuousOn_const
  | n + 1, t => continuousOn_const.add ((rho_contOn H i (t + 1)).mul (zR_contOn H i n (t + 1)))

theorem sF_contOn (H : GBase P F σ m M ρlo) (i : I) (t : ℕ) :
    ContinuousOn (fun Kv : Fin T → ℝ => sF P F σ Kv i t) (box T m M) := by
  have h := (rho_contOn (T := T) H i (t + 1)).mul (zR_contOn (T := T) H i (T - (t + 1)) (t + 1))
  refine h.div (continuousOn_const.add h) fun Kv hKv => ?_
  have := zR_ge_one H hKv i (T - (t + 1)) (t + 1)
  have := rhoR_pos H.reg σ i (retG_pos H (kPath_pos H hKv (t + 1)))
  positivity

variable [Nonempty I]

theorem xF_contOn (H : GBase P F σ m M ρlo) :
    ∀ t i, ContinuousOn (fun Kv : Fin T → ℝ => xF P F σ Kv t i) (box T m M)
  | 0, _ => continuousOn_const
  | t + 1, i => by
      have hnum := (sF_contOn H i t).mul (xF_contOn H t i)
      have hden : ContinuousOn (fun Kv : Fin T → ℝ => ∑ j, sF P F σ Kv j t * xF P F σ Kv t j)
          (box T m M) := continuousOn_finsetSum _ fun j _ => (sF_contOn H j t).mul (xF_contOn H t j)
      refine hnum.div hden fun Kv hKv => ?_
      have := SF_bounds H hKv t
      have := div_pos H.ρlo_pos (by linarith [H.ρlo_pos] : (0 : ℝ) < 1 + ρlo)
      exact (lt_of_lt_of_le this (SF_bounds H hKv t).1).ne'

theorem Phi_contOn (H : GBase P F σ m M ρlo) :
    ContinuousOn (Phi P F σ (T := T)) (box T m M) := by
  refine continuousOn_pi.mpr fun t => ?_
  exact (continuousOn_finsetSum _ fun j _ => (sF_contOn H j t).mul (xF_contOn H t j)).mul
    (comp_kPath H (H.F_cont) t)

end Continuity

/-! ## The fixed point and the equilibrium -/

section FP

variable [Nonempty I]

theorem fixed_point_exists {P : CanonicalPrimitives I κ J} {F : ℝ → ℝ} {σ : I → ℝ} {m M ρlo : ℝ}
    (H : CBase P F σ m M ρlo) (hbot : Bot F m ρlo) (T : ℕ) :
    ∃ Kv ∈ box T m M, Phi P F σ Kv = Kv := by
  have hmM : m ≤ M := le_trans H.m_le H.le_M
  have hcvx : Convex ℝ (box T m M) := convex_pi fun _ _ => convex_Icc m M
  have hcpt : IsCompact (box T m M) := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (box T m M).Nonempty := ⟨fun _ => m, fun _ _ => ⟨le_rfl, hmM⟩⟩
  let f : C(box T m M, box T m M) :=
    ⟨fun v => ⟨Phi P F σ v.1, Phi_mem H hbot v.2⟩,
      ((Phi_contOn H.toG).comp_continuous continuous_subtype_val fun v => v.2).subtype_mk _⟩
  obtain ⟨v, hv⟩ := FixedPointToolkit.brouwer_interface (box T m M) hcvx hcpt hne f
  exact ⟨v.1, v.2, congrArg Subtype.val hv⟩

/-- **CRRA owners in equilibrium on the production core (PROVED).** -/
theorem crra_production_equilibrium {P : CanonicalPrimitives I κ J} {F : ℝ → ℝ}
    {σ : I → ℝ} {m M ρlo : ℝ} (H : CBase P F σ m M ρlo) (hbot : Bot F m ρlo) (T : ℕ) :
    ∃ Kv : Fin T → ℝ,
      -- capital in the band
      (∀ t, kPath P Kv t ∈ Icc m M) ∧
      -- capital law: new capital is the owners' saving out of resources
      (∀ t, t < T → kPath P Kv (t + 1)
        = ∑ i, sF P F σ Kv i t * (xF P F σ Kv t i * F (kPath P Kv t))) ∧
      -- shares
      (∀ t, (∀ i, 0 < xF P F σ Kv t i) ∧ ∑ i, xF P F σ Kv t i = 1) ∧
      -- every owner optimal at every date at the equilibrium return
      (∀ i t, t < T → ∀ W, 0 < W →
        IsGreatest (obj (σ i) (P.β i) (retG F (kPath P Kv (t + 1))) one1 one1
            (hom (σ i) (zR P F σ Kv i (T - (t + 1)) (t + 1) ^ σ i)) W '' Ioo 0 1)
          (hom (σ i) (zR P F σ Kv i (T - t) t ^ σ i) W) ∧
        obj (σ i) (P.β i) (retG F (kPath P Kv (t + 1))) one1 one1
            (hom (σ i) (zR P F σ Kv i (T - (t + 1)) (t + 1) ^ σ i)) W (sF P F σ Kv i t)
          = hom (σ i) (zR P F σ Kv i (T - t) t ^ σ i) W) ∧
      -- terminal: consume all wealth at the horizon
      (∀ i, zR P F σ Kv i (T - T) T = 1) := by
  obtain ⟨Kv, hKv, hfix⟩ := fixed_point_exists H hbot T
  refine ⟨Kv, kPath_mem H.toG hKv, fun t ht => ?_, xF_spec H.toG hKv, fun i t ht W hW => ?_,
    fun i => by simp [zR]⟩
  · have e : kPath P Kv (t + 1) = Kv ⟨t, ht⟩ := by
      simp [kPath, show t + 1 ≤ T by omega]
    rw [e, ← congrFun hfix ⟨t, ht⟩]
    show SF P F σ Kv t * F (kPath P Kv t) = _
    unfold SF
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  · have hR := retG_pos H.toG (kPath_pos H.toG hKv (t + 1))
    have hrng := ret_range H.toG hKv (t + 1)
    have hk := H.hk i _ hrng.1 hrng.2
    have hz1 := lt_of_lt_of_le one_pos (zR_ge_one H.toG hKv i (T - (t + 1)) (t + 1))
    obtain ⟨hG, -, -, hval⟩ := step_bellman (H.σ_pos i) (H.σ_ne_one i) (H.reg.β_pos i) hR hk hz1 hW
    have hz : zR P F σ Kv i (T - t) t
        = 1 + rhoR P σ i (retG F (kPath P Kv (t + 1))) * zR P F σ Kv i (T - (t + 1)) (t + 1) := by
      rw [show T - t = (T - (t + 1)) + 1 by omega]; rfl
    rw [hz]
    exact ⟨hG, hval⟩


end FP

/-! ## The infinite-horizon objects -/

/-- The return path along a capital path. -/
noncomputable def RL (F : ℝ → ℝ) (L : ℕ → ℝ) : ℕ → ℝ := fun t => retG F (L t)

/-- Owner `i`'s infinite-horizon saving fraction at date `t`. -/
noncomputable def sL (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) (L : ℕ → ℝ) (i : I) (t : ℕ) :
    ℝ :=
  sOpt (σ i) (P.β i) (RL F L) t

/-- Shares along the infinite-horizon path. -/
noncomputable def xL (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) (L : ℕ → ℝ) : ℕ → I → ℝ
  | 0 => P.x0
  | t + 1 => fun i => sL P F σ L i t * xL P F σ L t i / ∑ j, sL P F σ L j t * xL P F σ L t j

/-- **An infinite-horizon equilibrium capital path.** -/
def IsInfEq (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) (m M : ℝ) (L : ℕ → ℝ) : Prop :=
  L 0 = P.K0 ∧ (∀ t, L t ∈ Icc m M) ∧
  ∀ t, L (t + 1) = ∑ i, sL P F σ L i t * (xL P F σ L t i * F (L t))

/-- **The conditions.** The finite-horizon conditions, plus a uniform
bound `k < 1` on discounted factors over the band's returns. -/
structure IHyp (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) (m M ρlo k : ℝ) : Prop where
  base : CBase P F σ m M ρlo
  bot : Bot F m ρlo
  k_lt_one : k < 1
  hk : ∀ i R, retG F M ≤ R → R ≤ retG F m → P.β i * R ^ (1 - σ i) ≤ k

/-- The conditions the infinite-horizon limit uses: no band. -/
structure RHyp (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) (m M ρlo k : ℝ) : Prop where
  base : GBase P F σ m M ρlo
  k_lt_one : k < 1
  hk : ∀ i R, retG F M ≤ R → R ≤ retG F m → P.β i * R ^ (1 - σ i) ≤ k

theorem IHyp.toR {P : CanonicalPrimitives I κ J} {F : ℝ → ℝ} {σ : I → ℝ} {m M ρlo k : ℝ}
    (H : IHyp P F σ m M ρlo k) : RHyp P F σ m M ρlo k := ⟨H.base.toG, H.k_lt_one, H.hk⟩

section Hyp

variable {P : CanonicalPrimitives I κ J} {F : ℝ → ℝ} {σ : I → ℝ} {m M ρlo k : ℝ}

theorem ret_range_band (H : GBase P F σ m M ρlo) {K : ℝ} (hK : K ∈ Icc m M) :
    retG F M ≤ retG F K ∧ retG F K ≤ retG F m :=
  ⟨H.ret_anti (lt_of_lt_of_le H.m_pos hK.1) hK.2, H.ret_anti H.m_pos hK.1⟩

/-- Every capital path in the band gives each owner a return path meeting
`CompleteLoopCRRADated.PathHyp`. -/
theorem pathHyp_of (H : RHyp P F σ m M ρlo k) {Kp : ℕ → ℝ} (hK : ∀ t, Kp t ∈ Icc m M) (i : I) :
    PathHyp (σ i) (P.β i) (fun t => retG F (Kp t)) k where
  σ_pos := H.base.σ_pos i
  σ_ne_one := H.base.σ_ne_one i
  β_pos := H.base.reg.β_pos i
  R_pos := fun t => retG_pos H.base (lt_of_lt_of_le H.base.m_pos (hK t).1)
  k_lt_one := H.k_lt_one
  bound := fun t => H.hk i _ (ret_range_band H.base (hK (t + 1))).1 (ret_range_band H.base (hK (t + 1))).2

omit [Fintype I] [Fintype κ] [Fintype J] in
theorem rho_eq (Kp : ℕ → ℝ) (i : I) (t : ℕ) :
    rho (σ i) (P.β i) (fun s => retG F (Kp s)) t = rhoR P σ i (retG F (Kp (t + 1))) := by
  unfold rho rhoR; rw [kapT_eq]

end Hyp

/-! ## Finite-horizon coefficients as finite sums -/

omit [Fintype I] [Fintype κ] [Fintype J] in
theorem zR_eq_sum (P : CanonicalPrimitives I κ J) (F : ℝ → ℝ) (σ : I → ℝ) {T : ℕ} (Kv : Fin T → ℝ) (i : I) :
    ∀ n t, zR P F σ Kv i n t
      = ∑ k ∈ range (n + 1), prodRho (σ i) (P.β i) (fun s => retG F (kPath P Kv s)) t k
  | 0, t => by simp [zR, prodRho]
  | n + 1, t => by
      rw [sum_range_succ', zR, zR_eq_sum P F σ Kv i n (t + 1), mul_sum]
      simp only [prodRho_succ, rho_eq]
      simp [prodRho, add_comm]

/-! ## The limit -/

section Limit

variable {P : CanonicalPrimitives I κ J} {F : ℝ → ℝ} {σ : I → ℝ} {m M ρlo k : ℝ}

theorem capital_law_of_fix [Nonempty I] (_H : GBase P F σ m M ρlo) {T : ℕ} {Kv : Fin T → ℝ}
    (hfix : Phi P F σ Kv = Kv) {t : ℕ} (ht : t < T) :
    kPath P Kv (t + 1) = ∑ i, sF P F σ Kv i t * (xF P F σ Kv t i * F (kPath P Kv t)) := by
  have e : kPath P Kv (t + 1) = Kv ⟨t, ht⟩ := by simp [kPath, show t + 1 ≤ T by omega]
  rw [e, ← congrFun hfix ⟨t, ht⟩]
  show SF P F σ Kv t * F (kPath P Kv t) = _
  unfold SF
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

variable [Nonempty I] (H : RHyp P F σ m M ρlo k) {T : ℕ → ℕ} (hT : Tendsto T atTop atTop)
  {Kv : ∀ n, Fin (T n) → ℝ} (hbox : ∀ n, Kv n ∈ box (T n) m M) {L : ℕ → ℝ}
  (hL : ∀ t, Tendsto (fun n => kPath P (Kv n) t) atTop (𝓝 (L t)))
include H hbox hL

omit [Nonempty I] in
theorem L_mem (t : ℕ) : L t ∈ Icc m M :=
  isClosed_Icc.mem_of_tendsto (hL t) (Eventually.of_forall fun n => kPath_mem H.base (hbox n) t)

omit [Nonempty I] in
theorem L_pos (t : ℕ) : 0 < L t := lt_of_lt_of_le H.base.m_pos (L_mem H hbox hL t).1

omit [Nonempty I] in
theorem tendsto_rhoR (i : I) (s : ℕ) :
    Tendsto (fun n => rhoR P σ i (retG F (kPath P (Kv n) s))) atTop
      (𝓝 (rhoR P σ i (retG F (L s)))) := by
  have hc : ContinuousOn (fun K => rhoR P σ i (retG F K)) (Ioi 0) :=
    (rhoR_contOn H.base.reg σ i).comp (retG_contOn H.base)
      fun K hK => mem_Ioi.mpr (retG_pos H.base hK)
  exact ((hc.continuousAt (Ioi_mem_nhds (L_pos H hbox hL s))).tendsto).comp (hL s)

omit [Nonempty I] in
theorem tendsto_prodRho (i : I) (t k' : ℕ) :
    Tendsto (fun n => prodRho (σ i) (P.β i) (fun s => retG F (kPath P (Kv n) s)) t k') atTop
      (𝓝 (prodRho (σ i) (P.β i) (RL F L) t k')) := by
  unfold prodRho
  refine tendsto_finsetProd _ fun j _ => ?_
  rw [show rho (σ i) (P.β i) (RL F L) (t + j) = rhoR P σ i (retG F (L (t + j + 1))) from
    rho_eq L i (t + j)]
  simp only [rho_eq]
  exact tendsto_rhoR H hbox hL i (t + j + 1)

include hT in
omit [Nonempty I] in
theorem tendsto_z (i : I) (s : ℕ) :
    Tendsto (fun n => zR P F σ (Kv n) i (T n - (s + 1)) (s + 1)) atTop
      (𝓝 (z (σ i) (P.β i) (RL F L) (s + 1))) := by
  have hPH : ∀ n, PathHyp (σ i) (P.β i) (fun t => retG F (kPath P (Kv n) t)) k :=
    fun n => pathHyp_of H (fun t => kPath_mem H.base (hbox n) t) i
  have hPL : PathHyp (σ i) (P.β i) (RL F L) k := pathHyp_of H (L_mem H hbox hL) i
  set r := k ^ (1 / σ i)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (k_pos hPL).le _
  let f : ℕ → ℕ → ℝ := fun n k' =>
    if k' < T n - (s + 1) + 1 then
      prodRho (σ i) (P.β i) (fun t => retG F (kPath P (Kv n) t)) (s + 1) k' else 0
  have hf : ∀ n, zR P F σ (Kv n) i (T n - (s + 1)) (s + 1) = ∑' k', f n k' := by
    intro n
    rw [zR_eq_sum, tsum_eq_sum (s := range (T n - (s + 1) + 1))]
    · refine sum_congr rfl fun k' hk' => ?_
      simp only [f]
      split_ifs with h
      · rfl
      · exact absurd (mem_range.mp hk') h
    · intro k' hk'
      simp only [f]
      split_ifs with h
      · exact absurd (mem_range.mpr h) hk'
      · rfl
  simp only [hf]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k' => r ^ k')
    (summable_geometric_of_lt_one hr0 (r_lt_one hPL)) (fun k' => ?_) (Eventually.of_forall
      fun n k' => ?_)
  · refine (tendsto_prodRho H hbox hL i (s + 1) k').congr' ?_
    filter_upwards [hT.eventually_ge_atTop (k' + s + 1)] with n hn
    simp only [f]
    split_ifs with h
    · rfl
    · exact absurd (by omega : k' < T n - (s + 1) + 1) h
  · simp only [f]
    split_ifs
    · rw [Real.norm_of_nonneg (prodRho_nonneg (hPH n) _ _)]; exact prodRho_le (hPH n) _ _
    · simp only [norm_zero]; exact pow_nonneg hr0 _

include hT in
omit [Nonempty I] in
theorem tendsto_sF (i : I) (t : ℕ) :
    Tendsto (fun n => sF P F σ (Kv n) i t) atTop (𝓝 (sL P F σ L i t)) := by
  have hPL : PathHyp (σ i) (P.β i) (RL F L) k := pathHyp_of H (L_mem H hbox hL) i
  have hρ := tendsto_rhoR H hbox hL i (t + 1)
  have hz := tendsto_z H hT hbox hL i t
  have hnum := hρ.mul hz
  have hlim : sL P F σ L i t = rhoR P σ i (retG F (L (t + 1))) * z (σ i) (P.β i) (RL F L) (t + 1)
      / (1 + rhoR P σ i (retG F (L (t + 1))) * z (σ i) (P.β i) (RL F L) (t + 1)) := by
    have hr : rho (σ i) (P.β i) (RL F L) t = rhoR P σ i (retG F (L (t + 1))) := rho_eq L i t
    unfold sL sOpt
    rw [z_rec hPL t, hr]
  rw [hlim]
  have hpos : 0 < 1 + rhoR P σ i (retG F (L (t + 1))) * z (σ i) (P.β i) (RL F L) (t + 1) := by
    have := rhoR_pos H.base.reg σ i (retG_pos H.base (L_pos H hbox hL (t + 1)))
    have := z_pos hPL (t + 1)
    positivity
  exact (hnum.div (tendsto_const_nhds.add hnum) hpos.ne')

omit [Nonempty I] in
theorem sL_pos (i : I) (t : ℕ) : 0 < sL P F σ L i t :=
  (dated_crra_bellman (pathHyp_of H (L_mem H hbox hL) i) t one_pos).2.1

theorem xL_spec : ∀ t, (∀ i, 0 < xL P F σ L t i) ∧ ∑ i, xL P F σ L t i = 1
  | 0 => ⟨H.base.reg.x0_pos, H.base.reg.x0_sum⟩
  | t + 1 => by
      obtain ⟨hpos, hsum⟩ := xL_spec t
      have hS : 0 < ∑ j, sL P F σ L j t * xL P F σ L t j := by
        obtain ⟨j⟩ := (inferInstance : Nonempty I)
        exact lt_of_lt_of_le (mul_pos (sL_pos H hbox hL j t) (hpos j))
          (single_le_sum (fun j _ => (mul_pos (sL_pos H hbox hL j t) (hpos j)).le)
            (mem_univ j))
      refine ⟨fun i => div_pos (mul_pos (sL_pos H hbox hL i t) (hpos i)) hS, ?_⟩
      show ∑ i, sL P F σ L i t * xL P F σ L t i / ∑ j, sL P F σ L j t * xL P F σ L t j = 1
      rw [← sum_div, div_self hS.ne']

include hT in
theorem tendsto_xF : ∀ t i, Tendsto (fun n => xF P F σ (Kv n) t i) atTop (𝓝 (xL P F σ L t i))
  | 0, i => tendsto_const_nhds
  | t + 1, i => by
      have hS : 0 < ∑ j, sL P F σ L j t * xL P F σ L t j :=
        sum_pos (fun j _ => mul_pos (sL_pos H hbox hL j t) ((xL_spec H hbox hL t).1 j))
          univ_nonempty
      exact ((tendsto_sF H hT hbox hL i t).mul (tendsto_xF t i)).div
        (tendsto_finsetSum _ fun j _ => (tendsto_sF H hT hbox hL j t).mul (tendsto_xF t j))
        hS.ne'

include hT in
/-- **The limit of finite-horizon equilibria is an equilibrium (PROVED).** -/
theorem limit_is_equilibrium (hfix : ∀ n, Phi P F σ (Kv n) = Kv n) : IsInfEq P F σ m M L := by
  refine ⟨?_, L_mem H hbox hL, fun t => ?_⟩
  · have h0 : ∀ n, kPath P (Kv n) 0 = P.K0 := fun n => by simp [kPath]
    exact tendsto_nhds_unique (hL 0) (by simp only [h0]; exact tendsto_const_nhds)
  · have hres : Tendsto (fun n => F (kPath P (Kv n) t)) atTop (𝓝 (F (L t))) :=
      (((H.base.F_cont).continuousAt (Ioi_mem_nhds (L_pos H hbox hL t))).tendsto).comp
        (hL t)
    have hrhs : Tendsto (fun n => ∑ i, sF P F σ (Kv n) i t * (xF P F σ (Kv n) t i
        * F (kPath P (Kv n) t))) atTop
        (𝓝 (∑ i, sL P F σ L i t * (xL P F σ L t i * F (L t)))) :=
      tendsto_finsetSum _ fun i _ =>
        (tendsto_sF H hT hbox hL i t).mul ((tendsto_xF H hT hbox hL t i).mul hres)
    refine tendsto_nhds_unique (hL (t + 1)) (hrhs.congr' ?_)
    filter_upwards [hT.eventually_ge_atTop (t + 1)] with n hn
    exact (capital_law_of_fix H.base (hfix n) (by omega)).symm

end Limit

/-! ## Existence -/

variable [Nonempty I]

/-- **CRRA owners in equilibrium forever on the production core (PROVED).** -/
theorem crra_infinite_equilibrium {P : CanonicalPrimitives I κ J} {F : ℝ → ℝ} {σ : I → ℝ}
    {m M ρlo k : ℝ} (H : IHyp P F σ m M ρlo k) :
    ∃ L : ℕ → ℝ, IsInfEq P F σ m M L ∧
      (∀ t, (∀ i, 0 < xL P F σ L t i) ∧ ∑ i, xL P F σ L t i = 1) ∧
      (∀ i t W, 0 < W →
        IsGreatest (obj (σ i) (P.β i) (RL F L (t + 1)) one1 one1
            (hom (σ i) (Acoef (σ i) (P.β i) (RL F L) (t + 1))) W '' Ioo 0 1)
          (hom (σ i) (Acoef (σ i) (P.β i) (RL F L) t) W) ∧
        obj (σ i) (P.β i) (RL F L (t + 1)) one1 one1
            (hom (σ i) (Acoef (σ i) (P.β i) (RL F L) (t + 1))) W (sL P F σ L i t)
          = hom (σ i) (Acoef (σ i) (P.β i) (RL F L) t) W) := by
  have hex := fun T => fixed_point_exists H.base H.bot T
  choose Kv hbox hfix using hex
  have hMpos : 0 < M := lt_of_lt_of_le H.base.m_pos (le_trans H.base.m_le H.base.le_M)
  have hbd : ∀ T t, |kPath P (Kv T) t| ≤ M := fun T t => by
    have := kPath_mem H.base.toG (hbox T) t
    rw [abs_le]; constructor <;> linarith [H.base.m_pos, this.1, this.2]
  obtain ⟨φ, L, hφ, hL⟩ := StochasticCRRAInfinite.diagonal_subsequence hbd
  have hT : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hboxφ : ∀ n, Kv (φ n) ∈ box (φ n) m M := fun n => hbox (φ n)
  have hfixφ : ∀ n, Phi P F σ (Kv (φ n)) = Kv (φ n) := fun n => hfix (φ n)
  have hEq := limit_is_equilibrium (Kv := fun n => Kv (φ n)) H.toR hT hboxφ hL hfixφ
  refine ⟨L, hEq, xL_spec H.toR hboxφ hL, fun i t W hW => ?_⟩
  obtain ⟨hG, -, -, hval⟩ := dated_crra_bellman (pathHyp_of H.toR (L_mem H.toR hboxφ hL) i) t hW
  exact ⟨hG, hval⟩


end CompleteLoopCRRAGeneric

#print axioms CompleteLoopCRRAGeneric.CBase.toG
#print axioms CompleteLoopCRRAGeneric.retG_pos
#print axioms CompleteLoopCRRAGeneric.retG_contOn
#print axioms CompleteLoopCRRAGeneric.rhoR_pos
#print axioms CompleteLoopCRRAGeneric.kPath_mem
#print axioms CompleteLoopCRRAGeneric.kPath_pos
#print axioms CompleteLoopCRRAGeneric.ret_range
#print axioms CompleteLoopCRRAGeneric.rho_ge
#print axioms CompleteLoopCRRAGeneric.zR_ge_one
#print axioms CompleteLoopCRRAGeneric.sF_bounds
#print axioms CompleteLoopCRRAGeneric.xF_spec
#print axioms CompleteLoopCRRAGeneric.SF_bounds
#print axioms CompleteLoopCRRAGeneric.Phi_mem
#print axioms CompleteLoopCRRAGeneric.rhoR_contOn
#print axioms CompleteLoopCRRAGeneric.kPath_cont
#print axioms CompleteLoopCRRAGeneric.comp_kPath
#print axioms CompleteLoopCRRAGeneric.rho_contOn
#print axioms CompleteLoopCRRAGeneric.zR_contOn
#print axioms CompleteLoopCRRAGeneric.sF_contOn
#print axioms CompleteLoopCRRAGeneric.xF_contOn
#print axioms CompleteLoopCRRAGeneric.Phi_contOn
#print axioms CompleteLoopCRRAGeneric.fixed_point_exists
#print axioms CompleteLoopCRRAGeneric.crra_production_equilibrium
#print axioms CompleteLoopCRRAGeneric.IHyp.toR
#print axioms CompleteLoopCRRAGeneric.ret_range_band
#print axioms CompleteLoopCRRAGeneric.pathHyp_of
#print axioms CompleteLoopCRRAGeneric.rho_eq
#print axioms CompleteLoopCRRAGeneric.zR_eq_sum
#print axioms CompleteLoopCRRAGeneric.capital_law_of_fix
#print axioms CompleteLoopCRRAGeneric.L_mem
#print axioms CompleteLoopCRRAGeneric.L_pos
#print axioms CompleteLoopCRRAGeneric.tendsto_rhoR
#print axioms CompleteLoopCRRAGeneric.tendsto_prodRho
#print axioms CompleteLoopCRRAGeneric.tendsto_z
#print axioms CompleteLoopCRRAGeneric.tendsto_sF
#print axioms CompleteLoopCRRAGeneric.sL_pos
#print axioms CompleteLoopCRRAGeneric.xL_spec
#print axioms CompleteLoopCRRAGeneric.tendsto_xF
#print axioms CompleteLoopCRRAGeneric.limit_is_equilibrium
#print axioms CompleteLoopCRRAGeneric.crra_infinite_equilibrium
