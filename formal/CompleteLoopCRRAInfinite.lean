/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopCRRAProduction
import StochasticCRRAInfinite

/-!
# CRRA owners in equilibrium forever on the production core

**Status: PROVED.**

`CompleteLoopCRRAProduction` gives an equilibrium at every finite horizon.
This file takes the limit. The capital paths of the finite-horizon
equilibria lie in the band `[m, M]`; the base's diagonal subsequence
(`StochasticCRRAInfinite.diagonal_subsequence`, Stage 1278 line) gives a
subsequence converging at every date. Along it each owner's value
coefficient, a sum of products of discount factors, converges by
Tannery's theorem (`tendsto_tsum_of_dominated_convergence`) with the
geometric bound of `CompleteLoopCRRADated`, so saving fractions, shares
and the capital law pass to the limit.

- `limit_is_equilibrium` (**PROVED**): any date-wise limit of
  finite-horizon equilibria, with horizons going to infinity, is an
  infinite-horizon equilibrium (`IsInfEq`).
- `crra_infinite_equilibrium` (**PROVED**): under `IHyp` an
  infinite-horizon equilibrium exists: capital in `[m, M]` from `K0`;
  the capital law with every owner saving `sOpt`, the infinite-horizon
  CRRA optimum at the equilibrium returns (`dated_crra_bellman` at every
  date); shares positive and summing to one; the compute market clears
  at every date (B1).
- `crra_slack` (**PROVED**): when demand at unit cost fits capacity at the
  band's top, the compute market clears at unit cost with the quantity the
  output formula uses. Without that condition the price can rise above
  unit cost and output would have to use rationed compute, which is not
  built. `crra_slack_witness`: capacity 64.
- `crra_infinite_witness`: `witY` with `σ = 2`, band `[1/64, 512]`.
- `crra_infinite_fails_without_bot_NEGATIVE`: patience `1/16` for both
  owners, band `[64, 512]`. Every condition but the lower band holds,
  and no infinite-horizon equilibrium stays in the band.
-/

namespace CompleteLoopCRRAInfinite

open Filter Topology Finset Set
open CompleteLoopProduction CompleteLoopCRRADated CRRAValueIteration CompleteLoopJoins
  CompleteLoopCRRAProduction
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  EndogenousLoopKappa CompleteLoopCore

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## The infinite-horizon objects -/

/-- The return path along a capital path. -/
noncomputable def RL (P : CanonicalPrimitives I κ J) (L : ℕ → ℝ) : ℕ → ℝ := fun t => retK P (L t)

/-- Owner `i`'s infinite-horizon saving fraction at date `t`. -/
noncomputable def sL (P : CanonicalPrimitives I κ J) (σ : I → ℝ) (L : ℕ → ℝ) (i : I) (t : ℕ) :
    ℝ :=
  sOpt (σ i) (P.β i) (RL P L) t

/-- Shares along the infinite-horizon path. -/
noncomputable def xL (P : CanonicalPrimitives I κ J) (σ : I → ℝ) (L : ℕ → ℝ) : ℕ → I → ℝ
  | 0 => P.x0
  | t + 1 => fun i => sL P σ L i t * xL P σ L t i / ∑ j, sL P σ L j t * xL P σ L t j

/-- **An infinite-horizon equilibrium capital path.** -/
def IsInfEq (P : CanonicalPrimitives I κ J) (σ : I → ℝ) (m M : ℝ) (L : ℕ → ℝ) : Prop :=
  L 0 = P.K0 ∧ (∀ t, L t ∈ Icc m M) ∧
  ∀ t, L (t + 1) = ∑ i, sL P σ L i t * (xL P σ L t i * res P (L t))

/-- **The conditions.** The finite-horizon conditions, plus a uniform
bound `k < 1` on discounted factors over the band's returns. -/
structure IHyp (P : CanonicalPrimitives I κ J) (σ : I → ℝ) (m M ρlo k : ℝ) : Prop where
  base : CBase P σ m M ρlo
  bot : Bot P m ρlo
  k_lt_one : k < 1
  hk : ∀ i R, retK P M ≤ R → R ≤ retK P m → P.β i * R ^ (1 - σ i) ≤ k

section Hyp

variable {P : CanonicalPrimitives I κ J} {σ : I → ℝ} {m M ρlo k : ℝ}

theorem ret_range_band (H : CBase P σ m M ρlo) {K : ℝ} (hK : K ∈ Icc m M) :
    retK P M ≤ retK P K ∧ retK P K ≤ retK P m :=
  ⟨retK_anti H.reg H.αγ (lt_of_lt_of_le H.m_pos hK.1) hK.2, retK_anti H.reg H.αγ H.m_pos hK.1⟩

/-- Every capital path in the band gives each owner a return path meeting
`CompleteLoopCRRADated.PathHyp`. -/
theorem pathHyp_of (H : IHyp P σ m M ρlo k) {Kp : ℕ → ℝ} (hK : ∀ t, Kp t ∈ Icc m M) (i : I) :
    PathHyp (σ i) (P.β i) (fun t => retK P (Kp t)) k where
  σ_pos := H.base.σ_pos i
  σ_ne_one := H.base.σ_ne_one i
  β_pos := H.base.reg.β_pos i
  R_pos := fun t => retK_pos H.base.reg (lt_of_lt_of_le H.base.m_pos (hK t).1)
  k_lt_one := H.k_lt_one
  bound := fun t => H.hk i _ (ret_range_band H.base (hK (t + 1))).1 (ret_range_band H.base (hK (t + 1))).2

omit [Fintype I] [Fintype J] in
theorem rho_eq (Kp : ℕ → ℝ) (i : I) (t : ℕ) :
    rho (σ i) (P.β i) (fun s => retK P (Kp s)) t = rhoR P σ i (retK P (Kp (t + 1))) := by
  unfold rho rhoR; rw [kapT_eq]

end Hyp

/-! ## Finite-horizon coefficients as finite sums -/

omit [Fintype I] [Fintype J] in
theorem zR_eq_sum (P : CanonicalPrimitives I κ J) (σ : I → ℝ) {T : ℕ} (Kv : Fin T → ℝ) (i : I) :
    ∀ n t, zR P σ Kv i n t
      = ∑ k ∈ range (n + 1), prodRho (σ i) (P.β i) (fun s => retK P (kPath P Kv s)) t k
  | 0, t => by simp [zR, prodRho]
  | n + 1, t => by
      rw [sum_range_succ', zR, zR_eq_sum P σ Kv i n (t + 1), mul_sum]
      simp only [prodRho_succ, rho_eq]
      simp [prodRho, add_comm]

/-! ## The limit -/

section Limit

variable {P : CanonicalPrimitives I κ J} {σ : I → ℝ} {m M ρlo k : ℝ}

theorem capital_law_of_fix [Nonempty I] (_H : CBase P σ m M ρlo) {T : ℕ} {Kv : Fin T → ℝ}
    (hfix : Phi P σ Kv = Kv) {t : ℕ} (ht : t < T) :
    kPath P Kv (t + 1) = ∑ i, sF P σ Kv i t * (xF P σ Kv t i * res P (kPath P Kv t)) := by
  have e : kPath P Kv (t + 1) = Kv ⟨t, ht⟩ := by simp [kPath, show t + 1 ≤ T by omega]
  rw [e, ← congrFun hfix ⟨t, ht⟩]
  show SF P σ Kv t * res P (kPath P Kv t) = _
  unfold SF
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

variable [Nonempty I] (H : IHyp P σ m M ρlo k) {T : ℕ → ℕ} (hT : Tendsto T atTop atTop)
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
    Tendsto (fun n => rhoR P σ i (retK P (kPath P (Kv n) s))) atTop
      (𝓝 (rhoR P σ i (retK P (L s)))) := by
  have hc : ContinuousOn (fun K => rhoR P σ i (retK P K)) (Ioi 0) :=
    (rhoR_contOn H.base.reg σ i).comp (retK_contOn H.base.reg)
      fun K hK => mem_Ioi.mpr (retK_pos H.base.reg hK)
  exact ((hc.continuousAt (Ioi_mem_nhds (L_pos H hbox hL s))).tendsto).comp (hL s)

omit [Nonempty I] in
theorem tendsto_prodRho (i : I) (t k' : ℕ) :
    Tendsto (fun n => prodRho (σ i) (P.β i) (fun s => retK P (kPath P (Kv n) s)) t k') atTop
      (𝓝 (prodRho (σ i) (P.β i) (RL P L) t k')) := by
  unfold prodRho
  refine tendsto_finsetProd _ fun j _ => ?_
  rw [show rho (σ i) (P.β i) (RL P L) (t + j) = rhoR P σ i (retK P (L (t + j + 1))) from
    rho_eq L i (t + j)]
  simp only [rho_eq]
  exact tendsto_rhoR H hbox hL i (t + j + 1)

include hT in
omit [Nonempty I] in
theorem tendsto_z (i : I) (s : ℕ) :
    Tendsto (fun n => zR P σ (Kv n) i (T n - (s + 1)) (s + 1)) atTop
      (𝓝 (z (σ i) (P.β i) (RL P L) (s + 1))) := by
  have hPH : ∀ n, PathHyp (σ i) (P.β i) (fun t => retK P (kPath P (Kv n) t)) k :=
    fun n => pathHyp_of H (fun t => kPath_mem H.base (hbox n) t) i
  have hPL : PathHyp (σ i) (P.β i) (RL P L) k := pathHyp_of H (L_mem H hbox hL) i
  set r := k ^ (1 / σ i)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (k_pos hPL).le _
  let f : ℕ → ℕ → ℝ := fun n k' =>
    if k' < T n - (s + 1) + 1 then
      prodRho (σ i) (P.β i) (fun t => retK P (kPath P (Kv n) t)) (s + 1) k' else 0
  have hf : ∀ n, zR P σ (Kv n) i (T n - (s + 1)) (s + 1) = ∑' k', f n k' := by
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
    Tendsto (fun n => sF P σ (Kv n) i t) atTop (𝓝 (sL P σ L i t)) := by
  have hPL : PathHyp (σ i) (P.β i) (RL P L) k := pathHyp_of H (L_mem H hbox hL) i
  have hρ := tendsto_rhoR H hbox hL i (t + 1)
  have hz := tendsto_z H hT hbox hL i t
  have hnum := hρ.mul hz
  have hlim : sL P σ L i t = rhoR P σ i (retK P (L (t + 1))) * z (σ i) (P.β i) (RL P L) (t + 1)
      / (1 + rhoR P σ i (retK P (L (t + 1))) * z (σ i) (P.β i) (RL P L) (t + 1)) := by
    have hr : rho (σ i) (P.β i) (RL P L) t = rhoR P σ i (retK P (L (t + 1))) := rho_eq L i t
    unfold sL sOpt
    rw [z_rec hPL t, hr]
  rw [hlim]
  have hpos : 0 < 1 + rhoR P σ i (retK P (L (t + 1))) * z (σ i) (P.β i) (RL P L) (t + 1) := by
    have := rhoR_pos H.base.reg σ i (retK_pos H.base.reg (L_pos H hbox hL (t + 1)))
    have := z_pos hPL (t + 1)
    positivity
  exact (hnum.div (tendsto_const_nhds.add hnum) hpos.ne')

omit [Nonempty I] in
theorem sL_pos (i : I) (t : ℕ) : 0 < sL P σ L i t :=
  (dated_crra_bellman (pathHyp_of H (L_mem H hbox hL) i) t one_pos).2.1

theorem xL_spec : ∀ t, (∀ i, 0 < xL P σ L t i) ∧ ∑ i, xL P σ L t i = 1
  | 0 => ⟨H.base.reg.x0_pos, H.base.reg.x0_sum⟩
  | t + 1 => by
      obtain ⟨hpos, hsum⟩ := xL_spec t
      have hS : 0 < ∑ j, sL P σ L j t * xL P σ L t j := by
        obtain ⟨j⟩ := (inferInstance : Nonempty I)
        exact lt_of_lt_of_le (mul_pos (sL_pos H hbox hL j t) (hpos j))
          (single_le_sum (fun j _ => (mul_pos (sL_pos H hbox hL j t) (hpos j)).le)
            (mem_univ j))
      refine ⟨fun i => div_pos (mul_pos (sL_pos H hbox hL i t) (hpos i)) hS, ?_⟩
      show ∑ i, sL P σ L i t * xL P σ L t i / ∑ j, sL P σ L j t * xL P σ L t j = 1
      rw [← sum_div, div_self hS.ne']

include hT in
theorem tendsto_xF : ∀ t i, Tendsto (fun n => xF P σ (Kv n) t i) atTop (𝓝 (xL P σ L t i))
  | 0, i => tendsto_const_nhds
  | t + 1, i => by
      have hS : 0 < ∑ j, sL P σ L j t * xL P σ L t j :=
        sum_pos (fun j _ => mul_pos (sL_pos H hbox hL j t) ((xL_spec H hbox hL t).1 j))
          univ_nonempty
      exact ((tendsto_sF H hT hbox hL i t).mul (tendsto_xF t i)).div
        (tendsto_finsetSum _ fun j _ => (tendsto_sF H hT hbox hL j t).mul (tendsto_xF t j))
        hS.ne'

include hT in
/-- **The limit of finite-horizon equilibria is an equilibrium (PROVED).** -/
theorem limit_is_equilibrium (hfix : ∀ n, Phi P σ (Kv n) = Kv n) : IsInfEq P σ m M L := by
  refine ⟨?_, L_mem H hbox hL, fun t => ?_⟩
  · have h0 : ∀ n, kPath P (Kv n) 0 = P.K0 := fun n => by simp [kPath]
    exact tendsto_nhds_unique (hL 0) (by simp only [h0]; exact tendsto_const_nhds)
  · have hres : Tendsto (fun n => res P (kPath P (Kv n) t)) atTop (𝓝 (res P (L t))) :=
      (((res_contOn H.base.reg).continuousAt (Ioi_mem_nhds (L_pos H hbox hL t))).tendsto).comp
        (hL t)
    have hrhs : Tendsto (fun n => ∑ i, sF P σ (Kv n) i t * (xF P σ (Kv n) t i
        * res P (kPath P (Kv n) t))) atTop
        (𝓝 (∑ i, sL P σ L i t * (xL P σ L t i * res P (L t)))) :=
      tendsto_finsetSum _ fun i _ =>
        (tendsto_sF H hT hbox hL i t).mul ((tendsto_xF H hT hbox hL t i).mul hres)
    refine tendsto_nhds_unique (hL (t + 1)) (hrhs.congr' ?_)
    filter_upwards [hT.eventually_ge_atTop (t + 1)] with n hn
    exact (capital_law_of_fix H.base (hfix n) (by omega)).symm

end Limit

/-! ## Existence -/

variable [Nonempty I]

/-- **CRRA owners in equilibrium forever on the production core (PROVED).** -/
theorem crra_infinite_equilibrium [DecidableEq J] {P : CanonicalPrimitives I κ J} {σ : I → ℝ}
    {m M ρlo k : ℝ} (H : IHyp P σ m M ρlo k) :
    ∃ L : ℕ → ℝ, IsInfEq P σ m M L ∧
      (∀ t, (∀ i, 0 < xL P σ L t i) ∧ ∑ i, xL P σ L t i = 1) ∧
      (∀ i t W, 0 < W →
        IsGreatest (obj (σ i) (P.β i) (RL P L (t + 1)) one1 one1
            (hom (σ i) (Acoef (σ i) (P.β i) (RL P L) (t + 1))) W '' Ioo 0 1)
          (hom (σ i) (Acoef (σ i) (P.β i) (RL P L) t) W) ∧
        obj (σ i) (P.β i) (RL P L (t + 1)) one1 one1
            (hom (σ i) (Acoef (σ i) (P.β i) (RL P L) (t + 1))) W (sL P σ L i t)
          = hom (σ i) (Acoef (σ i) (P.β i) (RL P L) t) W) ∧
      (∀ t, ClearsAt P (L t) (clearPC P (L t)).1 (clearPC P (L t)).2) := by
  have hex := fun T => fixed_point_exists H.base H.bot T
  choose Kv hbox hfix using hex
  have hMpos : 0 < M := lt_of_lt_of_le H.base.m_pos (le_trans H.base.m_le H.base.le_M)
  have hbd : ∀ T t, |kPath P (Kv T) t| ≤ M := fun T t => by
    have := kPath_mem H.base (hbox T) t
    rw [abs_le]; constructor <;> linarith [H.base.m_pos, this.1, this.2]
  obtain ⟨φ, L, hφ, hL⟩ := StochasticCRRAInfinite.diagonal_subsequence hbd
  have hT : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hboxφ : ∀ n, Kv (φ n) ∈ box (φ n) m M := fun n => hbox (φ n)
  have hfixφ : ∀ n, Phi P σ (Kv (φ n)) = Kv (φ n) := fun n => hfix (φ n)
  have hEq := limit_is_equilibrium (Kv := fun n => Kv (φ n)) H hT hboxφ hL hfixφ
  refine ⟨L, hEq, xL_spec H hboxφ hL, fun i t W hW => ?_, fun t =>
    (clearing_at H.base.reg (L_pos H hboxφ hL t)).1⟩
  obtain ⟨hG, -, -, hval⟩ := dated_crra_bellman (pathHyp_of H (L_mem H hboxφ hL) i) t hW
  exact ⟨hG, hval⟩

/-! ## Witness and NEGATIVE -/

/-- **Witness.** The production witness with `σ = 2`, band `[1/64, 512]`,
`ρlo = 1/16`, `k = 1/2`. -/
theorem crra_infinite_witness :
    IHyp witY (fun _ => 2) (1 / 64) 512 (1 / 16) (1 / 2) ∧
    ∃ L, IsInfEq witY (fun _ => 2) (1 / 64) 512 L := by
  have hB := (crra_production_witness 0).1
  have hbot := (crra_production_witness 0).2.1
  have H : IHyp witY (fun _ => 2) (1 / 64) 512 (1 / 16) (1 / 2) :=
    ⟨hB, hbot, by norm_num, fun i R hR1 _ => by
      rw [witY_retM] at hR1
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
      have := wit_beta_le i
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      nlinarith⟩
  obtain ⟨L, hL, -⟩ := crra_infinite_equilibrium (J := Fin 1) H
  exact ⟨H, L, hL⟩

/-- The patience-`1/16` economy. -/
noncomputable def witB : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { witY with β := fun _ => 1 / 16 }

theorem witB_regular : Regular witB :=
  { witY_regular with β_pos := fun _ => by norm_num [witB] }

theorem witB_res (K : ℝ) : res witB K = res witY K := rfl

theorem witB_ret (K : ℝ) : retK witB K = retK witY K := rfl

theorem witB_rho {R : ℝ} (i : Fin 2) :
    rhoR witB (fun _ => 2) i R = (1 / 16 * R⁻¹) ^ (1 / 2 : ℝ) := by
  unfold rhoR
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
  rfl

theorem witB_base : CBase witB (fun _ => 2) 64 512 (1 / 8) where
  reg := witB_regular
  αγ := by norm_num [witB, witY]
  σ_pos := fun _ => by norm_num
  σ_ne_one := fun _ => by norm_num
  m_pos := by norm_num
  m_le := by norm_num [witB, witY]
  le_M := by norm_num [witB, witY]
  top := by rw [witB_res, witY_res (by norm_num), rpow_two_thirds_512]; norm_num
  ρlo_pos := by norm_num
  hk := fun i R hR1 _ => by
    rw [witB_ret, witY_retM] at hR1
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    show (1 / 16 : ℝ) * R⁻¹ < 1
    nlinarith [inv_pos.mpr (lt_of_lt_of_le one_pos hR1)]
  hρ := fun i R _ hR2 => by
    rw [witB_ret, witY_ret64] at hR2
    have hR : 0 < R := by
      have h1 := (show retK witB 512 ≤ R from ‹_›)
      rw [witB_ret, witY_retM] at h1; linarith
    rw [witB_rho]
    have h1 : (1 / 64 : ℝ) ≤ 1 / 16 * R⁻¹ := by
      rw [show (1 / 16 : ℝ) * R⁻¹ = 1 / (16 * R) by field_simp]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    calc (1 / 8 : ℝ) = (1 / 64) ^ (1 / 2 : ℝ) := by
          rw [show (1 / 64 : ℝ) = (1 / 8) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h1 (by norm_num)

/-- **NEGATIVE (drops the lower band).** With patience `1/16` for both
owners and band `[64, 512]`, every `CBase` condition and the uniform
factor bound `k = 1/16 < 1` hold, the lower band fails, and no
infinite-horizon equilibrium stays in the band: owners save at most a
quarter of resources, so date-one capital is at most `32`. -/
theorem crra_infinite_fails_without_bot_NEGATIVE :
    CBase witB (fun _ => 2) 64 512 (1 / 8) ∧ ¬ CompleteLoopCRRAProduction.Bot witB 64 (1 / 8) ∧
    (∀ i R, retK witB 512 ≤ R → R ≤ retK witB 64 → witB.β i * R ^ (1 - (2 : ℝ)) ≤ 1 / 16) ∧
    ¬ ∃ L, IsInfEq witB (fun _ => 2) 64 512 L := by
  have hk : ∀ i R, retK witB 512 ≤ R → R ≤ retK witB 64 →
      witB.β i * R ^ (1 - (2 : ℝ)) ≤ 1 / 16 := fun i R hR1 _ => by
    rw [witB_ret, witY_retM] at hR1
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    show (1 / 16 : ℝ) * R⁻¹ ≤ 1 / 16
    nlinarith
  refine ⟨witB_base, ?_, hk, ?_⟩
  · unfold CompleteLoopCRRAProduction.Bot; rw [witB_res, witY_res (by norm_num), rpow64]; norm_num
  · rintro ⟨L, hL0, hLm, hlaw⟩
    have hPH : ∀ i, PathHyp (2 : ℝ) (witB.β i) (RL witB L) (1 / 16) := fun i =>
      ⟨by norm_num, by norm_num, by norm_num [witB],
        fun t => retK_pos witB_regular (lt_of_lt_of_le (by norm_num) (hLm t).1), by norm_num,
        fun t => hk i _ (ret_range_band witB_base (hLm (t + 1))).1 (ret_range_band witB_base (hLm (t + 1))).2⟩
    have hs : ∀ i, sL witB (fun _ => 2) L i 0 ≤ 1 / 4 := by
      intro i
      have hz := (z_bounds (hPH i) 0).2
      have hz1 := z_pos (hPH i) 0
      have hr : (1 / 16 : ℝ) ^ (1 / (2 : ℝ)) = 1 / 4 := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hr] at hz
      unfold sL sOpt
      have e : rho 2 (witB.β i) (RL witB L) 0 * z 2 (witB.β i) (RL witB L) 1
          = z 2 (witB.β i) (RL witB L) 0 - 1 := by rw [z_rec (hPH i) 0]; ring
      show rho 2 (witB.β i) (RL witB L) 0 * z 2 (witB.β i) (RL witB L) (0 + 1)
        / z 2 (witB.β i) (RL witB L) 0 ≤ 1 / 4
      rw [e, div_le_iff₀ hz1]
      norm_num at hz
      linarith
    obtain ⟨hxpos, hxsum⟩ : (∀ i, 0 < xL witB (fun _ => 2) L 0 i) ∧
        ∑ i, xL witB (fun _ => 2) L 0 i = 1 := ⟨witB_regular.x0_pos, witB_regular.x0_sum⟩
    have h1 := hlaw 0
    change L 1 = _ at h1
    rw [hL0, witB_res, show witB.K0 = 64 from rfl, witY_res (by norm_num), rpow64] at h1
    have hle : ∑ i, sL witB (fun _ => 2) L i 0 * (xL witB (fun _ => 2) L 0 i * (8 * 16))
        ≤ ∑ i, 1 / 4 * (xL witB (fun _ => 2) L 0 i * (8 * 16)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs i) (by nlinarith [hxpos i])
    have hval : ∑ i, 1 / 4 * (xL witB (fun _ => 2) L 0 i * (8 * 16)) = 32 := by
      rw [← mul_sum, ← sum_mul, hxsum]; norm_num
    have hL1 : L 1 ≤ 32 := by rw [h1]; exact hle.trans hval.le
    have := (hLm 1).1
    linarith

/-! ## The compute leg agrees with output when capacity has room -/

omit [Nonempty I] in
/-- **Slack compute along the equilibrium (PROVED).** If demand at unit
cost fits capacity at the band's top, then at every date the compute
market clears at unit cost with quantity `computeAt`, the compute the
production core's output uses. Without this condition the clearing
price can exceed unit cost and output would have to use rationed compute
(not built here). -/
theorem crra_slack [DecidableEq J] {P : CanonicalPrimitives I κ J} {σ : I → ℝ}
    {m M ρlo k : ℝ} (H : IHyp P σ m M ρlo k) (hD : DemandAtBand P M) {L : ℕ → ℝ}
    (hL : IsInfEq P σ m M L) (t : ℕ) :
    (clearPC P (L t)).1 = uc P ∧ (clearPC P (L t)).2 = computeAt P (L t) := by
  have hpos : 0 < L t := lt_of_lt_of_le H.base.m_pos (hL.2.1 t).1
  have hfit : FirmOptimalComputeDemand.Cstar P.A P.α P.γ (L t) P.Lbar (uc P) ≤ ∑ j, P.cap j :=
    le_trans (cstar_mono_K H.base.reg.A_pos.le H.base.reg.α_pos.le H.base.reg.γ_pos.le
      H.base.reg.γ_lt_one H.base.reg.Lbar_pos.le H.base.reg.unitCost_pos hpos.le (hL.2.1 t).2) hD
  obtain ⟨hc, -, hiff, -, -⟩ := clearing_at H.base.reg hpos
  have hp : (clearPC P (L t)).1 = uc P := hiff.mpr hfit
  refine ⟨hp, ?_⟩
  obtain ⟨w, r, cons, invG, Mh, x, h⟩ := hc
  rw [h.firm_optimal, hp]
  rfl

/-- The production witness with capacity `64`, enough for the band's top. -/
noncomputable def witY64 : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { witY with cap := fun _ => 64 }

theorem witY64_regular : Regular witY64 :=
  { witY_regular with
    cap_nonneg := fun _ => by norm_num [witY64]
    cap_pos := by norm_num [witY64] }

/-- **Witness with slack compute.** With capacity `64` every condition
holds, demand at unit cost fits capacity at the top of the band
`[1/64, 512]`, and an infinite-horizon equilibrium exists on which the
compute market clears at unit cost at every date. -/
theorem crra_slack_witness :
    IHyp witY64 (fun _ => 2) (1 / 64) 512 (1 / 16) (1 / 2) ∧ DemandAtBand witY64 512 ∧
    ∃ L, IsInfEq witY64 (fun _ => 2) (1 / 64) 512 L ∧
      ∀ t, (clearPC witY64 (L t)).1 = uc witY64 ∧
        (clearPC witY64 (L t)).2 = computeAt witY64 (L t) := by
  have hW := crra_infinite_witness.1
  have H : IHyp witY64 (fun _ => 2) (1 / 64) 512 (1 / 16) (1 / 2) :=
    { base := { hW.base with reg := witY64_regular }
      bot := hW.bot
      k_lt_one := hW.k_lt_one
      hk := hW.hk }
  have hD : DemandAtBand witY64 512 := by
    have h := witY_compute (K := 512) (by norm_num)
    rw [rpow_two_thirds_512] at h
    unfold DemandAtBand
    show computeAt witY 512 ≤ _
    rw [h]
    norm_num [witY64]
  obtain ⟨L, hL, -⟩ := crra_infinite_equilibrium (J := Fin 1) H
  exact ⟨H, hD, L, hL, crra_slack H hD hL⟩

end CompleteLoopCRRAInfinite

#print axioms CompleteLoopCRRAInfinite.ret_range_band
#print axioms CompleteLoopCRRAInfinite.pathHyp_of
#print axioms CompleteLoopCRRAInfinite.rho_eq
#print axioms CompleteLoopCRRAInfinite.zR_eq_sum
#print axioms CompleteLoopCRRAInfinite.capital_law_of_fix
#print axioms CompleteLoopCRRAInfinite.L_mem
#print axioms CompleteLoopCRRAInfinite.L_pos
#print axioms CompleteLoopCRRAInfinite.tendsto_rhoR
#print axioms CompleteLoopCRRAInfinite.tendsto_prodRho
#print axioms CompleteLoopCRRAInfinite.tendsto_z
#print axioms CompleteLoopCRRAInfinite.tendsto_sF
#print axioms CompleteLoopCRRAInfinite.sL_pos
#print axioms CompleteLoopCRRAInfinite.xL_spec
#print axioms CompleteLoopCRRAInfinite.tendsto_xF
#print axioms CompleteLoopCRRAInfinite.limit_is_equilibrium
#print axioms CompleteLoopCRRAInfinite.crra_infinite_equilibrium
#print axioms CompleteLoopCRRAInfinite.crra_infinite_witness
#print axioms CompleteLoopCRRAInfinite.witB_regular
#print axioms CompleteLoopCRRAInfinite.witB_res
#print axioms CompleteLoopCRRAInfinite.witB_ret
#print axioms CompleteLoopCRRAInfinite.witB_rho
#print axioms CompleteLoopCRRAInfinite.witB_base
#print axioms CompleteLoopCRRAInfinite.crra_infinite_fails_without_bot_NEGATIVE
#print axioms CompleteLoopCRRAInfinite.crra_slack
#print axioms CompleteLoopCRRAInfinite.witY64_regular
#print axioms CompleteLoopCRRAInfinite.crra_slack_witness
