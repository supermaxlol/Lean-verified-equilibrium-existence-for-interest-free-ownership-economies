/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GeneralOwnershipEconomy
import CompleteLoopVoteTreeWitness

/-!
# Canonical embedding of the calibrated macro-compute core into the General Theory

Roadmap: `docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`, Module 6 (`CanonicalCoreEmbedding`).

`GeneralOwnershipEconomy` proves dynamic multi-good, multi-sector productive-ownership equilibrium existence under general structural axioms (continuous, globally concave, strictly monotone utilities; compact convex sector net-output sets containing inaction; continuous monotone bounded depreciation operators; and simplex ownership shares without primitive loan contracts).

To connect the 2,109-module calibrated macro-compute library (`CompleteLoop*` and `Core*`) directly to the general axiomatic theory, this module constructs an explicit functor `coreToGeneral` mapping **any** core `VData I κ J` satisfying `VoteBase D lbar` into a valid `GeneralOwnership.Economy`:

1. **Tangent-extended CRRA preferences (`tangentExt`)**: `CompleteLoopTreeRange.flat` flattens CRRA horizontally below a floor `d > 0`, which creates a convex kink at `d`. Here `tangentExt σ d` extends `crraUtility σ` below `d > 0` along its exact supporting tangent `u(d) + d^(-σ) (c - d)`. Using `crra_supergradient_general`, we prove `tangentExt σ d` is globally continuous (`tangentExt_continuous`), globally strictly increasing (`tangentExt_strictMono`), globally concave on all of `ℝ` (`tangentExt_concave`), and **identical** to `crraUtility σ` on `[d, ∞)` (`tangentExt_eq`).
2. **Core production, ownership, and wear (`coreToGeneral`)**: Maps `D`'s household discounts `D.P.β i`, curvatures `D.σ i > 1`, ownership shares `D.x0 i`, production capacity `D.prod.Y (capTot D.P) D.P.K0 > 0`, capital stock `D.P.K0`, and capital survival factor `1 - D.P.δ ∈ (0, 1)` into `GeneralOwnership.Economy (Fin 1) I (Fin 1) T`.
3. **Headline embedding theorem (`complete_loop_embeds_in_general_theory`)**: Every `VoteBase D lbar` core economy satisfies all structural axioms of `GeneralOwnership.Economy`, agrees identically with true discounted CRRA utility on all paths above floor `d`, and admits a general productive-ownership equilibrium with strictly positive enterprise claim price `0 < q 0`, exact dividend exhaustion `∑ i, div i 0 = q 0`, and exact core depreciation recursion `s (t + 1) = (1 - D.P.δ) * s t`.
4. **Calibrated yearly witness (`yearly_core_embedding_witness`)**: Applies `complete_loop_embeds_in_general_theory` by name to `CompleteLoopVoteTreeWitness.yearD_base` at horizon `T = 2`.
5. **Sharpness (`flat_horizontal_not_concave_NEGATIVE`)**: Shows why horizontal flattening (`max c d`) violates global concavity on `ℝ`, confirming that tangent extension at `d > 0` is mathematically required for global `ConcaveOn ℝ Set.univ`.
-/

noncomputable section

open Finset BigOperators Topology
open DatedJointExistence CompleteLoopProduction CompleteLoopRationed CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTreeWitness CrraGeneralSigma GeneralOwnership

namespace CanonicalCoreEmbedding

/-! ## 1. Globally concave tangent extension of CRRA utility -/

/-- Tangent extension of `crraUtility σ` below consumption floor `d > 0`: coincides with true CRRA utility for `c ≥ d` and continues linearly with slope `d ^ (-σ)` for `c < d`. -/
def tangentExt (σ d c : ℝ) : ℝ :=
  crraUtility σ (max c d) + d ^ (-σ) * min (c - d) 0

theorem tangentExt_eq {σ d c : ℝ} (hc : d ≤ c) :
    tangentExt σ d c = crraUtility σ c := by
  unfold tangentExt
  rw [max_eq_left hc, min_eq_right (sub_nonneg.2 hc), mul_zero, add_zero]

theorem tangentExt_lt {σ d c : ℝ} (hc : c < d) :
    tangentExt σ d c = crraUtility σ d + d ^ (-σ) * (c - d) := by
  unfold tangentExt
  rw [max_eq_right hc.le, min_eq_left (sub_nonpos.2 hc.le)]

theorem tangentExt_continuous {σ d : ℝ} (hd : 0 < d) :
    Continuous (tangentExt σ d) := by
  unfold tangentExt
  have h1 : Continuous fun c : ℝ => crraUtility σ (max c d) :=
    CompleteLoopTreeRange.crra_cont.comp_continuous (continuous_id.max continuous_const)
      fun c => lt_of_lt_of_le hd (le_max_right c d)
  exact h1.add (continuous_const.mul ((continuous_id.sub continuous_const).min continuous_const))

/-- Global affine upper support of `tangentExt σ d` at any base point `z ≥ d`. -/
theorem tangentExt_le_support {σ d z : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hd : 0 < d) (hz : d ≤ z)
    (x : ℝ) :
    tangentExt σ d x ≤ crraUtility σ z + z ^ (-σ) * (x - z) := by
  have hzpos : 0 < z := lt_of_lt_of_le hd hz
  obtain ⟨_, hsup_z⟩ := crra_supergradient_general hσ hσ1 hzpos
  by_cases hx : d ≤ x
  · rw [tangentExt_eq hx]
    exact hsup_z x (lt_of_lt_of_le hd hx)
  · push Not at hx
    rw [tangentExt_lt hx]
    have hd_le : crraUtility σ d ≤ crraUtility σ z + z ^ (-σ) * (d - z) := hsup_z d hd
    have hslope_le : z ^ (-σ) ≤ d ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hd hz (by linarith)
    have hprod : d ^ (-σ) * (x - d) ≤ z ^ (-σ) * (x - d) :=
      mul_le_mul_of_nonpos_right hslope_le (by linarith)
    linarith

theorem tangentExt_concave {σ d : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hd : 0 < d) :
    ConcaveOn ℝ Set.univ (tangentExt σ d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  show a * tangentExt σ d x + b * tangentExt σ d y ≤ tangentExt σ d (a * x + b * y)
  set w := a * x + b * y
  by_cases hw : d ≤ w
  · have hx := tangentExt_le_support hσ hσ1 hd hw x
    have hy := tangentExt_le_support hσ hσ1 hd hw y
    have hax := mul_le_mul_of_nonneg_left hx ha
    have hby := mul_le_mul_of_nonneg_left hy hb
    rw [tangentExt_eq hw]
    have hcomb : a * (crraUtility σ w + w ^ (-σ) * (x - w))
        + b * (crraUtility σ w + w ^ (-σ) * (y - w)) = crraUtility σ w := by
      have hw_def : a * x + b * y = w := rfl
      calc a * (crraUtility σ w + w ^ (-σ) * (x - w))
            + b * (crraUtility σ w + w ^ (-σ) * (y - w))
          = (a + b) * crraUtility σ w + w ^ (-σ) * ((a * x + b * y) - (a + b) * w) := by ring
        _ = crraUtility σ w := by rw [hab, hw_def]; ring
    linarith
  · push Not at hw
    have hx := tangentExt_le_support hσ hσ1 hd le_rfl x
    have hy := tangentExt_le_support hσ hσ1 hd le_rfl y
    have hax := mul_le_mul_of_nonneg_left hx ha
    have hby := mul_le_mul_of_nonneg_left hy hb
    rw [tangentExt_lt hw]
    have hcomb : a * (crraUtility σ d + d ^ (-σ) * (x - d))
        + b * (crraUtility σ d + d ^ (-σ) * (y - d))
        = crraUtility σ d + d ^ (-σ) * (w - d) := by
      have hw_def : a * x + b * y = w := rfl
      calc a * (crraUtility σ d + d ^ (-σ) * (x - d))
            + b * (crraUtility σ d + d ^ (-σ) * (y - d))
          = (a + b) * crraUtility σ d + d ^ (-σ) * ((a * x + b * y) - (a + b) * d) := by ring
        _ = crraUtility σ d + d ^ (-σ) * (w - d) := by rw [hab, hw_def]; ring
    linarith

theorem tangentExt_strictMono {σ d : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hd : 0 < d) :
    StrictMono (tangentExt σ d) := by
  intro x y hxy
  have hdp : 0 < d ^ (-σ) := Real.rpow_pos_of_pos hd _
  by_cases hy : y ≤ d
  · have hx : d ≤ x → x = d := fun h => le_antisymm (hxy.le.trans hy) h
    have h1 : tangentExt σ d x = crraUtility σ d + d ^ (-σ) * (x - d) := by
      by_cases hxd : d ≤ x
      · rw [hx hxd, tangentExt_eq le_rfl]; ring
      · exact tangentExt_lt (lt_of_not_ge hxd)
    have h2 : tangentExt σ d y = crraUtility σ d + d ^ (-σ) * (y - d) := by
      by_cases hyd : d ≤ y
      · rw [le_antisymm hy hyd, tangentExt_eq le_rfl]; ring
      · exact tangentExt_lt (lt_of_not_ge hyd)
    rw [h1, h2]
    nlinarith [mul_pos hdp (sub_pos.2 hxy)]
  · push Not at hy
    by_cases hx : d ≤ x
    · rw [tangentExt_eq hx, tangentExt_eq hy.le]
      have hxp : 0 < x := lt_of_lt_of_le hd hx
      have hyp : 0 < y := lt_of_lt_of_le hd hy.le
      obtain ⟨hsy, hsup⟩ := crra_supergradient_general hσ hσ1 hyp
      have hle := hsup x hxp
      nlinarith [mul_pos hsy (sub_pos.2 hxy)]
    · push Not at hx
      rw [tangentExt_lt hx, tangentExt_eq hy.le]
      have hdy : crraUtility σ d < crraUtility σ y := by
        obtain ⟨hsy, hsup⟩ := crra_supergradient_general hσ hσ1 (lt_trans hd hy)
        have hle := hsup d hd
        nlinarith [mul_pos hsy (sub_pos.2 hy)]
      nlinarith [mul_pos hdp (sub_pos.2 hx)]

/-- **Why horizontal flattening violates global concavity on `ℝ` (NEGATIVE).**
At `σ = 2` and floor `d = 1`, `flat 2 1 c = crraUtility 2 (max c 1)` fails midpoint concavity between `c = 0` and `c = 2`. -/
theorem flat_horizontal_not_concave_NEGATIVE :
    ¬ ConcaveOn ℝ Set.univ (fun c : ℝ => crraUtility 2 (max c 1)) := by
  intro hconc
  have h := hconc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have h0 : max (0 : ℝ) 1 = 1 := by norm_num
  have h2 : max (2 : ℝ) 1 = 2 := by norm_num
  have h1 : max ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2) 1 = 1 := by norm_num
  rw [h0, h2, h1] at h
  unfold crraUtility at h
  norm_num at h

/-! ## 2. Functor mapping any `VoteBase` core economy into `GeneralOwnership.Economy` -/

section Embedding

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- Discounted path utility built from `tangentExt`. -/
def corePathU (D : VData I κ J) (d : ℝ) (T : ℕ) (i : I) (x : Fin T → Fin 1 → ℝ) : ℝ :=
  ∑ t : Fin T, D.P.β i ^ t.val * tangentExt (D.σ i) d (x t 0)

/-- Compact convex production path box generated by the core's baseline production capacity `D.prod.Y (capTot D.P) D.P.K0`. -/
def coreProdBox (D : VData I κ J) (T : ℕ) : Set (Fin T → Fin 1 → ℝ) :=
  Set.pi Set.univ fun _ : Fin T =>
    Set.pi Set.univ fun _ : Fin 1 => Set.Icc (0 : ℝ) (D.prod.Y (capTot D.P) D.P.K0)

/-- Formal embedding of any `VoteBase D lbar` economy into `GeneralOwnership.Economy (Fin 1) I (Fin 1) T`. -/
def coreToGeneral {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (d : ℝ) (hd : 0 < d) (T : ℕ) : GeneralOwnership.Economy (Fin 1) I (Fin 1) T where
  U := corePathU D d T
  U_cont := fun i => by
    unfold corePathU
    refine continuous_finsetSum _ fun t _ => continuous_const.mul ?_
    exact (tangentExt_continuous hd).comp ((continuous_apply 0).comp (continuous_apply t))
  U_concave := fun i => by
    have hσ : 0 < D.σ i := lt_trans zero_lt_one (b.σ_gt_one i)
    have hσ1 : D.σ i ≠ 1 := (b.σ_gt_one i).ne'
    have htc := tangentExt_concave (d := d) hσ hσ1 hd
    refine ⟨convex_univ, fun x _ y _ a c ha hc hac => ?_⟩
    show a * corePathU D d T i x + c * corePathU D d T i y ≤ corePathU D d T i (a • x + c • y)
    unfold corePathU
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    have hβ : 0 ≤ D.P.β i ^ t.val := pow_nonneg (b.reg.β_pos i).le _
    have hstep := htc.2 (Set.mem_univ (x t 0)) (Set.mem_univ (y t 0)) ha hc hac
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hstep ⊢
    nlinarith [mul_le_mul_of_nonneg_left hstep hβ]
  U_mono := fun i x y hle hlt => by
    have hσ : 0 < D.σ i := lt_trans zero_lt_one (b.σ_gt_one i)
    have hσ1 : D.σ i ≠ 1 := (b.σ_gt_one i).ne'
    have htm := tangentExt_strictMono (d := d) hσ hσ1 hd
    obtain ⟨t0, g0, hgt⟩ := hlt
    have hg0 : g0 = 0 := Subsingleton.elim g0 0
    subst hg0
    unfold corePathU
    refine Finset.sum_lt_sum (fun t _ => ?_) ⟨t0, Finset.mem_univ t0, ?_⟩
    · exact mul_le_mul_of_nonneg_left (htm.monotone (hle t 0)) (pow_nonneg (b.reg.β_pos i).le _)
    · exact mul_lt_mul_of_pos_left (htm hgt) (pow_pos (b.reg.β_pos i) _)
  ω := fun i _ _ => (D.x0 i + D.ℓ i + 1) * d
  ω_pos := fun i _ _ => by
    have h1 := b.x0_nonneg i
    have h2 := b.ℓ_nonneg i
    nlinarith
  θ := fun i _ => D.x0 i
  θ_nonneg := fun i _ => b.x0_nonneg i
  θ_sum := fun _ => b.x0_sum
  Y := fun _ => coreProdBox D T
  Y_compact := fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  Y_convex := fun _ => convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _
  Y_zero := fun _ _ _ _ _ =>
    ⟨le_rfl, (b.mreg.Y_pos (capTot_pos b.reg) b.reg.K0_pos).le⟩
  Δ := fun _ s g => (1 - D.P.δ) * s g
  Δ_cont := fun _ => continuous_pi fun g => continuous_const.mul (continuous_apply g)
  Δ_mono := fun _ s s' h g =>
    mul_le_mul_of_nonneg_left (h g) (by linarith [b.δ_lt_one])
  Δ_nonneg := fun _ s hs g =>
    mul_nonneg (by linarith [b.δ_lt_one]) (hs g)
  Δ_le := fun _ s hs g => by
    nlinarith [b.δ_pos, b.δ_lt_one, hs g]
  Δ_concave := fun _ s s' a c _ _ _ g => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  stock0 := fun _ _ => D.P.K0
  stock0_nonneg := fun _ _ => b.reg.K0_pos.le
  Y_decomp := fun _ y hy => by
    refine ⟨fun n _ => (1 - D.P.δ) ^ n.val * D.P.K0, 0, y, ?_, ?_,
      fun _ _ => le_rfl, ?_, by simp, ?_⟩
    · funext _; simp
    · intro n _
      exact mul_nonneg (pow_nonneg (by linarith [b.δ_lt_one]) _) b.reg.K0_pos.le
    · intro t g
      have hg : g = 0 := Subsingleton.elim g 0
      subst hg
      exact (hy t trivial 0 trivial).1
    · intro t g
      show (1 - D.P.δ) ^ (t.val + 1) * D.P.K0
        ≤ (1 - D.P.δ) * ((1 - D.P.δ) ^ t.val * D.P.K0) + (0 : Fin T → Fin 1 → ℝ) t g
      exact le_of_eq (by simp only [Pi.zero_apply, add_zero, pow_succ]; ring)

/-- **Every `VoteBase` economy of the macro-compute core embeds into `GeneralOwnership.Economy` and admits a general productive-ownership equilibrium (PROVED).** -/
theorem complete_loop_embeds_in_general_theory [Nonempty I]
    {D : VData I κ J} {lbar d : ℝ} (b : VoteBase D lbar) (hd : 0 < d)
    (T : ℕ) [NeZero T] :
    let E := coreToGeneral b d hd T
    (∀ i (x : Fin T → Fin 1 → ℝ), (∀ t, d ≤ x t 0) →
      E.U i x = ∑ t : Fin T, D.P.β i ^ t.val * crraUtility (D.σ i) (x t 0)) ∧
    ∃ (p : Fin T → Fin 1 → ℝ) (x : I → Fin T → Fin 1 → ℝ)
      (y : Fin 1 → Fin T → Fin 1 → ℝ) (q : Fin 1 → ℝ)
      (div : I → Fin 1 → ℝ) (s : Fin 1 → Fin (T + 1) → Fin 1 → ℝ)
      (inv out : Fin 1 → Fin T → Fin 1 → ℝ),
      0 < q 0 ∧
      (∀ t, 0 ≤ p t 0) ∧ (∑ t, p t 0) = 1 ∧
      (∀ i, div i 0 = D.x0 i * q 0 ∧ 0 ≤ div i 0) ∧
      (∑ i, div i 0) = q 0 ∧
      (∀ i, GeneralOwnership.value p (x i) = GeneralOwnership.value p (E.ω i) + div i 0) ∧
      (∀ i (x' : Fin T → Fin 1 → ℝ), (∀ t g, 0 ≤ x' t g) →
        GeneralOwnership.value p x' ≤ GeneralOwnership.value p (E.ω i) + div i 0 →
        E.U i x' ≤ E.U i (x i)) ∧
      (∀ t, ∑ i, x i t 0 ≤ ∑ i, E.ω i t 0 + y 0 t 0) ∧
      s 0 0 0 = D.P.K0 ∧
      y 0 = out 0 - inv 0 ∧
      ∀ t : Fin T, s 0 t.succ 0 ≤ (1 - D.P.δ) * s 0 t.castSucc 0 + inv 0 t 0 := by
  intro E
  refine ⟨fun i x hx => ?_, ?_⟩
  · show ∑ t : Fin T, D.P.β i ^ t.val * tangentExt (D.σ i) d (x t 0) = _
    exact Finset.sum_congr rfl fun t _ => by rw [tangentExt_eq (hx t)]
  obtain ⟨p, _lam, _spot, x, y, q, div, s, inv, out, hp0, hpsum, -, -, -, -, -,
    hy, hq, hdiv, hdiv_sum, -, hbud, hopt, hclear, -, hstock⟩ :=
    E.general_ownership_equilibrium_exists
  have hYpos : 0 < D.prod.Y (capTot D.P) D.P.K0 :=
    b.mreg.Y_pos (capTot_pos b.reg) b.reg.K0_pos
  let yFull : Fin T → Fin 1 → ℝ := fun _ _ => D.prod.Y (capTot D.P) D.P.K0
  have hyFull : yFull ∈ E.Y 0 := fun _ _ _ _ => ⟨hYpos.le, le_rfl⟩
  have hpsum1 : (∑ t : Fin T, p t 0) = 1 := by
    have := hpsum
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at this
    exact this
  have hvFull : GeneralOwnership.value p yFull = D.prod.Y (capTot D.P) D.P.K0 := by
    unfold GeneralOwnership.value yFull
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      ← Finset.sum_mul, hpsum1, one_mul]
  have hq0_pos : 0 < q 0 := by
    have hle := (hy 0).2 yFull hyFull
    rw [hvFull, ← (hq 0).2] at hle
    exact lt_of_lt_of_le hYpos hle
  refine ⟨p, x, y, q, div, s, inv, out, hq0_pos, fun t => hp0 t 0, hpsum1,
    fun i => hdiv i 0, hdiv_sum 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have := hbud i
    simpa [Finset.univ_unique, Fin.default_eq_zero] using this
  · intro i x' hx'0 hx'b
    refine hopt i x' hx'0 ?_
    simpa [Finset.univ_unique, Fin.default_eq_zero] using hx'b
  · intro t
    have := hclear t 0
    simpa [Finset.univ_unique, Fin.default_eq_zero] using this
  · exact congrFun (hstock 0).1 0
  · exact (hstock 0).2.2.2.2.1
  · intro t
    exact (hstock 0).2.2.2.2.2 t 0

/-- **Calibrated yearly macro-compute witness embedded into `GeneralOwnership.Economy` (PROVED).** -/
theorem yearly_core_embedding_witness :
    let E := coreToGeneral yearD_base (1 / 100) (by norm_num) 2
    (∀ i (x : Fin 2 → Fin 1 → ℝ), (∀ t, (1 / 100 : ℝ) ≤ x t 0) →
      E.U i x = ∑ t : Fin 2, yearD.P.β i ^ t.val * crraUtility (yearD.σ i) (x t 0)) ∧
    ∃ (p : Fin 2 → Fin 1 → ℝ) (x : Fin 2 → Fin 2 → Fin 1 → ℝ)
      (y : Fin 1 → Fin 2 → Fin 1 → ℝ) (q : Fin 1 → ℝ)
      (div : Fin 2 → Fin 1 → ℝ) (s : Fin 1 → Fin 3 → Fin 1 → ℝ),
      0 < q 0 ∧ (∑ t, p t 0) = 1 ∧ (∑ i, div i 0) = q 0 ∧
      (∀ t, ∑ i, x i t 0 ≤ ∑ i, E.ω i t 0 + y 0 t 0) ∧
      s 0 0 0 = yearD.P.K0 := by
  obtain ⟨hU, p, x, y, q, div, s, _inv, _out, hq, -, hpsum1, -, hdiv_sum, -, -, hclear, hs0, -, -⟩ :=
    complete_loop_embeds_in_general_theory yearD_base (d := 1 / 100) (by norm_num) 2
  exact ⟨hU, p, x, y, q, div, s, hq, hpsum1, hdiv_sum, hclear, hs0⟩

end Embedding

end CanonicalCoreEmbedding

end

#print axioms CanonicalCoreEmbedding.tangentExt
#print axioms CanonicalCoreEmbedding.tangentExt_eq
#print axioms CanonicalCoreEmbedding.tangentExt_lt
#print axioms CanonicalCoreEmbedding.tangentExt_continuous
#print axioms CanonicalCoreEmbedding.tangentExt_le_support
#print axioms CanonicalCoreEmbedding.tangentExt_concave
#print axioms CanonicalCoreEmbedding.tangentExt_strictMono
#print axioms CanonicalCoreEmbedding.flat_horizontal_not_concave_NEGATIVE
#print axioms CanonicalCoreEmbedding.corePathU
#print axioms CanonicalCoreEmbedding.coreProdBox
#print axioms CanonicalCoreEmbedding.coreToGeneral
#print axioms CanonicalCoreEmbedding.complete_loop_embeds_in_general_theory
#print axioms CanonicalCoreEmbedding.yearly_core_embedding_witness
