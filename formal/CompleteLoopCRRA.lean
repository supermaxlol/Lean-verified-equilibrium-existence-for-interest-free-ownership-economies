/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopCore
import CRRAValueIteration
import CRRAComputeHouseholds

/-!
# The complete core with CRRA owners (reversal 6, PROVED)

**Status: PROVED.**

Reversed choice: **log utility only.** The 1771 core and `CompleteLoopCore`
give every owner log utility, so each saves the fraction `β` of wealth.
Here each owner `i` has its own CRRA curvature `σ_i > 0` (log is
`σ_i = 1`). At the constant gross return `g` of the core, owner `i`
saves the fraction `s_i = (β_i g^(1-σ_i))^(1/σ_i)` of wealth
(Stage 1178 `CRRAComputeHouseholds.savingShare`).

**Why it blocked a complete core.** With log only, the capital law
`K' = x̄β g K` is the owners' plan only when every owner has unit
elasticity of substitution. For any owner with `σ ≠ 1` and `β g ≠ 1`,
saving `β` of wealth breaks that owner's Euler equation
(`log_rule_breaks_crra_euler_NEGATIVE`, from Stage 1178
`euler_crra`), so the old core is not an equilibrium of CRRA owners.

**What is reused.** The whole complete core: the CRRA economy is the
complete core run at the saving fractions `s` (`crraPar`), so links,
price, settlement, goods balance, levy, the institution, issuance at
book value, the joint fixed point and ownership concentration all come
from `CompleteLoopCore`. Owner optimality comes from Stage 768
`CRRAValueIteration` (`T_hom`, `next_Astar`) for `σ_i ≠ 1` and from Stage
258 for `σ_i = 1`.

## Results

- `crra_owner_choice`: at wealth `W` and return `R`, with
  `κ = β R^(1-σ) < 1`, saving `s = κ^(1/σ)` attains the CRRA value
  `A* W^(1-σ)/(1-σ)` of the Bellman equation, and no saving fraction in
  `(0, 1)` does better.
- `crra_loop_closes` (**PROVED**): every conclusion of
  `CompleteLoopCore.loop_closes_complete` at the saving fractions `s`,
  plus: every `s_i` lies in `(0, 1)`; log owners keep `s_i = β_i`; every
  owner's consumption is positive; every CRRA owner's choice is optimal
  at every date; every owner's consumption satisfies the CRRA Euler
  equation; the joint map has exactly one fixed point.
  Ownership concentrates on the type with the largest saving fraction,
  which need not be the most patient type.

**Witness.** `crra_witness`: two owners with patience `1/4` and `1/2`,
curvatures `2` and `1`, full depreciation, return `g = 1`: saving
fractions `1/2` and `1/2`. So a less patient owner with high curvature
saves as much as a more patient log owner.

**NEGATIVEs.**
- `crra_fails_without_kappa_bound` (drops `β g^(1-σ) < 1`, keeps every
  other hypothesis): one owner with `β = 1/2`, `σ = 2`, `g = 1/2`; then
  `s = 1`, consumption is zero and the conclusion fails.
- `log_rule_breaks_crra_euler_NEGATIVE`: the old log rule violates the
  Euler equation of any owner with `σ ≠ 1` and `β g ≠ 1`.

**Limit.** Part of the levy goes to nobody. The maintenance action raises four times the administration cost, and one times that cost is used. The whole levy is counted as used up. The rest stays in the institution's budget until a budget cut removes it.

The later tree files close this leak: `CompleteLoopVoteTight` and `CompleteLoopVoteTreeJoin` name every
use of the levy. `CompleteLoopTreeRange` pays the compute rent to the owners of capital.
-/

namespace CompleteLoopCRRA

open Finset Filter Topology Set
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  EndogenousLoopGaps EndogenousLoopKappa CompleteLoopCore

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## One CRRA owner -/

/-- The one-state shock profile: no shocks. -/
def one : Unit → ℝ := fun _ => 1

theorem one_hyp {σ β R : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hβ : 0 < β) (hR : 0 < R)
    (hk : β * R ^ (1 - σ) < 1) : CRRAValueIteration.Hyp σ β R one one where
  hγ := hσ
  hγ1 := hσ1
  hβ := hβ
  hR := hR
  hp := fun _ => by norm_num [one]
  hp1 := by simp [one]
  hρ := fun _ => by norm_num [one]
  hκ := by simpa [CRRAValueIteration.kap, one] using hk

theorem kap_one (σ β R : ℝ) : CRRAValueIteration.kap σ β R one one = β * R ^ (1 - σ) := by
  simp [CRRAValueIteration.kap, one]

/-- **The CRRA owner's choice.** -/
theorem crra_owner_choice {σ β R W : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hβ : 0 < β) (hR : 0 < R)
    (hk : β * R ^ (1 - σ) < 1) (hW : 0 < W) :
    CRRAValueIteration.obj σ β R one one
        (CRRAValueIteration.hom σ (CRRAValueIteration.Astar σ (β * R ^ (1 - σ)))) W
        (CRRAComputeHouseholds.savingShare σ β R)
      = CRRAValueIteration.hom σ (CRRAValueIteration.Astar σ (β * R ^ (1 - σ))) W ∧
    ∀ s ∈ Ioo (0 : ℝ) 1,
      CRRAValueIteration.obj σ β R one one
          (CRRAValueIteration.hom σ (CRRAValueIteration.Astar σ (β * R ^ (1 - σ)))) W s
        ≤ CRRAValueIteration.hom σ (CRRAValueIteration.Astar σ (β * R ^ (1 - σ))) W := by
  have H := one_hyp hσ hσ1 hβ hR hk
  set k := β * R ^ (1 - σ) with hkdef
  have hk0 : 0 < k := mul_pos hβ (Real.rpow_pos_of_pos hR _)
  set c := k ^ (1 / σ) with hcdef
  have hc0 : 0 < c := Real.rpow_pos_of_pos hk0 _
  have hc1 : c < 1 := Real.rpow_lt_one hk0.le hk (one_div_pos.2 hσ)
  have hA := CRRAValueIteration.Astar_pos hσ hk0 hk
  have hkap := kap_one σ β R
  refine ⟨?_, ?_⟩
  · have hs : CRRAComputeHouseholds.savingShare σ β R = c := rfl
    rw [hs, CRRAValueIteration.obj_hom H _ hW hc0 hc1, hkap]
    -- (1 - c)^(1-σ) + k A c^(1-σ) = A
    have h1c : 0 < 1 - c := by linarith
    have hAeq : CRRAValueIteration.Astar σ k = (1 - c) ^ (-σ) := by
      unfold CRRAValueIteration.Astar
      rw [one_div, Real.inv_rpow h1c.le, ← Real.rpow_neg h1c.le]
    have hkc : k = c ^ σ := (CRRAValueIteration.root_pow hσ hk0).symm
    have e1 : (1 - c) ^ (1 - σ) = (1 - c) * (1 - c) ^ (-σ) := by
      rw [sub_eq_add_neg (1 : ℝ) σ, Real.rpow_add h1c, Real.rpow_one]
    have e2 : c ^ σ * c ^ (1 - σ) = c := by
      rw [← Real.rpow_add hc0]; simp
    have key : (1 - c) ^ (1 - σ) + k * CRRAValueIteration.Astar σ k * c ^ (1 - σ)
        = CRRAValueIteration.Astar σ k := by
      rw [e1, hAeq, hkc]
      have : c ^ σ * (1 - c) ^ (-σ) * c ^ (1 - σ) = c * (1 - c) ^ (-σ) := by
        rw [mul_comm (c ^ σ), mul_assoc, e2, mul_comm]
      rw [this]; ring
    unfold CRRAValueIteration.hom
    rw [key]
    ring
  · intro s hs
    have hg := (CRRAValueIteration.T_hom H hA hW).2 ⟨s, hs, rfl⟩
    rw [hkap, CRRAValueIteration.next_Astar hσ hk0 hk] at hg
    exact hg

/-! ## The CRRA economy -/

/-- Owner `i`'s saving fraction at the core's return `g`. -/
noncomputable def crraSave (P : CanonicalPrimitives I κ J) (σ : I → ℝ) (i : I) : ℝ :=
  CRRAComputeHouseholds.savingShare (σ i) (P.β i) (growth P)

/-- **The CRRA economy as a complete core** run at the saving fractions. -/
noncomputable def crraPar (P : CanonicalPrimitives I κ J) (σ : I → ℝ) :
    CanonicalPrimitives I κ J :=
  { P with β := crraSave P σ }

omit [Fintype I] [Fintype κ] [Fintype J] in
theorem growth_crraPar (P : CanonicalPrimitives I κ J) (σ : I → ℝ) :
    growth (crraPar P σ) = growth P := rfl

theorem crraSave_pos {P : CanonicalPrimitives I κ J} (hP : Regular P) (σ : I → ℝ) (i : I) :
    0 < crraSave P σ i :=
  Real.rpow_pos_of_pos (mul_pos (hP.β_pos i) (Real.rpow_pos_of_pos (growth_pos hP) _)) _

theorem crraSave_lt_one {P : CanonicalPrimitives I κ J} (hP : Regular P) {σ : I → ℝ}
    (hσ : ∀ i, 0 < σ i) (hk : ∀ i, P.β i * growth P ^ (1 - σ i) < 1) (i : I) :
    crraSave P σ i < 1 :=
  Real.rpow_lt_one (mul_pos (hP.β_pos i) (Real.rpow_pos_of_pos (growth_pos hP) _)).le (hk i)
    (one_div_pos.2 (hσ i))

omit [Fintype I] [Fintype κ] [Fintype J] in
/-- Log owners keep the log saving fraction. -/
theorem crraSave_log (P : CanonicalPrimitives I κ J) {σ : I → ℝ} {i : I} (h : σ i = 1) :
    crraSave P σ i = P.β i := by
  unfold crraSave CRRAComputeHouseholds.savingShare
  rw [h]; simp

theorem crraPar_regular {P : CanonicalPrimitives I κ J} (hP : Regular P) (σ : I → ℝ) :
    Regular (crraPar P σ) where
  β_pos := crraSave_pos hP σ
  A_pos := hP.A_pos
  α_pos := hP.α_pos
  α_lt_one := hP.α_lt_one
  δ_le_one := hP.δ_le_one
  K0_pos := hP.K0_pos
  x0_pos := hP.x0_pos
  x0_sum := hP.x0_sum
  Lbar_pos := hP.Lbar_pos
  γ_pos := hP.γ_pos
  γ_lt_one := hP.γ_lt_one
  unitCost_pos := hP.unitCost_pos
  cap_nonneg := hP.cap_nonneg
  cap_pos := hP.cap_pos

/-- The CRRA saving fraction times the return is the CRRA Euler growth
factor `(β g)^(1/σ)`. -/
theorem crraSave_growth {P : CanonicalPrimitives I κ J} (hP : Regular P) {σ : I → ℝ}
    (hσ : ∀ i, 0 < σ i) (i : I) :
    crraSave P σ i * growth P = (P.β i * growth P) ^ (1 / σ i) := by
  have hg := growth_pos hP
  have hβ := hP.β_pos i
  unfold crraSave CRRAComputeHouseholds.savingShare
  set g := growth P
  have hx := mul_pos hβ (Real.rpow_pos_of_pos hg (1 - σ i))
  have e : g = (g ^ σ i) ^ (1 / σ i) := (CRRAValueIteration.pow_root (hσ i) hg).symm
  calc (P.β i * g ^ (1 - σ i)) ^ (1 / σ i) * g
      = (P.β i * g ^ (1 - σ i)) ^ (1 / σ i) * (g ^ σ i) ^ (1 / σ i) := by rw [← e]
    _ = (P.β i * g ^ (1 - σ i) * g ^ σ i) ^ (1 / σ i) :=
        (Real.mul_rpow hx.le (Real.rpow_pos_of_pos hg _).le).symm
    _ = (P.β i * g) ^ (1 / σ i) := by
        rw [mul_assoc, ← Real.rpow_add hg]; simp

/-- The CRRA owner's optimality at a date, read on a path. -/
def CRRAOptimalAt (P : CanonicalPrimitives I κ J) (σ : I → ℝ) (i : I) (W : ℝ) : Prop :=
  CRRAValueIteration.obj (σ i) (P.β i) (growth P) one one
      (CRRAValueIteration.hom (σ i)
        (CRRAValueIteration.Astar (σ i) (P.β i * growth P ^ (1 - σ i)))) W (crraSave P σ i)
    = CRRAValueIteration.hom (σ i)
        (CRRAValueIteration.Astar (σ i) (P.β i * growth P ^ (1 - σ i))) W ∧
  ∀ s ∈ Ioo (0 : ℝ) 1,
    CRRAValueIteration.obj (σ i) (P.β i) (growth P) one one
        (CRRAValueIteration.hom (σ i)
          (CRRAValueIteration.Astar (σ i) (P.β i * growth P ^ (1 - σ i)))) W s
      ≤ CRRAValueIteration.hom (σ i)
          (CRRAValueIteration.Astar (σ i) (P.β i * growth P ^ (1 - σ i))) W

variable [Nonempty I]

/-- **The complete core with CRRA owners (PROVED).** -/
theorem crra_loop_closes (P : CanonicalPrimitives I κ J) (hP : Regular P) (σ : I → ℝ)
    (hσ : ∀ i, 0 < σ i) (hk : ∀ i, P.β i * growth P ^ (1 - σ i) < 1) (u : ℝ)
    (x0 : InstitutionalState) (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hCap : PriceCapacity (crraPar P σ))
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :
    CompleteProperties (crraPar P σ) u x0 d (compPath (crraPar P σ) u x0 d) ∧
    (∃! path, jointMap (crraPar P σ) u x0 d path = path) ∧
    (∀ i, 0 < crraSave P σ i ∧ crraSave P σ i < 1) ∧
    (∀ i, σ i = 1 → crraSave P σ i = P.β i) ∧
    (∀ t i, 0 < ownerCons (compPath (crraPar P σ) u x0 d t).econ i) ∧
    (∀ t i, σ i ≠ 1 →
      CRRAOptimalAt P σ i (ownerWealth (crraPar P σ) (compPath (crraPar P σ) u x0 d t).econ i)) ∧
    (∀ t i, (ownerCons (compPath (crraPar P σ) u x0 d t).econ i) ^ (-σ i)
      = P.β i * growth P * (ownerCons (compPath (crraPar P σ) u x0 d (t + 1)).econ i) ^ (-σ i)) := by
  have hP' := crraPar_regular hP σ
  have hs1 := crraSave_lt_one hP hσ hk
  have hfp := joint_fixed_point (crraPar P σ) hP' hs1 u x0 hx0 d hCap hLevy
  have hC := loop_closes_complete (crraPar P σ) hP' hs1 u x0 hx0 d hCap hLevy
  obtain ⟨-, -, -, -, -, -, -, -, -, hcons, -, -, hnext, -⟩ := id hC
  have hWpos : ∀ t i, 0 < ownerWealth (crraPar P σ) (compPath (crraPar P σ) u x0 d t).econ i :=
    fun t i => mul_pos (mul_pos ((compX_spec _ hP').1 t i) (growth_pos hP')) (compK_pos _ hP' t)
  have hcpos : ∀ t i, 0 < ownerCons (compPath (crraPar P σ) u x0 d t).econ i := fun t i => by
    rw [hcons t i]
    exact mul_pos (by have := hs1 i; show (0:ℝ) < 1 - crraSave P σ i; linarith) (hWpos t i)
  refine ⟨hC, hfp.1, fun i => ⟨crraSave_pos hP σ i, hs1 i⟩, fun i h => crraSave_log P h,
    hcpos, fun t i hσ1 => ?_, fun t i => ?_⟩
  · exact crra_owner_choice (hσ i) hσ1 (hP.β_pos i) (growth_pos hP) (hk i) (hWpos t i)
  · -- Euler: next consumption is (β g)^(1/σ) times current
    have hy : ownerCons (compPath (crraPar P σ) u x0 d (t + 1)).econ i
        = (P.β i * growth P) ^ (1 / σ i) * ownerCons (compPath (crraPar P σ) u x0 d t).econ i := by
      rw [hcons, hcons, hnext t i, ← crraSave_growth hP hσ i]
      show (1 - crraSave P σ i) * (growth P * (crraSave P σ i * _))
        = crraSave P σ i * growth P * ((1 - crraSave P σ i) * _)
      ring
    exact (CRRAComputeHouseholds.euler_crra (hσ i) (hP.β_pos i) (growth_pos hP)
      (hcpos t i) (hcpos (t + 1) i)).mpr hy

/-! ## The old log rule -/

/-- **NEGATIVE for the old choice (log only).** If an owner with
`σ ≠ 1` and `β g ≠ 1` follows the log rule (consumption grows by `β g`),
its CRRA Euler equation fails at every pair of dates. -/
theorem log_rule_breaks_crra_euler_NEGATIVE {σ β g c : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1)
    (hβ : 0 < β) (hg : 0 < g) (hβg : β * g ≠ 1) (hc : 0 < c) :
    c ^ (-σ) ≠ β * g * (β * g * c) ^ (-σ) := by
  intro h
  have hbg : 0 < β * g := mul_pos hβ hg
  have h2 := (CRRAComputeHouseholds.euler_crra hσ hβ hg hc (mul_pos hbg hc)).mp h
  have h3 : β * g = (β * g) ^ (1 / σ) := mul_right_cancel₀ hc.ne' h2
  have hl := congrArg Real.log h3
  rw [Real.log_rpow hbg] at hl
  have hlog : Real.log (β * g) * (1 - 1 / σ) = 0 := by linarith
  rcases mul_eq_zero.mp hlog with h0 | h0
  · exact hβg (Real.eq_one_of_pos_of_log_eq_zero hbg h0)
  · apply hσ1
    field_simp at h0
    linarith

/-! ## Witness -/

/-- Curvatures of the witness: `2` for the impatient owner, `1` (log)
for the patient owner. -/
noncomputable def witSigma : Fin 2 → ℝ := ![2, 1]

/-- **Witness.** In the shrinking economy (`g = 1`), owners with
patience `1/4, 1/2` and curvature `2, 1` both save half their wealth;
the CRRA owner's choice is optimal at every date and the loop closes
with a unique joint fixed point. -/
theorem crra_witness :
    crraSave shrinkPar witSigma = ![1 / 2, 1 / 2] ∧
    CompleteProperties (crraPar shrinkPar witSigma) (1 / 1000) canonicalInstitutionalState
      (fun _ => Disturbance.none)
      (compPath (crraPar shrinkPar witSigma) (1 / 1000) canonicalInstitutionalState
        (fun _ => Disturbance.none)) ∧
    (∀ t, CRRAOptimalAt shrinkPar witSigma 0
      (ownerWealth (crraPar shrinkPar witSigma)
        (compPath (crraPar shrinkPar witSigma) (1 / 1000) canonicalInstitutionalState
          (fun _ => Disturbance.none) t).econ 0)) := by
  have hg : growth shrinkPar = 1 := shrinkPar_growth
  have hsave : crraSave shrinkPar witSigma = ![1 / 2, 1 / 2] := by
    funext i
    unfold crraSave CRRAComputeHouseholds.savingShare
    rw [hg, Real.one_rpow, mul_one]
    fin_cases i
    · show ((1 / 4 : ℝ)) ^ (1 / (2 : ℝ)) = 1 / 2
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num,
        CRRAValueIteration.pow_root (by norm_num) (by norm_num)]
    · show ((1 / 2 : ℝ)) ^ (1 / (1 : ℝ)) = 1 / 2
      simp
  have hσ : ∀ i, 0 < witSigma i := fun i => by fin_cases i <;> norm_num [witSigma]
  have hk : ∀ i, shrinkPar.β i * growth shrinkPar ^ (1 - witSigma i) < 1 := fun i => by
    rw [hg, Real.one_rpow, mul_one]; fin_cases i <;> norm_num [shrinkPar]
  have hCap : PriceCapacity (crraPar shrinkPar witSigma) := by
    refine ⟨fun i => ?_, shrinkPar_priceCapacity.2⟩
    show crraSave shrinkPar witSigma i * growth shrinkPar ≤ 1
    rw [hsave, hg]; fin_cases i <;> norm_num
  obtain ⟨hC, -, -, -, -, hopt, -⟩ := crra_loop_closes shrinkPar shrinkPar_regular witSigma hσ hk
    (1 / 1000) canonicalInstitutionalState canonical_institutional_viability _ hCap shrink_levy
  exact ⟨hsave, hC, fun t => hopt t 0 (by norm_num [witSigma])⟩

/-! ## NEGATIVE: drop the saving bound -/

/-- One owner, patience `1/2`, curvature `2`, `A = 1`, `α = 1/2`, full
depreciation (`g = 1/2`), `K0 = 10000`, unit-cost price 25, capacity
one. -/
noncomputable def edgePar : CanonicalPrimitives (Fin 1) (Fin 1) (Fin 1) where
  β := fun _ => 1 / 2
  A := 1
  α := 1 / 2
  γ := 1 / 4
  δ := 1
  lam := 1
  Lbar := 1
  K0 := 10000
  x0 := fun _ => 1
  q := fun _ => 25
  a := fun _ => 1
  cap := fun _ => 1
  retainedRate := 0
  floorRate := 0

theorem edgePar_regular : Regular edgePar where
  β_pos := fun _ => by norm_num [edgePar]
  A_pos := by norm_num [edgePar]
  α_pos := by norm_num [edgePar]
  α_lt_one := by norm_num [edgePar]
  δ_le_one := by norm_num [edgePar]
  K0_pos := by norm_num [edgePar]
  x0_pos := fun _ => by norm_num [edgePar]
  x0_sum := by simp [edgePar]
  Lbar_pos := by norm_num [edgePar]
  γ_pos := by norm_num [edgePar]
  γ_lt_one := by norm_num [edgePar]
  unitCost_pos := by norm_num [edgePar, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [edgePar]
  cap_pos := by norm_num [edgePar]

theorem edge_growth : growth edgePar = 1 / 2 := by norm_num [growth, edgePar]

theorem edge_save : crraSave edgePar (fun _ => 2) 0 = 1 := by
  unfold crraSave CRRAComputeHouseholds.savingShare
  rw [edge_growth]
  show ((1 / 2 : ℝ) * (1 / 2) ^ ((1 : ℝ) - 2)) ^ (1 / (2 : ℝ)) = 1
  rw [show ((1 : ℝ) - 2) = -1 by norm_num, Real.rpow_neg_one]
  norm_num

/-- **NEGATIVE (drops `β g^(1-σ) < 1`, keeps every other hypothesis).**
The saving fraction is one, owner consumption is zero at date zero, and
no path has the CRRA conclusion's positive consumption. -/
theorem crra_fails_without_kappa_bound :
    Regular edgePar ∧ (∀ i : Fin 1, 0 < (fun _ => (2 : ℝ)) i) ∧
    PriceCapacity (crraPar edgePar (fun _ => 2)) ∧
    InstitutionalViability zeroCostState ∧
    (∀ t, (1 : ℝ) * ((maintenanceAction (instPath zeroCostState
      (fun _ => Disturbance.none) t)).funding : ℝ) ≤ 1 - edgePar.α) ∧
    ¬ (edgePar.β 0 * growth edgePar ^ (1 - (2 : ℝ)) < 1) ∧
    ¬ (∀ t i, 0 < ownerCons (compPath (crraPar edgePar (fun _ => 2)) 1 zeroCostState
        (fun _ => Disturbance.none) t).econ i) := by
  have hcap : PriceCapacity (crraPar edgePar (fun _ => 2)) := by
    refine ⟨fun i => ?_, ?_⟩
    · show crraSave edgePar (fun _ => 2) i * growth edgePar ≤ 1
      rw [Subsingleton.elim i 0, edge_save, edge_growth]; norm_num
    · have h := famPar_demand_one (A := 1) (by norm_num)
      show FirmOptimalComputeDemand.Cstar 1 (1 / 2) (1 / 4) 10000 1
        (JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (25 : ℝ)) (fun _ => 1))
          ≤ ∑ _j : Fin 1, (1 : ℝ)
      simp only [JointComputeFactorChoice.unitCost, Finset.univ_unique, Finset.sum_singleton]
      norm_num at h ⊢
      rw [h]
  refine ⟨edgePar_regular, fun _ => by norm_num, hcap, zeroCostState_viable, fun t => ?_, ?_,
    fun h => ?_⟩
  · have := fundingPath_none zeroCostState t
    unfold fundingPath at this
    rw [this]; norm_num [zeroCostState, adminCost, edgePar]
  · rw [edge_growth, show ((1 : ℝ) - 2) = -1 by norm_num, Real.rpow_neg_one]
    norm_num [edgePar]
  · have h0 := h 0 0
    unfold ownerCons at h0
    have hk : (compPath (crraPar edgePar (fun _ => 2)) 1 zeroCostState
        (fun _ => Disturbance.none) 0).econ.kappa 0 = pinnedKappa (crraPar edgePar (fun _ => 2)) 0 :=
      rfl
    rw [hk] at h0
    have hpk : pinnedKappa (crraPar edgePar (fun _ => 2)) 0 = 1 := by
      unfold pinnedKappa
      rw [growth_crraPar, edge_growth]
      show (crraSave edgePar (fun _ => 2) 0 * (1 / 2) - (1 - 1)) / ((1 / 2) * 1) = 1
      rw [edge_save]; norm_num
    rw [hpk] at h0
    norm_num at h0

end CompleteLoopCRRA

#print axioms CompleteLoopCRRA.one_hyp
#print axioms CompleteLoopCRRA.kap_one
#print axioms CompleteLoopCRRA.crra_owner_choice
#print axioms CompleteLoopCRRA.growth_crraPar
#print axioms CompleteLoopCRRA.crraSave_pos
#print axioms CompleteLoopCRRA.crraSave_lt_one
#print axioms CompleteLoopCRRA.crraSave_log
#print axioms CompleteLoopCRRA.crraPar_regular
#print axioms CompleteLoopCRRA.crraSave_growth
#print axioms CompleteLoopCRRA.crra_loop_closes
#print axioms CompleteLoopCRRA.log_rule_breaks_crra_euler_NEGATIVE
#print axioms CompleteLoopCRRA.crra_witness
#print axioms CompleteLoopCRRA.edgePar_regular
#print axioms CompleteLoopCRRA.edge_growth
#print axioms CompleteLoopCRRA.edge_save
#print axioms CompleteLoopCRRA.crra_fails_without_kappa_bound
