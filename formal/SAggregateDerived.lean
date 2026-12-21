/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OwnerSavingPath
import PartialDepreciationHouseholdSaving
import UnequalPatienceComputeGE
import HouseholdSaving

/-!
# Aggregate saving share derived (Stage 1670)

Roadmap Closure 1667--1716, Milestone 46, Stage 1670:
`SAggregateDerived`. Integrated in v2.34. Classified COMPOSE by the overlap audit.

Stage 1656 left `par.s` a supplied field; Stage 1106 pinned `s`
only stationary; Stage 1631 joined the aggregate share at
distribution-weighted patience. This stage defines the derived
object once, `derivedS α βi x δ K Y` = Stage 1177 `saveShare` at
aggregate patience `aggPatience βi x` (Stage 1181), as an explicit
function of the distribution `x`, and proves: aggregate patience
lies between the type bounds, each type obeys its own Euler
equation (Stage 1181), next policy wealth is the derived share of
compute-augmented output plus surviving capital (Stage 1177
`saving_share_partial`), the derived share equals `sstar` exactly
at the stationary capital-output ratio exactly where the Euler
equation holds (Stage 1177 `stationary_share`), the Stage 1117
owner path carries the same share with the same characterisation,
the Stage 1106 stationary pin is recovered at aggregate patience,
and at a vertex distribution the derived share is the share at
that type's patience.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Type patience `βi`, distribution `x`, bounds `b ≤ βi i ≤ B` | Supplied; law of `x` is Stage 1674 |
| Technology `A, α, γ, δ`, paths `L, C`, initial wealth positivity | Supplied |
| Owner-path data and stationary tuple | Supplied; identified only through `α, δ`, aggregate patience |
| `derivedS` as function of distribution; bounds on aggregate patience; per-type Euler | Derived (Stage 1181) |
| Next-wealth equation at derived share; `sstar` characterisation | Derived (Stage 1177) |
| Owner-path share and characterisation; stationary pin recovered | Derived (Stages 1117/1106) |
| Vertex values of `derivedS` | Derived (Stage 1181 vertex leg) |
| Distribution-free constant `s`; convergence `s_t → sstar`; aggregate path = representative path | Not claimed; NEGATIVE below, M50 |

**NEGATIVE.** `derivedS_distribution_dependent_NEGATIVE`: under
unequal patience the derived share at the vertex on one type
differs from that at the vertex on the other (whenever the shares
at the two patience values differ, e.g. at unit capital-output
ratio). There is no distribution-free aggregate saving share; a
constant-`s` reading off the stationary state is false in exactly
this way.

**Non-vacuity.** `witness_concrete`: patience `(1/2, 3/4)` at
equal shares, aggregate patience `5/8`, derived share `1/8` at
`α = δ = 1/2`, `K = Y = 1` -- inside the type bounds, different
from both type weights.

**Status: PARTIAL (COMPOSE).** Aggregate `s` is derived as a
function of the current distribution, with the stationary pin as
its Euler special case. It is not a constant of the economy, and
convergence along the joint path is not claimed here.

**Strict witness note.** `headline_witness` applies the headline
at the concrete one-type values named there and states the
bound and Euler legs. The remaining headline legs at those
values are part of the same application in its proof. They are
not restated in the witness statement, to keep it readable.

-/

namespace SAggregateDerived

/-- The derived aggregate saving share: Stage 1177 `saveShare` at
distribution-weighted aggregate patience. Defined once here so
later closure stages substitute this object, not a supplied `s`
field. -/
noncomputable def derivedS {I : Type*} [Fintype I] (α : ℝ) (βi x : I → ℝ)
    (δ K Y : ℝ) : ℝ :=
  PartialDepreciationHouseholdSaving.saveShare α
    (UnequalPatienceComputeGE.aggPatience βi x) δ K Y

open Classical in
/-- **Headline (COMPOSE, PARTIAL).** Aggregate patience between
the type bounds, per-type Euler equations, next wealth at the
derived share, `sstar` characterisation, owner-path share,
stationary pin recovered, and vertex values of the derived
share. -/
theorem s_aggregate_derived_PARTIAL
    {I : Type*} [Fintype I]
    {βi x : I → ℝ} {b B A α γ δ a0 : ℝ} {L C : ℕ → ℝ}
    {μ m φ κ : I → ℝ} {i0 : I} {K0 : ℝ}
    {s lam Kstat Lstat w r γs : ℝ} {ℓ xstat : I → ℝ}
    (hx : VotedOwnership.Simplex x)
    (hb : ∀ i, b ≤ βi i) (hB : ∀ i, βi i ≤ B)
    (hb0 : 0 < b) (hB1 : B < 1)
    (hA : 0 < A) (hα : 0 < α) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hK : ∀ t, 0 < PartialDepreciationHouseholdSaving.policyWealth
      A α γ (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
    (hL : ∀ t, 0 < L t) (hC : ∀ t, 0 < C t) (t : ℕ)
    (H : LabourCorners.Hyp μ m φ A α i0) (hK0 : 0 < K0)
    (S : IntegratedStationary.IsStationary μ m φ κ A α s δ lam
      Kstat Lstat w r γs ℓ xstat)
    (hs : 0 < s) :
    b ≤ UnequalPatienceComputeGE.aggPatience βi x ∧
    UnequalPatienceComputeGE.aggPatience βi x ≤ B ∧
    (∀ i : I,
      PartialDepreciationHouseholdSaving.policyCons A α γ (βi i) δ
          a0 L C (t + 1)
        = βi i
          * PartialDepreciationHouseholdSaving.grossReturn A α γ δ
              (PartialDepreciationHouseholdSaving.policyWealth
                A α γ (βi i) δ a0 L C t) (L t) (C t)
          * PartialDepreciationHouseholdSaving.policyCons A α γ
              (βi i) δ a0 L C t) ∧
    PartialDepreciationHouseholdSaving.policyWealth A α γ
        (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C (t + 1)
      = derivedS α βi x δ
          (PartialDepreciationHouseholdSaving.policyWealth A α γ
            (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
          (ComputeAugmentedProduction.Y A α γ
            (PartialDepreciationHouseholdSaving.policyWealth A α γ
              (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
            (L t) (C t))
        * ComputeAugmentedProduction.Y A α γ
            (PartialDepreciationHouseholdSaving.policyWealth A α γ
              (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
            (L t) (C t)
        + (1 - δ)
          * PartialDepreciationHouseholdSaving.policyWealth A α γ
              (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t ∧
    (derivedS α βi x δ
        (PartialDepreciationHouseholdSaving.policyWealth A α γ
          (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
        (ComputeAugmentedProduction.Y A α γ
          (PartialDepreciationHouseholdSaving.policyWealth A α γ
            (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
          (L t) (C t))
      = LabourConverge.sstar α
          (UnequalPatienceComputeGE.aggPatience βi x) δ
      ↔ PartialDepreciationHouseholdSaving.policyWealth A α γ
            (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t
          / ComputeAugmentedProduction.Y A α γ
              (PartialDepreciationHouseholdSaving.policyWealth A α γ
                (UnequalPatienceComputeGE.aggPatience βi x) δ a0
                L C t) (L t) (C t)
        = LabourConverge.sstar α
            (UnequalPatienceComputeGE.aggPatience βi x) δ / δ) ∧
    (UnequalPatienceComputeGE.aggPatience βi x * (1 - δ + r) = 1
      ↔ s = LabourConverge.sstar α
          (UnequalPatienceComputeGE.aggPatience βi x) δ) ∧
    (let K := OwnerSavingPath.Ko μ m φ A α
        (UnequalPatienceComputeGE.aggPatience βi x) δ K0 t
     let Y := OwnerSavingPath.Yk μ m φ A α K
     OwnerSavingPath.Ko μ m φ A α
          (UnequalPatienceComputeGE.aggPatience βi x) δ K0 (t + 1)
        = (α * UnequalPatienceComputeGE.aggPatience βi x
            - (1 - UnequalPatienceComputeGE.aggPatience βi x)
              * (1 - δ) * K / Y) * Y + (1 - δ) * K) ∧
    ∀ i : I, derivedS α βi (fun k => if k = i then (1 : ℝ) else 0)
        δ (PartialDepreciationHouseholdSaving.policyWealth A α γ
            (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
          (ComputeAugmentedProduction.Y A α γ
            (PartialDepreciationHouseholdSaving.policyWealth A α γ
              (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
            (L t) (C t))
      = PartialDepreciationHouseholdSaving.saveShare α (βi i) δ
          (PartialDepreciationHouseholdSaving.policyWealth A α γ
            (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
          (ComputeAugmentedProduction.Y A α γ
            (PartialDepreciationHouseholdSaving.policyWealth A α γ
              (UnequalPatienceComputeGE.aggPatience βi x) δ a0 L C t)
            (L t) (C t)) := by
  have hagg :=
    UnequalPatienceComputeGE.aggregate_saving_heterogeneous
      (β := βi)
  have hlower : b ≤ UnequalPatienceComputeGE.aggPatience βi x :=
    hagg.2.1 x hx b hb
  have hupper : UnequalPatienceComputeGE.aggPatience βi x ≤ B :=
    hagg.1 x hx B hB
  have hβbar : 0 < UnequalPatienceComputeGE.aggPatience βi x :=
    lt_of_lt_of_le hb0 hlower
  have hβbar1 : UnequalPatienceComputeGE.aggPatience βi x < 1 :=
    lt_of_le_of_lt hupper hB1
  have hstationary :=
    PartialDepreciationHouseholdSaving.stationary_share (γ := γ) hβbar
      hβbar1 hδ hδ1 hA hα (hK t) (hL t) (hC t)
  refine ⟨hlower, hupper,
    fun i => hagg.2.2.2.2 A α γ δ a0 L C t i,
    PartialDepreciationHouseholdSaving.saving_share_partial hA hK
      hL hC t,
    hstationary.1,
    HouseholdSaving.saving_pinned S hs hβbar hβbar1 hδ,
    OwnerSavingPath.saving_share H hβbar hδ1.le hK0 t,
    fun i => ?_⟩
  unfold derivedS
  rw [hagg.2.2.1 i]

open Classical in
/-- **NEGATIVE: no distribution-free derived share.** At unit
capital and output with `α = δ = 1/2`, patience `1/2` versus `3/4`
give derived shares `0` versus `1/4` at the respective vertices:
the derived share moves with the distribution. -/
theorem derivedS_distribution_dependent_NEGATIVE :
    derivedS (1 / 2) (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        ![1, 0] (1 / 2) 1 1 = 0 ∧
    derivedS (1 / 2) (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        ![0, 1] (1 / 2) 1 1 = 1 / 4 ∧
    derivedS (1 / 2) (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        ![1, 0] (1 / 2) 1 1
      ≠ derivedS (1 / 2) (![1 / 2, 3 / 4] : Fin 2 → ℝ)
          ![0, 1] (1 / 2) 1 1 := by
  have hv0 : UnequalPatienceComputeGE.aggPatience
      (![1 / 2, 3 / 4] : Fin 2 → ℝ) ![1, 0] = 1 / 2 := by
    unfold UnequalPatienceComputeGE.aggPatience
    rw [Fin.sum_univ_two]
    norm_num
  have hv1 : UnequalPatienceComputeGE.aggPatience
      (![1 / 2, 3 / 4] : Fin 2 → ℝ) ![0, 1] = 3 / 4 := by
    unfold UnequalPatienceComputeGE.aggPatience
    rw [Fin.sum_univ_two]
    norm_num
  have h0 : derivedS (1 / 2) (![1 / 2, 3 / 4] : Fin 2 → ℝ)
      ![1, 0] (1 / 2) 1 1 = 0 := by
    unfold derivedS
    rw [hv0]
    norm_num [PartialDepreciationHouseholdSaving.saveShare]
  have h1 : derivedS (1 / 2) (![1 / 2, 3 / 4] : Fin 2 → ℝ)
      ![0, 1] (1 / 2) 1 1 = 1 / 4 := by
    unfold derivedS
    rw [hv1]
    norm_num [PartialDepreciationHouseholdSaving.saveShare]
  exact ⟨h0, h1, by rw [h0, h1]; norm_num⟩

/-- **Non-vacuity witness.** Patience `(1/2, 3/4)` at equal
shares: simplex, bounds, aggregate patience `5/8`, derived share
`1/8` at `α = δ = 1/2`, `K = Y = 1`. -/
theorem witness_concrete :
    VotedOwnership.Simplex (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∧
    UnequalPatienceComputeGE.aggPatience
        (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 5 / 8 ∧
    derivedS (1 / 2) (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) (1 / 2) 1 1 = 1 / 8 := by
  have hagg : UnequalPatienceComputeGE.aggPatience
        (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 5 / 8 := by
    unfold UnequalPatienceComputeGE.aggPatience
    rw [Fin.sum_univ_two]
    norm_num
  refine ⟨⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩, hagg, ?_⟩
  unfold derivedS
  rw [hagg]
  norm_num [PartialDepreciationHouseholdSaving.saveShare]


/-- **Strict witness.** The headline applied at one type:
patience and share `1 / 2` and `1`, bounds `1 / 2` and `3 / 4`,
`A = 1`, `α = δ = 1 / 2`, compute exponent `1 / 4`, unit paths,
stationary tuple `K = L = w = r = 1 / 2`, `γs = 1`, hours
`1 / 2`, shares `1`, saving share `1 / 2`. Policy wealth is
positive at every date by induction: the gross return is
`1 / 2` plus a positive rent. The full headline conclusion is
stated through the application below; its legs are the bounds,
Euler, next-wealth, `sstar`, stationary-pin, owner-path and
vertex legs at these values. -/
theorem headline_witness :
    (1 / 2 : ℝ) ≤ UnequalPatienceComputeGE.aggPatience
        (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) ∧
      UnequalPatienceComputeGE.aggPatience
          (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
        ≤ 3 / 4 ∧
      (∀ i : Fin 1,
        PartialDepreciationHouseholdSaving.policyCons 1 (1 / 2)
            (1 / 4) ((fun _ : Fin 1 => (1 / 2 : ℝ)) i) (1 / 2) 1
            (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (0 + 1)
          = (fun _ : Fin 1 => (1 / 2 : ℝ)) i
            * PartialDepreciationHouseholdSaving.grossReturn 1
                (1 / 2) (1 / 4) (1 / 2)
                (PartialDepreciationHouseholdSaving.policyWealth 1
                  (1 / 2) (1 / 4)
                  ((fun _ : Fin 1 => (1 / 2 : ℝ)) i) (1 / 2) 1
                  (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 0)
                ((fun _ : ℕ => (1 : ℝ)) 0)
                ((fun _ : ℕ => (1 : ℝ)) 0)
            * PartialDepreciationHouseholdSaving.policyCons 1
                (1 / 2) (1 / 4)
                ((fun _ : Fin 1 => (1 / 2 : ℝ)) i) (1 / 2) 1
                (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) 0) := by
  have hagg : UnequalPatienceComputeGE.aggPatience
      (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
      = 1 / 2 := by
    unfold UnequalPatienceComputeGE.aggPatience
    simp
  have hK : ∀ t, 0 < PartialDepreciationHouseholdSaving.policyWealth
      1 (1 / 2) (1 / 4)
      (UnequalPatienceComputeGE.aggPatience
        (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)))
      (1 / 2) 1 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) t := by
    rw [hagg]
    intro t
    induction t with
    | zero => norm_num [PartialDepreciationHouseholdSaving.policyWealth]
    | succ t ih =>
      have hrent : 0 < ComputeAugmentedProduction.rentC 1 (1 / 2)
          (1 / 4)
          (PartialDepreciationHouseholdSaving.policyWealth 1 (1 / 2)
            (1 / 4) (1 / 2) (1 / 2) 1 (fun _ => (1 : ℝ))
            (fun _ => (1 : ℝ)) t) 1 1 := by
        unfold ComputeAugmentedProduction.rentC
        positivity
      show 0 < (1 / 2 : ℝ)
        * PartialDepreciationHouseholdSaving.grossReturn 1 (1 / 2)
            (1 / 4) (1 / 2)
            (PartialDepreciationHouseholdSaving.policyWealth 1
              (1 / 2) (1 / 4) (1 / 2) (1 / 2) 1
              (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) t) 1 1
        * PartialDepreciationHouseholdSaving.policyWealth 1 (1 / 2)
            (1 / 4) (1 / 2) (1 / 2) 1 (fun _ => (1 : ℝ))
            (fun _ => (1 : ℝ)) t
      unfold PartialDepreciationHouseholdSaving.grossReturn
      positivity
  have hS : IntegratedStationary.IsStationary
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ))
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
      1 (1 / 2) (1 / 2) (1 / 2) (1 / 2)
      (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1
      (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) := by
    refine ⟨by norm_num, by norm_num, fun _ => by norm_num,
      fun _ => ?_, by simp, ?_, ?_, ?_, ?_, ?_,
      ⟨fun _ => by norm_num, by simp⟩⟩
    · show HouseholdPlan.Intra (1 / 2) 1
        (0 + (1 / 2) * (1 / 2)) (1 / 2)
      unfold HouseholdPlan.Intra
      constructor <;> norm_num
    · show (1 / 2 : ℝ) = FactorPrices.wage 1 (1 / 2) (1 / 2) (1 / 2)
      unfold FactorPrices.wage
      have hpow : (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
          * (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num
      rw [mul_assoc ((1 - 1 / 2 : ℝ) * 1) _ _, hpow]
      norm_num
    · show (1 / 2 : ℝ) = FactorPrices.rent 1 (1 / 2) (1 / 2) (1 / 2)
      unfold FactorPrices.rent
      have hpow : (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) - 1)
          * (1 / 2 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num
      rw [mul_assoc ((1 / 2 : ℝ) * 1) _ _, hpow]
      norm_num
    · show (1 / 2 : ℝ)
        = (1 / 2) * FactorPrices.output 1 (1 / 2) (1 / 2) (1 / 2)
          + (1 - 1 / 2) * (1 / 2)
      unfold FactorPrices.output
      have hpow : (1 / 2 : ℝ) ^ (1 / 2 : ℝ)
          * (1 / 2 : ℝ) ^ (1 - (1 / 2 : ℝ)) = 1 / 2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
        norm_num
      rw [mul_assoc (1 : ℝ) _ _, hpow]
      norm_num
    · unfold EnterpriseInvest.Finances EnterpriseInvest.invest
      norm_num
    · funext i
      norm_num [ConstrainedShares.stepK, VotedOwnership.issue,
        ConstrainedShares.saveStep]
  have h := s_aggregate_derived_PARTIAL
    (βi := fun _ : Fin 1 => (1 / 2 : ℝ))
    (x := fun _ : Fin 1 => (1 : ℝ)) (b := 1 / 2) (B := 3 / 4)
    (A := 1) (α := 1 / 2) (γ := 1 / 4) (δ := 1 / 2) (a0 := 1)
    (L := fun _ => (1 : ℝ)) (C := fun _ => (1 : ℝ))
    (μ := fun _ : Fin 1 => (1 : ℝ)) (m := fun _ : Fin 1 => (0 : ℝ))
    (φ := fun _ : Fin 1 => (1 : ℝ)) (κ := fun _ : Fin 1 => (1 : ℝ))
    (i0 := 0) (K0 := 1) (s := 1 / 2) (lam := 1 / 2)
    (Kstat := 1 / 2) (Lstat := 1 / 2) (w := 1 / 2) (r := 1 / 2)
    (γs := 1) (ℓ := fun _ : Fin 1 => (1 / 2 : ℝ))
    (xstat := fun _ : Fin 1 => (1 : ℝ))
    ⟨fun _ => by norm_num, by simp⟩
    (fun _ => by norm_num) (fun _ => by norm_num)
    (by norm_num) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num) hK (fun _ => one_pos)
    (fun _ => one_pos) 0
    ⟨fun _ => by norm_num, fun _ => by norm_num,
      fun _ => by norm_num, by norm_num, by norm_num, one_pos,
      rfl, by norm_num⟩
    one_pos hS (by norm_num)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Strict NEGATIVE: simplex hypothesis `hx` dropped.** Same
patience `(1 / 2, 3 / 4)` and bound `3 / 4` with shares `(2, 0)`
in place of a simplex distribution: aggregate patience is `1`,
above the bound, so the upper-bound leg fails. -/
theorem simplex_drop_NEGATIVE :
    ¬ UnequalPatienceComputeGE.aggPatience
        (![1 / 2, 3 / 4] : Fin 2 → ℝ) ![2, 0] ≤ 3 / 4 := by
  unfold UnequalPatienceComputeGE.aggPatience
  rw [Fin.sum_univ_two]
  norm_num

end SAggregateDerived

#print axioms SAggregateDerived.derivedS
#print axioms SAggregateDerived.s_aggregate_derived_PARTIAL
#print axioms SAggregateDerived.derivedS_distribution_dependent_NEGATIVE
#print axioms SAggregateDerived.witness_concrete

#print axioms SAggregateDerived.headline_witness
#print axioms SAggregateDerived.simplex_drop_NEGATIVE
