/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MultiSectorProductionNetwork
import JointGoodsLabourComputeClearing
import PartialDepreciationHouseholdSaving
import UnequalPatienceComputeGE

/-!
# Multi-sector restated in derived coordinates (Stage 1723)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1716 closure drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
network, clearing or saving object and imports no neighbouring stage.

**Headline.** `multi_sector_derived_coordinates_PARTIAL` restates
Stage 1660 `multi_sector_joint_equilibrium_bridge` with the
consumption/investment coordinates substituted by derived
expressions: with derived aggregate saving share
`sDer = PartialDepreciationHouseholdSaving.saveShare α
(UnequalPatienceComputeGE.aggPatience βi dist) δ K Y`
(Stage 1177 share at Stage 1181 distribution-weighted patience,
the Stage 1670 derived-`s` object written out from base, since
drafts are not imported), consumption is
`(1 - sDer) * (w * L + r * K)` and investment is
`sDer * (w * L + r * K)`. Aggregate patience lies between the
type bounds (Stage 1181
`aggregate_saving_heterogeneous`), the sector gross output is
the unique non-negative serving vector dominating final demand,
and the scalar clearing identities hold at the substituted
coordinates. The substitution is definitional in the statement;
no second tuple is conjoined.

**Kill criterion applied.** The `JointClearing` hypothesis at
the substituted coordinates, the network final demand, and
admissibility remain supplied: deriving final demand from
household choices at sector prices, sector prices themselves,
derived `m_i` dividend incomes inside the sector tuple, and
identification of gross output with scalar output would each
need new supplied fields. Per the kill criterion the stage
stops at PARTIAL and does not conjoin those unidentified legs.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Network `N`, admissibility, final demand; scalar `A α γ K L C w r p Mh q a` and positivity | Supplied |
| Patience `βi`, distribution `dist` on the simplex, bounds `b ≤ βi i ≤ B`, depreciation `δ` | Supplied |
| `JointClearing` at the substituted consumption/investment coordinates | Supplied hypothesis; kill-criterion residual |
| Aggregate patience between type bounds; `sDer` as explicit function of `dist` | Derived (Stages 1181/1177) |
| Consumption/investment as `(1 - sDer)`/`sDer` shares of factor incomes | Derived by substitution in the statement |
| Unique gross output, sectorwise domination, scalar clearing identities | Derived in-proof (Stages 1347/1174, the Stage 1660 bridge legs) |
| Sector prices, derived final demand, `m_i` in-tuple, gross = scalar output identification | Not claimed; PARTIAL residual |

**NEGATIVE.** Productivity is not feasibility (Stage 1347
`negative_productive_not_feasible`, Stage 1660 NEGATIVE): the admissible gate-failure
network has no feasible gross output, in derived coordinates
exactly as before.

**Non-vacuity.** Two-sector witness network (Stage 1347
`witness_two_sector`) and derived share `1/8` at patience
`(1/2, 3/4)`, equal distribution, `α = δ = 1/2`, `K = Y = 1`
(Stage 1670 witness values, recomputed from base).

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the two-sector witness network, unit stocks, `A = 1`, `α = 1/2`, `γ = 1/4`, wage `1/4`, rent and compute price `1/2` and `1/4`, patience `![1/2, 3/4]` at equal distribution. `distribution_drop_NEGATIVE` drops the distribution simplex at `![1, 1]`; aggregate patience breaks the upper bound leg. Hollow leg named: consumption plus investment equals factor income by `(1 - s) + s` algebra.

**Status: PARTIAL (BRIDGE restatement). Multi-sector bridge in
derived `s` coordinates; clearing tuple and final demand still
supplied, by the kill criterion.**
-/

namespace MultiSectorDerivedCoordinates

/-- **Headline (BRIDGE, PARTIAL).** Stage 1660 multi-sector
bridge with consumption/investment substituted by the derived
aggregate saving share at distribution-weighted patience, and
aggregate patience between the type bounds. -/
theorem multi_sector_derived_coordinates_PARTIAL
    {ι κ θ I : Type*} [Fintype ι] [Fintype κ] [Fintype θ]
    [Fintype I]
    (N : MultiSectorProductionNetwork.Network ι κ)
    (hN : MultiSectorProductionNetwork.Admissible N)
    (A α γ K L C w r p Mh δ b B : ℝ) (q a : θ → ℝ)
    (βi dist : I → ℝ)
    (hdist : VotedOwnership.Simplex dist)
    (hb : ∀ i, b ≤ βi i) (hB : ∀ i, βi i ≤ B)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p)
    (hJoint : JointGoodsLabourComputeClearing.JointClearing
      A α γ K L C w r p
      ((1 - PartialDepreciationHouseholdSaving.saveShare α
          (UnequalPatienceComputeGE.aggPatience βi dist) δ K
          (ComputeAugmentedProduction.Y A α γ K L C))
        * (w * L + r * K))
      (PartialDepreciationHouseholdSaving.saveShare α
          (UnequalPatienceComputeGE.aggPatience βi dist) δ K
          (ComputeAugmentedProduction.Y A α γ K L C)
        * (w * L + r * K))
      Mh q a) :
    b ≤ UnequalPatienceComputeGE.aggPatience βi dist ∧
    UnequalPatienceComputeGE.aggPatience βi dist ≤ B ∧
    ∃ x : ι → ℝ, (∀ j : ι, 0 ≤ x j) ∧
      MultiSectorProductionNetwork.Serves N x ∧
      (∀ j : ι, N.finalDemand j ≤ x j) ∧
      (∀ y : ι → ℝ, (∀ j : ι, 0 ≤ y j) →
        MultiSectorProductionNetwork.Serves N y → y = x) ∧
      (w * L + r * K + p * C
          = ComputeAugmentedProduction.Y A α γ K L C ∧
        w * L + r * K
          = GoodsComputeResourceConstraint.netOutput
              A α γ K L C q a ∧
        Mh = γ * ComputeAugmentedProduction.Y A α γ K L C ∧
        (1 - PartialDepreciationHouseholdSaving.saveShare α
            (UnequalPatienceComputeGE.aggPatience βi dist) δ K
            (ComputeAugmentedProduction.Y A α γ K L C))
          * (w * L + r * K)
        + PartialDepreciationHouseholdSaving.saveShare α
            (UnequalPatienceComputeGE.aggPatience βi dist) δ K
            (ComputeAugmentedProduction.Y A α γ K L C)
          * (w * L + r * K)
          = w * L + r * K ∧
        NetOutputAfterComputeCosts.inputDiversion q a C = Mh) := by
  have hagg :=
    UnequalPatienceComputeGE.aggregate_saving_heterogeneous
      (β := βi)
  obtain ⟨x, hx, huniq⟩ :=
    MultiSectorProductionNetwork.gross_exists_unique N hN
  have hclear :=
    JointGoodsLabourComputeClearing.joint_clearing_consistent
      A α γ K L C w r p _ _ Mh q a hA hK hL hγ hγ1 hp hJoint
  exact ⟨hagg.2.1 dist hdist b hb, hagg.1 dist hdist B hB,
    x, hx.1, hx.2,
    fun j => MultiSectorProductionNetwork.gross_ge_final
      N hN.A_nonneg x hx.1 hx.2 j,
    fun y hy0 hyserves => huniq y ⟨hy0, hyserves⟩, hclear⟩

/-- **NEGATIVE.** Productivity is not feasibility (Stage 1660):
the admissible gate-failure network has no feasible gross
output. -/
theorem productive_not_feasible_NEGATIVE :
    MultiSectorProductionNetwork.Admissible
        MultiSectorProductionNetwork.gateFailureNetwork ∧
      ¬ ∃ x : Unit → ℝ,
        MultiSectorProductionNetwork.Feasible
          MultiSectorProductionNetwork.gateFailureNetwork x :=
  MultiSectorProductionNetwork.negative_productive_not_feasible

/-- **Non-vacuity witness.** Two-sector witness network with
unique serving gross output, and derived share `1/8` at the
Stage 1670 witness values. -/
theorem witness_concrete :
    MultiSectorProductionNetwork.Admissible
        MultiSectorProductionNetwork.witnessNetwork ∧
    (∃! x : Fin 2 → ℝ, (∀ j : Fin 2, 0 ≤ x j) ∧
      MultiSectorProductionNetwork.Serves
        MultiSectorProductionNetwork.witnessNetwork x) ∧
    PartialDepreciationHouseholdSaving.saveShare (1 / 2)
        (UnequalPatienceComputeGE.aggPatience
          (![1 / 2, 3 / 4] : Fin 2 → ℝ)
          (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (1 / 2) 1 1 = 1 / 8 := by
  obtain ⟨hadm, -, -, -, -⟩ :=
    MultiSectorProductionNetwork.witness_two_sector
  have huniq :=
    MultiSectorProductionNetwork.gross_exists_unique
      MultiSectorProductionNetwork.witnessNetwork hadm
  have hagg : UnequalPatienceComputeGE.aggPatience
        (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 5 / 8 := by
    unfold UnequalPatienceComputeGE.aggPatience
    rw [Fin.sum_univ_two]
    norm_num
  refine ⟨hadm, huniq, ?_⟩
  rw [hagg]
  norm_num [PartialDepreciationHouseholdSaving.saveShare]

/-- **Strict witness.** The headline at the two-sector witness
network, `A = 1`, `α = 1/2`, `γ = 1/4`, unit `K`, `L`, `C`,
wage `1/4`, rent `1/2`, compute price `1/4`, household spending
`1/4`, patience `![1/2, 3/4]` at equal distribution, bounds
`1/2` and `3/4`. Joint clearing is checked field by field. -/
theorem headline_witness :
    (1 / 2 : ℝ) ≤ UnequalPatienceComputeGE.aggPatience
        ![1 / 2, 3 / 4] ![1 / 2, 1 / 2] ∧
    UnequalPatienceComputeGE.aggPatience ![1 / 2, 3 / 4]
        ![1 / 2, 1 / 2] ≤ 3 / 4 ∧
    ∃ x : Fin 2 → ℝ, (∀ j : Fin 2, 0 ≤ x j) ∧
      MultiSectorProductionNetwork.Serves
        MultiSectorProductionNetwork.witnessNetwork x ∧
      (∀ j : Fin 2,
        MultiSectorProductionNetwork.witnessNetwork.finalDemand j
          ≤ x j) ∧
      (∀ y : Fin 2 → ℝ, (∀ j : Fin 2, 0 ≤ y j) →
        MultiSectorProductionNetwork.Serves
          MultiSectorProductionNetwork.witnessNetwork y → y = x) ∧
      ((1 / 4 : ℝ) * 1 + (1 / 2) * 1 + (1 / 4) * 1
          = ComputeAugmentedProduction.Y 1 (1 / 2) (1 / 4) 1 1 1 ∧
        (1 / 4 : ℝ) * 1 + (1 / 2) * 1
          = GoodsComputeResourceConstraint.netOutput 1 (1 / 2)
              (1 / 4) 1 1 1 (fun _ : Fin 1 => (1 / 4 : ℝ))
              (fun _ : Fin 1 => (1 : ℝ)) ∧
        (1 / 4 : ℝ)
          = (1 / 4) * ComputeAugmentedProduction.Y 1 (1 / 2)
              (1 / 4) 1 1 1 ∧
        (1 - PartialDepreciationHouseholdSaving.saveShare (1 / 2)
            (UnequalPatienceComputeGE.aggPatience ![1 / 2, 3 / 4]
              ![1 / 2, 1 / 2]) (1 / 2) 1
            (ComputeAugmentedProduction.Y 1 (1 / 2) (1 / 4)
              1 1 1))
          * ((1 / 4 : ℝ) * 1 + (1 / 2) * 1)
        + PartialDepreciationHouseholdSaving.saveShare (1 / 2)
            (UnequalPatienceComputeGE.aggPatience ![1 / 2, 3 / 4]
              ![1 / 2, 1 / 2]) (1 / 2) 1
            (ComputeAugmentedProduction.Y 1 (1 / 2) (1 / 4)
              1 1 1)
          * ((1 / 4 : ℝ) * 1 + (1 / 2) * 1)
          = (1 / 4 : ℝ) * 1 + (1 / 2) * 1 ∧
        NetOutputAfterComputeCosts.inputDiversion
            (fun _ : Fin 1 => (1 / 4 : ℝ))
            (fun _ : Fin 1 => (1 : ℝ)) 1 = 1 / 4) := by
  obtain ⟨hadm, -, -, -, -⟩ :=
    MultiSectorProductionNetwork.witness_two_sector
  have hY : ComputeAugmentedProduction.Y 1 (1 / 2) (1 / 4)
      1 1 1 = 1 := by
    simp [ComputeAugmentedProduction.Y]
  have hagg : UnequalPatienceComputeGE.aggPatience
        (![1 / 2, 3 / 4] : Fin 2 → ℝ)
        (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 5 / 8 := by
    unfold UnequalPatienceComputeGE.aggPatience
    rw [Fin.sum_univ_two]
    norm_num
  have hsDer : PartialDepreciationHouseholdSaving.saveShare
        (1 / 2)
        (UnequalPatienceComputeGE.aggPatience ![1 / 2, 3 / 4]
          ![1 / 2, 1 / 2]) (1 / 2) 1
        (ComputeAugmentedProduction.Y 1 (1 / 2) (1 / 4) 1 1 1)
      = 1 / 8 := by
    rw [hY, hagg]
    norm_num [PartialDepreciationHouseholdSaving.saveShare]
  have hJoint : JointGoodsLabourComputeClearing.JointClearing
      1 (1 / 2) (1 / 4) 1 1 1 (1 / 4) (1 / 2) (1 / 4)
      ((1 - PartialDepreciationHouseholdSaving.saveShare (1 / 2)
          (UnequalPatienceComputeGE.aggPatience ![1 / 2, 3 / 4]
            ![1 / 2, 1 / 2]) (1 / 2) 1
          (ComputeAugmentedProduction.Y 1 (1 / 2) (1 / 4)
            1 1 1)) * ((1 / 4 : ℝ) * 1 + (1 / 2) * 1))
      (PartialDepreciationHouseholdSaving.saveShare (1 / 2)
          (UnequalPatienceComputeGE.aggPatience ![1 / 2, 3 / 4]
            ![1 / 2, 1 / 2]) (1 / 2) 1
          (ComputeAugmentedProduction.Y 1 (1 / 2) (1 / 4)
            1 1 1) * ((1 / 4 : ℝ) * 1 + (1 / 2) * 1))
      (1 / 4) (fun _ : Fin 1 => (1 / 4 : ℝ))
      (fun _ : Fin 1 => (1 : ℝ)) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsDer]; norm_num
    · rw [hsDer]; norm_num
    · rw [hsDer, hY]
      norm_num [GoodsComputeResourceConstraint.resourceCostOf,
        JointComputeFactorChoice.unitCost]
    · norm_num [ComputeAugmentedProduction.wageC]
    · norm_num [ComputeAugmentedProduction.rentC]
    · norm_num [JointComputeFactorChoice.unitCost]
    · norm_num
    · simp [FirmOptimalComputeDemand.Cstar,
        FirmOptimalComputeDemand.base]
  exact multi_sector_derived_coordinates_PARTIAL
    MultiSectorProductionNetwork.witnessNetwork hadm 1 (1 / 2)
    (1 / 4) 1 1 1 (1 / 4) (1 / 2) (1 / 4) (1 / 4) (1 / 2)
    (1 / 2) (3 / 4) (fun _ => 1 / 4) (fun _ => 1)
    ![1 / 2, 3 / 4] ![1 / 2, 1 / 2]
    ⟨fun i => by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)
    one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) hJoint

/-- **Strict NEGATIVE.** Distribution simplex hypothesis
dropped at `![1, 1]` with the same patience and bounds:
aggregate patience is `5/4`, above the upper bound `3/4`. -/
theorem distribution_drop_NEGATIVE :
    ¬ VotedOwnership.Simplex (![1, 1] : Fin 2 → ℝ) ∧
      ¬ ((1 / 2 : ℝ) ≤ UnequalPatienceComputeGE.aggPatience
            ![1 / 2, 3 / 4] ![1, 1] ∧
          UnequalPatienceComputeGE.aggPatience ![1 / 2, 3 / 4]
            ![1, 1] ≤ 3 / 4) := by
  refine ⟨by norm_num [VotedOwnership.Simplex, Fin.sum_univ_two],
    ?_⟩
  rintro ⟨-, hle⟩
  unfold UnequalPatienceComputeGE.aggPatience at hle
  rw [Fin.sum_univ_two] at hle
  norm_num at hle


end MultiSectorDerivedCoordinates

#print axioms
  MultiSectorDerivedCoordinates.multi_sector_derived_coordinates_PARTIAL
#print axioms
  MultiSectorDerivedCoordinates.productive_not_feasible_NEGATIVE
#print axioms MultiSectorDerivedCoordinates.witness_concrete
#print axioms MultiSectorDerivedCoordinates.headline_witness
#print axioms MultiSectorDerivedCoordinates.distribution_drop_NEGATIVE
