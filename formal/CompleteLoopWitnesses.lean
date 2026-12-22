/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopSavingWorkers
import CompleteLoopDisturbanceLaw
import CompleteLoopTrajLaw
import CompleteLoopClaims
import InstitutionalAccessCapstone1864

/-!
# Witnesses for the complete core

Every main theorem of the complete core needs a concrete economy where
its hypotheses hold together. This file supplies the ones the witness
census found missing, and adds NEGATIVEs that drop one hypothesis each.

Where a theorem's conclusion is long, the witness states it as the type
of the theorem applied at the concrete economy (`type_of%`): the
statement is the theorem's own conclusion at that economy, and the proof
is that application, so every hypothesis has been discharged there.

## Witnesses

- `production_worker_witness`: on the production witness `witY` (levy
  rate `1/2000`, no cost surge) workers' net income is positive, the
  return is positive, and income grows fast enough for a worker with
  patience `1/128`; so the worker clause of `chain_closes` and
  `workers_choose_no_claims_production` apply.
- `b5_witness`: `b5_same_path` and `b5_converges` on `witB5` (`witY`
  with one patience `1/2`).
- `households_witness`: `households_close`, `household_optimal` and
  `humanWealth_fixed_point` at `house_reg`.
- `complete_start_witness`: `complete_start_in_kernel` at `shrinkPar`.
- `survival_witness`: `institution_survives_forever` and
  `chain_survives_forever` under `altLaw`, a law that depends on the
  history (no disturbance on even dates, a budget cut on odd dates).
- Applied instances of `dated_crra_bellman`, `step_bellman`,
  `book_value_exact`, `price_tendsto_book_value`, `crra_owner_choice`,
  `owner_bellman` and `infinitePi_eq_trajLaw`.

## NEGATIVEs

- `production_worker_saves_NEGATIVE`: drop income growth (patience
  `1/2`); on the production path a worker who saves at date 0 does
  strictly better than one who consumes income.
- `start_outside_kernel_NEGATIVE`: drop `PriceCapacity` (output
  coefficient 8, so the patience-weighted growth factor is `3/2`); the
  start is outside the complete core's kernel.
- `nonviable_start_NEGATIVE`: drop the viable start (captured
  governance); the institution survives with probability zero.

Not built: a witness for `EndogenousLoopKappa.knife_edge_forced_any_policy`.
It needs the 1771 policy stock along a knife-edge path for every date.
-/

namespace CompleteLoopWitnesses

open Finset Filter Topology MeasureTheory
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  EndogenousLoopKappa CompleteLoopCore CompleteLoopProduction CompleteLoopWorkers
  CompleteLoopChain CompleteLoopJoins CompleteLoopHouseholds

/-! ## The worker clause on the production path -/

theorem witY_funding {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) (t : ℕ) :
    ((maintenanceAction (instPath canonicalInstitutionalState d t)).funding : ℝ) = 400 := by
  show ((4 * adminCost (instPath canonicalInstitutionalState d t) : ℕ) : ℝ) = 400
  rw [adminCost_instPath_of_no_surge _ hd]
  norm_num [adminCost, canonicalInstitutionalState]

/-- Workers' net income on the production witness: a twentieth of output. -/
theorem witY_income {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) (t : ℕ) :
    workerNetY witY (prodPathE witY (1 / 2000) canonicalInstitutionalState d t).econ
      = 4 / 5 * prodK witY t ^ (2 / 3 : ℝ) := by
  have hK : 0 < prodK witY t := prodK_pos witY witY_regular witY_band t
  show (1 - witY.α - witY.γ) * outY witY (prodK witY t) / witY.Lbar * witY.Lbar
      - 1 / 2000 * outY witY (prodK witY t)
        * ((maintenanceAction (instPath canonicalInstitutionalState d t)).funding : ℝ) = _
  rw [witY_funding hd, witY_out hK]
  norm_num [witY]
  ring

theorem witY_rpow_bounds (t : ℕ) :
    1 ≤ prodK witY t ^ (2 / 3 : ℝ) ∧ prodK witY t ^ (2 / 3 : ℝ) ≤ 16 ∧
      prodK witY t ^ (2 / 3 : ℝ) ≤ prodK witY t := by
  obtain ⟨h1, h64⟩ := capital_band witY witY_regular witY_band t
  refine ⟨Real.one_le_rpow h1 (by norm_num), ?_, ?_⟩
  · rw [← rpow64]; exact Real.rpow_le_rpow (by linarith) h64 (by norm_num)
  · conv_rhs => rw [← Real.rpow_one (prodK witY t)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

theorem witY_Rt_le (t : ℕ) : Rt witY t ≤ 8 := by
  have hK : 0 < prodK witY t := prodK_pos witY witY_regular witY_band t
  unfold Rt
  rw [witY_res hK, div_le_iff₀ hK]
  linarith [(witY_rpow_bounds t).2.2]

theorem witY_Rt_pos (t : ℕ) : 0 < Rt witY t := by
  have hK : 0 < prodK witY t := prodK_pos witY witY_regular witY_band t
  exact div_pos (res_pos witY_regular hK) hK

/-- **Witness of the worker clause.** -/
theorem production_worker_witness {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    (∀ t, 0 < workerNetY witY (prodPathE witY (1 / 2000) canonicalInstitutionalState d t).econ) ∧
    (∀ t, 0 < Rt witY t) ∧
    (∀ t, 1 / 128 * Rt witY (t + 1)
        * workerNetY witY (prodPathE witY (1 / 2000) canonicalInstitutionalState d t).econ
      ≤ workerNetY witY (prodPathE witY (1 / 2000) canonicalInstitutionalState d (t + 1)).econ) ∧
    ∀ T (c F : ℕ → ℝ),
      Feasible (fun t => workerNetY witY (prodPathE witY (1 / 2000) canonicalInstitutionalState
        d t).econ) (Rt witY) c F T →
      util (1 / 128) c T ≤ util (1 / 128) (fun t => workerNetY witY
        (prodPathE witY (1 / 2000) canonicalInstitutionalState d t).econ) T := by
  have hpos : ∀ t, 0 < workerNetY witY
      (prodPathE witY (1 / 2000) canonicalInstitutionalState d t).econ := fun t => by
    rw [witY_income hd]; linarith [(witY_rpow_bounds t).1]
  have hgrow : ∀ t, 1 / 128 * Rt witY (t + 1)
        * workerNetY witY (prodPathE witY (1 / 2000) canonicalInstitutionalState d t).econ
      ≤ workerNetY witY (prodPathE witY (1 / 2000) canonicalInstitutionalState d (t + 1)).econ := by
    intro t
    rw [witY_income hd, witY_income hd]
    have hR := witY_Rt_le (t + 1)
    have hR0 := witY_Rt_pos (t + 1)
    have hb := witY_rpow_bounds t
    have hb' := witY_rpow_bounds (t + 1)
    nlinarith [mul_le_mul hR hb.2.1 (by linarith [hb.1]) (by norm_num)]
  refine ⟨hpos, witY_Rt_pos, hgrow, fun T c F hF => ?_⟩
  exact ((chain_closes witY witY_regular witY_beta_lt_one witY_band witY_demand (1 / 2000)
    canonicalInstitutionalState canonical_institutional_viability d fun t => by
      rw [witY_funding hd]; norm_num [witY]).2.2 (1 / 128) (by norm_num) hpos hgrow T c F hF)

/-- **NEGATIVE: drop income growth.** A worker with patience `1/2` on the
production witness strictly gains by buying claims at date 0. -/
theorem production_worker_saves_NEGATIVE {d : ℕ → Disturbance}
    (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    ¬ (1 / 2 * Rt witY 1
        * workerNetY witY (prodPathE witY (1 / 2000) canonicalInstitutionalState d 0).econ
      ≤ workerNetY witY (prodPathE witY (1 / 2000) canonicalInstitutionalState d 1).econ) ∧
    ∃ c F : ℕ → ℝ,
      Feasible (fun t => workerNetY witY (prodPathE witY (1 / 2000) canonicalInstitutionalState
        d t).econ) (Rt witY) c F 2 ∧
      util (1 / 2) (fun t => workerNetY witY
        (prodPathE witY (1 / 2000) canonicalInstitutionalState d t).econ) 2 < util (1 / 2) c 2 := by
  have hpos : ∀ t, 0 < workerNetY witY
      (prodPathE witY (1 / 2000) canonicalInstitutionalState d t).econ := fun t => by
    rw [witY_income hd]; linarith [(witY_rpow_bounds t).1]
  have hgap : workerNetY witY (prodPathE witY (1 / 2000) canonicalInstitutionalState d 1).econ
      < 1 / 2 * Rt witY 1
        * workerNetY witY (prodPathE witY (1 / 2000) canonicalInstitutionalState d 0).econ := by
    rw [witY_income hd, witY_income hd, witY_K1]
    have h0 : prodK witY 0 = 64 := rfl
    have hR : Rt witY 1 = 8 * (40 : ℝ) ^ (2 / 3 : ℝ) / 40 := by
      unfold Rt; rw [witY_K1, witY_res (by norm_num)]
    rw [h0, rpow64, hR]
    have : 0 < (40 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    nlinarith
  exact ⟨not_le.mpr hgap,
    saving_strictly_better_NEGATIVE (by norm_num) hpos witY_Rt_pos hgap⟩

/-! ## B5 -/

/-- `witY` with one patience `1/2`. -/
noncomputable def witB5 : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { witY with β := fun _ => 1 / 2 }

theorem witB5_regular : Regular witB5 :=
  { witY_regular with β_pos := fun _ => by norm_num [witB5] }

/-- **Witness of B5.** -/
theorem b5_witness :
    (∀ t, prodK witB5 t = JointHouseholdSaving.Kp (witB5.α * CompleteLoopJoins.Atil witB5
      / CompleteLoopJoins.theta witB5) (CompleteLoopJoins.theta witB5) (1 / 2) witB5.K0 t) ∧
    Tendsto (prodK witB5) atTop (𝓝 (EndogenousStationaryGE.Ks (witB5.α * CompleteLoopJoins.Atil witB5
      / CompleteLoopJoins.theta witB5) (CompleteLoopJoins.theta witB5) (1 / 2))) :=
  ⟨b5_same_path witB5 witB5_regular rfl (fun _ => rfl),
    b5_converges witB5 witB5_regular rfl (fun _ => rfl) (by norm_num [witB5, witY])⟩

/-! ## Households on the AK core -/

theorem house_gb : ∀ j, growth housePar * housePar.β j ≤ 1 := household_witness.2.2.2.2.1

theorem house_cap : FirmOptimalComputeDemand.Cstar housePar.A housePar.α housePar.γ housePar.K0
    housePar.Lbar (JointComputeFactorChoice.unitCost housePar.q housePar.a)
      ≤ ∑ j, housePar.cap j := household_witness.2.2.2.2.2

/-- **Witness of `households_close`.** -/
theorem households_witness :
    type_of% (households_close house_reg house_gb house_cap canonical_institutional_viability) :=
  households_close house_reg house_gb house_cap canonical_institutional_viability

/-- **Witness of `household_optimal`.** -/
theorem household_optimal_witness : type_of% (household_optimal house_reg (0 : Fin 2)) :=
  household_optimal house_reg 0

/-- **Witness of `humanWealth_fixed_point`.** -/
theorem humanWealth_witness : type_of% (CompleteLoopHouseholds.humanWealth_fixed_point house_reg) :=
  CompleteLoopHouseholds.humanWealth_fixed_point house_reg

/-! ## The complete core's kernel -/

/-- **Witness of `complete_start_in_kernel`.** -/
theorem complete_start_witness :
    type_of% (complete_start_in_kernel shrinkPar shrinkPar_regular shrinkPar_priceCapacity
      canonical_institutional_viability) :=
  complete_start_in_kernel shrinkPar shrinkPar_regular shrinkPar_priceCapacity
    canonical_institutional_viability

/-- `shrinkPar` with output coefficient 8: growth factor 4. -/
noncomputable def growPar : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) := { shrinkPar with A := 8 }

/-- **NEGATIVE: drop `PriceCapacity`.** With growth factor 4 the
patience-weighted growth is `3/2`, capital leaves the safe set at date 1,
and the start is outside the kernel. -/
theorem start_outside_kernel_NEGATIVE :
    ¬ PriceCapacity growPar ∧
    (growPar.K0, growPar.x0, canonicalInstitutionalState)
      ∉ OWRV.RecursiveViability.Kern (compSys growPar) := by
  have hagg : aggPatience growPar growPar.x0 * growth growPar = 3 / 2 := by
    unfold aggPatience growth
    simp [growPar, shrinkPar, Fin.sum_univ_two]
    norm_num
  refine ⟨fun h => ?_, fun hk => ?_⟩
  · have := h.1 1
    norm_num [growPar, shrinkPar, growth] at this
  · obtain ⟨hsub, hstep⟩ := OWRV.RecursiveViability.kern_inv (compSys growPar)
    obtain ⟨a, ha⟩ := hstep _ hk
    have hK := (hsub (ha Disturbance.none (Set.mem_univ _))).2.1
    change aggPatience growPar growPar.x0 * growth growPar * growPar.K0 ≤ growPar.K0 at hK
    rw [hagg] at hK
    norm_num [growPar, shrinkPar] at hK

/-! ## Survival under a law -/

open CompleteLoopDisturbanceLaw OWRV.InfiniteSurvival

/-- The disturbance drawn after a history: none after an even number of
dates, a budget cut after an odd number. -/
def altDraw (h : List Disturbance) : Disturbance :=
  if Even h.length then Disturbance.none else Disturbance.budgetCut

/-- A law that depends on the history and never draws a cost surge. -/
noncomputable def altLaw (h : List Disturbance) (ω : Disturbance) : ℝ :=
  if ω = altDraw h then 1 else 0

theorem altLaw_nonneg (h : List Disturbance) (ω : Disturbance) : 0 ≤ altLaw h ω := by
  unfold altLaw; split_ifs <;> norm_num

theorem altLaw_sum (h : List Disturbance) : ∑ ω, altLaw h ω = 1 := by
  unfold altLaw
  rw [Finset.sum_ite_eq' Finset.univ (altDraw h) (fun _ => (1 : ℝ))]
  simp

theorem altLaw_no_surge (h : List Disturbance) : altLaw h Disturbance.costSurge = 0 := by
  have hne : Disturbance.costSurge ≠ altDraw h := by
    unfold altDraw; split_ifs <;> decide
  simp [altLaw, hne]

/-- **Witness of B3.** -/
theorem survival_witness :
    trajLaw altLaw altLaw_nonneg altLaw_sum {ω | ∀ t,
        InstitutionalViability (instPath canonicalInstitutionalState ω t) ∧
        instPath canonicalInstitutionalState ω t ∈ OWRV.RecursiveViability.Kern institutionalSys}
      = 1 ∧
    trajLaw altLaw altLaw_nonneg altLaw_sum {ω | ProdProperties witY (1 / 2000)
        canonicalInstitutionalState ω 1 64 (prodPathE witY (1 / 2000) canonicalInstitutionalState ω)}
      = 1 :=
  ⟨institution_survives_forever altLaw altLaw_nonneg altLaw_sum canonical_institutional_viability,
    chain_survives_forever altLaw altLaw_nonneg altLaw_sum altLaw_no_surge⟩

/-- **NEGATIVE: drop the viable start.** From captured governance the
institution is never viable, under any law. -/
theorem nonviable_start_NEGATIVE :
    ¬ InstitutionalViability { canonicalInstitutionalState with gov := capturedGovernance } ∧
    trajLaw altLaw altLaw_nonneg altLaw_sum {ω | ∀ t,
        InstitutionalViability
          (instPath { canonicalInstitutionalState with gov := capturedGovernance } ω t) ∧
        instPath { canonicalInstitutionalState with gov := capturedGovernance } ω t
          ∈ OWRV.RecursiveViability.Kern institutionalSys} = 0 := by
  have hnot := capstone_leg_drop_NEGATIVE.1
  refine ⟨hnot, ?_⟩
  have hempty : {ω : ℕ → Disturbance | ∀ t,
        InstitutionalViability
          (instPath { canonicalInstitutionalState with gov := capturedGovernance } ω t) ∧
        instPath { canonicalInstitutionalState with gov := capturedGovernance } ω t
          ∈ OWRV.RecursiveViability.Kern institutionalSys} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨0, fun h => hnot h.1⟩
  rw [hempty, measure_empty]

/-! ## Applied instances -/

/-- **Instance of `dated_crra_bellman`** on the changing-return path `negR`. -/
theorem dated_crra_bellman_instance :
    type_of% (CompleteLoopCRRADated.dated_crra_bellman CompleteLoopCRRADated.negHyp 0
      (W := 1) one_pos) :=
  CompleteLoopCRRADated.dated_crra_bellman CompleteLoopCRRADated.negHyp 0 one_pos

/-- **Instance of `step_bellman`**: curvature 2, patience `1/4`, return 1. -/
theorem step_bellman_instance :
    type_of% (CompleteLoopCRRADated.step_bellman (σ := 2) (β := 1 / 4) (R := 1) (z1 := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (W := 1) one_pos) :=
  CompleteLoopCRRADated.step_bellman (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) one_pos

/-- **Instance of `book_value_exact`**: patience `1/4, 1/2`, unit wealth. -/
theorem book_value_exact_instance :
    type_of% (CompleteLoopClaims.book_value_exact (H := Fin 2) ![1 / 4, 1 / 2] (fun _ => 1) 1
      (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
      (fun _ => one_pos) one_pos) :=
  CompleteLoopClaims.book_value_exact _ _ _ (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun _ => one_pos) one_pos

/-- **Instance of `price_tendsto_book_value`.** -/
theorem price_tendsto_book_value_instance :
    Tendsto (CompleteLoopClaims.e1Price (1 / 2) 1 1) (𝓝[>] 0) (𝓝 1) :=
  CompleteLoopClaims.price_tendsto_book_value (by norm_num) one_pos one_pos

/-- **Instance of `crra_owner_choice`**: curvature 2, patience `1/4`, return 1. -/
theorem crra_owner_choice_instance :
    type_of% (CompleteLoopCRRA.crra_owner_choice (σ := 2) (β := 1 / 4) (R := 1) (W := 1)
      (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num) one_pos) :=
  CompleteLoopCRRA.crra_owner_choice (by norm_num) (by norm_num) (by norm_num) one_pos
    (by norm_num) one_pos

/-- **Instance of `owner_bellman`** at `shrinkPar`, date 0, the first type. -/
theorem owner_bellman_instance :
    type_of% (owner_bellman shrinkPar shrinkPar_regular shrink_patience_lt_one 0 0) :=
  owner_bellman shrinkPar shrinkPar_regular shrink_patience_lt_one 0 0

/-- **Instance of `infinitePi_eq_trajLaw`**: disturbances with no shock at
every date. -/
theorem infinitePi_instance :
    type_of% (CompleteLoopTrajLaw.infinitePi_eq_trajLaw (Ω := Disturbance)
      (Measure.dirac Disturbance.none)) :=
  CompleteLoopTrajLaw.infinitePi_eq_trajLaw _

end CompleteLoopWitnesses

#print axioms CompleteLoopWitnesses.witY_funding
#print axioms CompleteLoopWitnesses.witY_income
#print axioms CompleteLoopWitnesses.witY_rpow_bounds
#print axioms CompleteLoopWitnesses.witY_Rt_le
#print axioms CompleteLoopWitnesses.witY_Rt_pos
#print axioms CompleteLoopWitnesses.production_worker_witness
#print axioms CompleteLoopWitnesses.production_worker_saves_NEGATIVE
#print axioms CompleteLoopWitnesses.witB5_regular
#print axioms CompleteLoopWitnesses.b5_witness
#print axioms CompleteLoopWitnesses.house_gb
#print axioms CompleteLoopWitnesses.house_cap
#print axioms CompleteLoopWitnesses.households_witness
#print axioms CompleteLoopWitnesses.household_optimal_witness
#print axioms CompleteLoopWitnesses.humanWealth_witness
#print axioms CompleteLoopWitnesses.complete_start_witness
#print axioms CompleteLoopWitnesses.start_outside_kernel_NEGATIVE
#print axioms CompleteLoopWitnesses.altLaw_nonneg
#print axioms CompleteLoopWitnesses.altLaw_sum
#print axioms CompleteLoopWitnesses.altLaw_no_surge
#print axioms CompleteLoopWitnesses.survival_witness
#print axioms CompleteLoopWitnesses.nonviable_start_NEGATIVE
#print axioms CompleteLoopWitnesses.dated_crra_bellman_instance
#print axioms CompleteLoopWitnesses.step_bellman_instance
#print axioms CompleteLoopWitnesses.book_value_exact_instance
#print axioms CompleteLoopWitnesses.price_tendsto_book_value_instance
#print axioms CompleteLoopWitnesses.crra_owner_choice_instance
#print axioms CompleteLoopWitnesses.owner_bellman_instance
#print axioms CompleteLoopWitnesses.infinitePi_instance
