/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHouseholds
import JointEndogenousEquilibriumCapstone
import EndogenousStationaryGE
import OWRVUpkeepBridge

/-!
# The interface map's joins on the complete core

**Status: PROVED.**

The interface map (19 Dec) lists joins between ESC pieces that no stage
delivered. This file builds them on the complete cores.

## W3: the 1656 kernel is an OWRV kernel

`escSys` reads the Stage 1321/1656 economy as one OWRV system: state
`Option EndogenousState`, action a derived selection with its successor,
one world move, a step that leaves for `none` (outside the safe set) when
the selection is not in the derived regime or the successor is not the
derived step, and safe set the invariant domain.

- `kern_eq_successorKernel` (**PROVED**): OWRV's kernel of `escSys` is
  exactly the image of ESC's `SuccessorViabilityKernel` (Stage 1324).
  So 1656's assumption `s0 ∈ SuccessorViabilityKernel` is OWRV kernel
  membership, and OWRV `recursive_iff` gives a strategy that keeps the
  economy in the domain at every horizon (`kernel_recursive`).
- `w3_witness`: Stage 1656's own witness state is OWRV-recursively viable.
- `w3_NEGATIVE`: Stage 1656's zero-hours state lies in the safe set and
  not in the OWRV kernel, so the kernel is a proper subset.
- `complete_start_in_kernel` (**PROVED**): the complete core's own start is
  in the OWRV kernel of the complete core's system, from primitives
  (`PriceCapacity`, a viable institution). In 1656 the start is
  assumed in a kernel; on the complete core kernel membership is derived.

## B5: 1131 is the full-depreciation, equal-patience production core

- `outY_power`: the price leg's output at firm-optimal compute is
  `Ã K^θ` with `θ = α/(1-γ)`.
- `b5_same_path` (**PROVED**): with `δ = 1` and one patience `b`, the
  production core's capital path is Stage 1131's path
  `JointHouseholdSaving.Kp` at elasticity `θ` and scale `α Ã/θ`.
  So 1131's `stationary_iff` and `converges` apply: capital converges to
  1131's `Ks` (`b5_converges`).
- `b5_unequal_patience_NEGATIVE`: with patience `1/8, 1/2` no single
  patience `b` gives 1131's path.

## B2: date-by-date ownership prices

- `b2_claim_price` (**PROVED**): with issuance and retirement of claims
  at one unit of goods per unit of capital, the only claim price at which
  the issuer's choice is optimal is book value `1`, and at that price
  the return on claims is `g = 1 - δ + α A`, the return the owners' optimal
  saving uses on the complete core.
- `b2_NEGATIVE`: at any other price the issuer has no optimal issuance.

The map's further step, reading each date's claim market as an instance
of the two-date existence results E1/E3, is not built here.

## B1: compute prices when capacity binds

This reverses the choice to pin the compute price at unit cost.

- `CompleteLoopCore.loop_closes_quantities` (**PROVED**): every
  conclusion of the complete core except the price holds with no
  capacity assumption.
- `clearing_at` (**PROVED**): at any positive capital the compute market
  clears at a unique price (Stage 1247's clearing, existence from
  `endogenous_clearing_exists`). The price is unit cost exactly when
  demand at unit cost fits capacity. The rent is never negative and is
  positive exactly when capacity binds.
- `b1_loop_closes` (**PROVED**): the complete core with the dated price
  at every date, for any regular economy.
- `b1_witness`: on the half-capacity economy, where the old core had no
  complete path, the loop closes and the date-zero price is above unit
  cost with positive rent.
- `b1_pinned_price_NEGATIVE`: on that economy the price pinned at unit
  cost does not clear at date zero.

## W4: compute rent into Stage 1139

- `w4_rent_upkeep` (**PROVED**): at every date, a project whose upkeep is
  paid from that date's compute rent is sustainable in Stage 1139's
  sense exactly when replacement is feasible and the rent covers its
  upkeep; the rent is positive exactly when capacity binds.
- `w4_witness`: on the binding economy a project with positive upkeep
  equal to the date-zero rent is sustainable.
- `w4_slack_NEGATIVE`: on a slack economy (`shrinkPar`) the rent is zero
  at every date, so a project with upkeep one is never sustainable.

**Limit.** Part of the levy goes to nobody. The maintenance action raises four times the administration cost, and one times that cost is used. The whole levy is counted as used up. The rest stays in the institution's budget until a budget cut removes it.

The later tree files close this leak: `CompleteLoopVoteTight` and `CompleteLoopVoteTreeJoin` name every
use of the levy. `CompleteLoopTreeRange` pays the compute rent to the owners of capital.
-/

namespace CompleteLoopJoins

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  EndogenousLoopGaps EndogenousLoopKappa CompleteLoopCore

/-! ## W3 -/

section W3

open WholeDomainSuccessorClosure EndogenousFiniteHorizonExistence
  DynamicComputeEquilibriumState EndogenousDateConsistency

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

open Classical in
/-- One step of the 1656 economy as an OWRV move. -/
noncomputable def escStep (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    Option (ESCBookBudgetDynamics.EndogenousState I P J) →
      DerivedSelection J × ESCBookBudgetDynamics.EndogenousState I P J → Unit →
      Option (ESCBookBudgetDynamics.EndogenousState I P J)
  | none, _, _ => none
  | some s, a, _ => if DerivedRegime par b s a.1 ∧ Step' par a.1 s a.2 then some a.2 else none

/-- **The 1656 economy as an OWRV system.** -/
noncomputable def escSys (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    OWRV.RecursiveViability.Sys (Option (ESCBookBudgetDynamics.EndogenousState I P J))
      (DerivedSelection J × ESCBookBudgetDynamics.EndogenousState I P J) Unit where
  F := escStep par b
  adm := fun _ => Set.univ
  K := {x | ∃ s, x = some s ∧ s ∈ InvariantDomainAndTruncation.InvariantStates par menu b}

omit [DecidableEq J] [Nonempty I] in
/-- **W3 (PROVED).** OWRV's kernel of the 1656 system is ESC's successor
viability kernel. -/
theorem kern_eq_successorKernel (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    OWRV.RecursiveViability.Kern (escSys (P := P) par menu b)
      = Option.some '' SuccessorViabilityKernel (P := P) par menu b := by
  classical
  ext x
  constructor
  · rintro ⟨C, ⟨hCK, hCinv⟩, hx⟩
    obtain ⟨s, rfl, -⟩ := hCK hx
    refine ⟨s, ?_, rfl⟩
    refine Set.mem_sUnion.mpr ⟨{s' | some s' ∈ C}, ?_, hx⟩
    intro s' hs'
    obtain ⟨s'', hs''eq, hdom⟩ := hCK hs'
    cases hs''eq
    refine ⟨hdom, ?_⟩
    obtain ⟨a, ha⟩ := hCinv (some s') hs'
    have hm := ha () (Set.mem_univ _)
    by_cases hv : DerivedRegime par b s' a.1 ∧ Step' par a.1 s' a.2
    · refine ⟨a.1, a.2, hv.1, hv.2, ?_⟩
      have : escStep par b (some s') a () = some a.2 := by simp [escStep, hv]
      show some a.2 ∈ C
      rw [← this]; exact hm
    · have : escStep par b (some s') a () = none := by simp [escStep, hv]
      change escStep par b (some s') a () ∈ C at hm
      rw [this] at hm
      obtain ⟨_, hnone, -⟩ := hCK hm
      exact absurd hnone (by simp)
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨G, hG, hsG⟩ := Set.mem_sUnion.mp hs
    refine ⟨Option.some '' G, ⟨?_, ?_⟩, ⟨s, hsG, rfl⟩⟩
    · rintro _ ⟨s', hs', rfl⟩
      exact ⟨s', rfl, (hG s' hs').1⟩
    · rintro _ ⟨s', hs', rfl⟩
      obtain ⟨-, sel, s'', hreg, hstep, hs''⟩ := hG s' hs'
      refine ⟨(sel, s''), fun w _ => ?_⟩
      have : escStep par b (some s') (sel, s'') w = some s'' := by
        cases w; simp [escStep, hreg, hstep]
      show escStep par b (some s') (sel, s'') w ∈ _
      rw [this]
      exact ⟨s'', hs'', rfl⟩

omit [DecidableEq J] [Nonempty I] in
/-- Every state of ESC's successor viability kernel is recursively
viable in OWRV's sense. -/
theorem kernel_recursive (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    {s : ESCBookBudgetDynamics.EndogenousState I P J}
    (hs : s ∈ SuccessorViabilityKernel (P := P) par menu b) :
    OWRV.RecursiveViability.Recursive (escSys (P := P) par menu b) (some s) := by
  obtain ⟨G, hG, hsG⟩ := Set.mem_sUnion.mp hs
  obtain ⟨-, sel, s', -⟩ := hG s hsG
  have : Nonempty (DerivedSelection J × ESCBookBudgetDynamics.EndogenousState I P J) :=
    ⟨(sel, s')⟩
  refine (OWRV.RecursiveViability.recursive_iff _ _).mpr ?_
  rw [kern_eq_successorKernel]
  exact ⟨s, hs, rfl⟩

end W3

/-- **W3 witness.** Stage 1656's witness state is recursively viable in
OWRV's sense. -/
theorem w3_witness :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1)),
      s0.K = 1 ∧ OWRV.RecursiveViability.Recursive (escSys (P := Unit) par menu b) (some s0) := by
  obtain ⟨par, -, menu, b, s0, -, -, hker, -, hK, -⟩ :=
    JointEndogenousEquilibriumCapstone.witness_concrete
  exact ⟨par, menu, b, s0, hK, kernel_recursive par menu b hker⟩

/-- **W3 NEGATIVE.** Stage 1656's zero-hours state is in the safe set
and outside the OWRV kernel: the kernel is a proper subset of the safe
set, so kernel membership is a real condition. -/
theorem w3_NEGATIVE :
    some WholeDomainSuccessorClosure.zeroHoursState ∈
        (escSys (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds).K ∧
      some WholeDomainSuccessorClosure.zeroHoursState ∉
        OWRV.RecursiveViability.Kern (escSys (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds) := by
  obtain ⟨hdom, hnot, -, -⟩ := JointEndogenousEquilibriumCapstone.feasible_not_selected_NEGATIVE
  refine ⟨⟨_, rfl, hdom⟩, ?_⟩
  rw [kern_eq_successorKernel]
  rintro ⟨s, hs, hseq⟩
  cases hseq
  exact hnot hs

/-! ### The complete core's own kernel -/

section CompleteKernel

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [Nonempty I]

/-- The complete core's state: capital, shares, institution. -/
abbrev CState (I : Type*) := ℝ × (I → ℝ) × InstitutionalState

/-- **The complete core as an OWRV system.** No owner action (owners
follow their optimal rule); the world move is the disturbance. -/
noncomputable def compSys (P : CanonicalPrimitives I κ J) :
    OWRV.RecursiveViability.Sys (CState I) Unit Disturbance where
  F := fun v _ w => (aggPatience P v.2.1 * growth P * v.1,
    ConstrainedShares.saveStep P.β v.2.1, successorState v.2.2 (maintenanceAction v.2.2) w)
  adm := fun _ => Set.univ
  K := {v | 0 < v.1 ∧ v.1 ≤ P.K0 ∧ (∀ i, 0 < v.2.1 i) ∧ (∑ i, v.2.1 i) = 1 ∧
    InstitutionalViability v.2.2}

/-- **The complete core's start is in its kernel (PROVED from
primitives).** Every state of the safe set prices compute at unit cost. -/
theorem complete_start_in_kernel (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hCap : PriceCapacity P) {x0 : InstitutionalState} (hx0 : InstitutionalViability x0) :
    (P.K0, P.x0, x0) ∈ OWRV.RecursiveViability.Kern (compSys P) ∧
    ∀ v ∈ OWRV.RecursiveViability.Kern (compSys P),
      FirmOptimalComputeDemand.Cstar P.A P.α P.γ v.1 P.Lbar
        (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j := by
  have hinv : OWRV.RecursiveViability.Inv (compSys P) (compSys P).K := by
    refine ⟨le_rfl, ?_⟩
    rintro ⟨K, x, s⟩ ⟨hK, hKle, hx, hxs, hs⟩
    refine ⟨(), fun w _ => ⟨?_, ?_, fun i => ?_, ?_, successor_preserves_viability s hs w⟩⟩
    · exact mul_pos (mul_pos (aggPatience_pos P hP.β_pos hx) (growth_pos hP)) hK
    · have hm : aggPatience P x * growth P ≤ 1 := by
        rw [agg_growth_eq]; exact wmean_le (fun i => (hx i).le) hxs hCap.1
      show aggPatience P x * growth P * K ≤ P.K0
      nlinarith [mul_pos (aggPatience_pos P hP.β_pos hx) (growth_pos hP)]
    · show 0 < ConstrainedShares.saveStep P.β x i
      unfold ConstrainedShares.saveStep
      exact div_pos (mul_pos (hP.β_pos i) (hx i))
        (Finset.sum_pos (fun j _ => mul_pos (hP.β_pos j) (hx j)) Finset.univ_nonempty)
    · show (∑ i, ConstrainedShares.saveStep P.β x i) = 1
      unfold ConstrainedShares.saveStep
      rw [← Finset.sum_div]
      exact div_self (Finset.sum_pos (fun j _ => mul_pos (hP.β_pos j) (hx j))
        Finset.univ_nonempty).ne'
  refine ⟨⟨_, hinv, hP.K0_pos, le_rfl, hP.x0_pos, hP.x0_sum, hx0⟩, ?_⟩
  rintro ⟨K, x, s⟩ hv
  obtain ⟨hK, hKle, -⟩ := (OWRV.RecursiveViability.kern_inv (compSys P)).1 hv
  exact le_trans (cstar_mono_K hP.A_pos.le hP.α_pos.le hP.γ_pos.le hP.γ_lt_one hP.Lbar_pos.le
    hP.unitCost_pos hK.le hKle) hCap.2

end CompleteKernel

/-! ## B5 -/

section B5

open CompleteLoopProduction

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- The output elasticity of capital after firm-optimal compute. -/
noncomputable def theta (P : CanonicalPrimitives I κ J) : ℝ := P.α / (1 - P.γ)

/-- The output scale after firm-optimal compute. -/
noncomputable def Atil (P : CanonicalPrimitives I κ J) : ℝ :=
  (P.A * P.Lbar ^ (1 - P.α - P.γ)) ^ (1 / (1 - P.γ)) * (P.γ / uc P) ^ (P.γ / (1 - P.γ))

/-- **Output at firm-optimal compute is a power of capital.** -/
theorem outY_power {P : CanonicalPrimitives I κ J} (hP : Regular P) {K : ℝ} (hK : 0 < K) :
    outY P K = Atil P * K ^ theta P := by
  have h1γ : 0 < 1 - P.γ := by linarith [hP.γ_lt_one]
  have hu : 0 < uc P := hP.unitCost_pos
  have hAL : 0 < P.A * P.Lbar ^ (1 - P.α - P.γ) :=
    mul_pos hP.A_pos (Real.rpow_pos_of_pos hP.Lbar_pos _)
  have hKa : 0 < K ^ P.α := Real.rpow_pos_of_pos hK _
  have hb : FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar
      = P.A * P.Lbar ^ (1 - P.α - P.γ) * K ^ P.α := by
    unfold FirmOptimalComputeDemand.base; ring
  have hbpos : 0 < FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar := by
    rw [hb]; exact mul_pos hAL hKa
  have hgu : 0 < P.γ / uc P := div_pos hP.γ_pos hu
  unfold outY computeAt FirmOptimalComputeDemand.Cstar
  rw [← Real.rpow_mul (div_pos (mul_pos hP.γ_pos hbpos) hu).le,
    show P.γ * FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar / uc P
      = P.γ / uc P * FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar by ring,
    Real.mul_rpow hgu.le hbpos.le]
  have hsplit : FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar
        * FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar ^ (1 / (1 - P.γ) * P.γ)
      = FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar ^ (1 / (1 - P.γ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar)]
    rw [← Real.rpow_add hbpos]
    congr 1
    field_simp
    ring
  have e1 : 1 / (1 - P.γ) * P.γ = P.γ / (1 - P.γ) := by field_simp
  calc FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar
        * ((P.γ / uc P) ^ (1 / (1 - P.γ) * P.γ)
          * FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar ^ (1 / (1 - P.γ) * P.γ))
      = (P.γ / uc P) ^ (1 / (1 - P.γ) * P.γ)
        * (FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar
          * FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar ^ (1 / (1 - P.γ) * P.γ)) := by ring
    _ = (P.γ / uc P) ^ (P.γ / (1 - P.γ))
        * FirmOptimalComputeDemand.base P.A P.α P.γ K P.Lbar ^ (1 / (1 - P.γ)) := by
          rw [hsplit, e1]
    _ = Atil P * K ^ theta P := by
          rw [hb, Real.mul_rpow hAL.le hKa.le, ← Real.rpow_mul hK.le]
          unfold Atil theta
          rw [show P.α * (1 / (1 - P.γ)) = P.α / (1 - P.γ) by ring]
          ring

theorem Atil_pos {P : CanonicalPrimitives I κ J} (hP : Regular P) : 0 < Atil P :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos hP.A_pos (Real.rpow_pos_of_pos hP.Lbar_pos _)) _)
    (Real.rpow_pos_of_pos (div_pos hP.γ_pos hP.unitCost_pos) _)

theorem theta_pos {P : CanonicalPrimitives I κ J} (hP : Regular P) : 0 < theta P :=
  div_pos hP.α_pos (by linarith [hP.γ_lt_one])

/-- Stage 1131's step at elasticity `θ` and scale `α Ã/θ` is `b` times the
owners' wealth pool of the production core, when `δ = 1`. -/
theorem kp_step {P : CanonicalPrimitives I κ J} (hP : Regular P) (hδ : P.δ = 1) (b : ℝ)
    {K : ℝ} (hK : 0 < K) :
    theta P * b * FactorPrices.output (P.α * Atil P / theta P) (theta P) K 1
      = b * res P K := by
  rw [JointHouseholdSaving.output_one, res, outY_power hP hK, hδ]
  have := (theta_pos hP).ne'
  field_simp
  ring

variable [Nonempty I]

/-- **B5 (PROVED).** With full depreciation and one patience `b`, the
production core's capital path is Stage 1131's path. -/
theorem b5_same_path (P : CanonicalPrimitives I κ J) (hP : Regular P) (hδ : P.δ = 1) {b : ℝ}
    (hβ : ∀ i, P.β i = b) (t : ℕ) :
    prodK P t = JointHouseholdSaving.Kp (P.α * Atil P / theta P) (theta P) b P.K0 t := by
  have hagg : ∀ x : I → ℝ, (∑ i, x i) = 1 → aggPatience P x = b := by
    intro x hx
    unfold aggPatience
    simp only [hβ, ← Finset.sum_mul, hx, one_mul]
  have hb : 0 < b := by obtain ⟨i⟩ := (inferInstance : Nonempty I); rw [← hβ i]; exact hP.β_pos i
  induction t with
  | zero => rfl
  | succ t ih =>
    show aggPatience P (compX P t) * res P (prodK P t)
      = theta P * b * FactorPrices.output (P.α * Atil P / theta P) (theta P)
        (JointHouseholdSaving.Kp (P.α * Atil P / theta P) (theta P) b P.K0 t) 1
    have hKp : 0 < JointHouseholdSaving.Kp (P.α * Atil P / theta P) (theta P) b P.K0 t :=
      JointHouseholdSaving.Kp_pos (div_pos (mul_pos hP.α_pos (Atil_pos hP)) (theta_pos hP))
        (theta_pos hP) hb hP.K0_pos t
    rw [hagg _ ((compX_spec P hP).2.1 t), kp_step hP hδ b hKp, ih]

/-- **B5 corollary.** If also `α + γ < 1`, capital on the production core
converges to Stage 1131's stationary capital. -/
theorem b5_converges (P : CanonicalPrimitives I κ J) (hP : Regular P) (hδ : P.δ = 1) {b : ℝ}
    (hβ : ∀ i, P.β i = b) (hαγ : P.α + P.γ < 1) :
    Tendsto (prodK P) atTop
      (𝓝 (EndogenousStationaryGE.Ks (P.α * Atil P / theta P) (theta P) b)) := by
  have hb : 0 < b := by obtain ⟨i⟩ := (inferInstance : Nonempty I); rw [← hβ i]; exact hP.β_pos i
  have hθ1 : theta P < 1 := by
    unfold theta; rw [div_lt_one (by linarith [hP.γ_lt_one])]; linarith
  have h := EndogenousStationaryGE.converges
    (div_pos (mul_pos hP.α_pos (Atil_pos hP)) (theta_pos hP)) (theta_pos hP) hθ1 hb hP.K0_pos
  exact h.congr (fun t => (b5_same_path P hP hδ hβ t).symm)

end B5

/-- **B5 NEGATIVE (drops equal patience).** On the production witness
(patience `1/8, 1/2`, `δ = 1`) no single patience `b` makes the capital
path Stage 1131's path. -/
theorem b5_unequal_patience_NEGATIVE :
    ¬ ∃ b : ℝ, ∀ t, CompleteLoopProduction.prodK CompleteLoopProduction.witY t
      = JointHouseholdSaving.Kp
        (CompleteLoopProduction.witY.α * Atil CompleteLoopProduction.witY
          / theta CompleteLoopProduction.witY)
        (theta CompleteLoopProduction.witY) b CompleteLoopProduction.witY.K0 t := by
  open CompleteLoopProduction in
  rintro ⟨b, hb⟩
  have hP := witY_regular
  have hδ : witY.δ = 1 := rfl
  have hpos : ∀ t, 0 < prodK witY t := prodK_pos witY hP witY_band
  have hres : ∀ t, 0 < res witY (prodK witY t) := fun t => res_pos hP (hpos t)
  have step : ∀ t, prodK witY (t + 1) = b * res witY (prodK witY t) := by
    intro t
    rw [hb (t + 1), hb t]
    exact kp_step hP hδ b (by rw [← hb t]; exact hpos t)
  have h0 : aggPatience witY (compX witY 0) = b := by
    have e := step 0
    have : prodK witY 1 = aggPatience witY (compX witY 0) * res witY (prodK witY 0) := rfl
    rw [this] at e
    exact mul_right_cancel₀ (hres 0).ne' e
  have h1 : aggPatience witY (compX witY 1) = b := by
    have e := step 1
    have : prodK witY 2 = aggPatience witY (compX witY 1) * res witY (prodK witY 1) := rfl
    rw [this] at e
    exact mul_right_cancel₀ (hres 1).ne' e
  have hx1 : compX witY 1 = ConstrainedShares.saveStep witY.β witY.x0 := (compX_spec witY hP).2.2 0
  rw [hx1] at h1
  have hx0 : compX witY 0 = witY.x0 := rfl
  rw [hx0] at h0
  unfold aggPatience at h0 h1
  unfold ConstrainedShares.saveStep at h1
  simp [witY, Fin.sum_univ_two] at h0 h1
  norm_num at h0 h1
  linarith

/-! ## B2 -/

/-- The issuer's issuance `I` of claims (negative retires them) is
optimal at claim price `q` when no other issuance earns more at one unit
of goods per claim. -/
def IssuerOptimal (q I : ℝ) : Prop := ∀ I' : ℝ, (q - 1) * I' ≤ (q - 1) * I

/-- **B2 (PROVED).** The issuer has an optimal issuance exactly at book
value `q = 1`, and at that price the gross return on a claim, dividend
`α A` plus undepreciated capital at the next date's price, is the
complete core's return `g`. -/
theorem b2_claim_price {I κ J : Type*} (P : CanonicalPrimitives I κ J) (q : ℝ) :
    ((∃ I, IssuerOptimal q I) ↔ q = 1) ∧ (P.α * P.A + (1 - P.δ) * 1) / 1 = growth P := by
  refine ⟨⟨fun ⟨I, hI⟩ => ?_, fun hq => ⟨0, fun I' => by rw [hq]; simp⟩⟩, by unfold growth; ring⟩
  by_contra hne
  have hne' : q - 1 ≠ 0 := sub_ne_zero.mpr hne
  have := hI (I + 1 / (q - 1))
  rw [mul_add, mul_one_div_cancel hne'] at this
  linarith

/-- **B2 NEGATIVE.** At any claim price other than book value the issuer
has no optimal issuance: no claim market clears. -/
theorem b2_NEGATIVE {q : ℝ} (hq : q ≠ 1) : ¬ ∃ I, IssuerOptimal q I := by
  rintro ⟨I, hI⟩
  have hne' : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have := hI (I + 1 / (q - 1))
  rw [mul_add, mul_one_div_cancel hne'] at this
  linarith

/-! ## B1: the compute price at every date, binding or slack -/

section B1

open EndogenousFactorPriceClearing

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [DecidableEq J]

/-- A clearing of the compute market at capital `K`, at price `p` and
quantity `C`, on the economy's own capacity. -/
def ClearsAt (P : CanonicalPrimitives I κ J) (K p C : ℝ) : Prop :=
  ∃ w r cons invG Mh : ℝ, ∃ x : J → ℝ,
    FactorPriceClearing P.A P.α P.γ K P.Lbar P.q P.a P.cap w r p C cons invG Mh x

open Classical in
/-- The clearing price and quantity at capital `K` (unit cost and zero
when none exists, which does not happen for a regular economy). -/
noncomputable def clearPC (P : CanonicalPrimitives I κ J) (K : ℝ) : ℝ × ℝ :=
  if h : ∃ pc : ℝ × ℝ, ClearsAt P K pc.1 pc.2 then h.choose
  else (JointComputeFactorChoice.unitCost P.q P.a, 0)

/-- The compute rent at capital `K`: price over unit cost times quantity. -/
noncomputable def rent (P : CanonicalPrimitives I κ J) (K : ℝ) : ℝ :=
  ((clearPC P K).1 - JointComputeFactorChoice.unitCost P.q P.a) * (clearPC P K).2

theorem clearPC_spec {P : CanonicalPrimitives I κ J} (hP : Regular P) {K : ℝ} (hK : 0 < K) :
    ClearsAt P K (clearPC P K).1 (clearPC P K).2 := by
  classical
  have hex : ∃ pc : ℝ × ℝ, ClearsAt P K pc.1 pc.2 := by
    obtain ⟨w, r, p, C, cons, invG, Mh, x, h, -⟩ := endogenous_clearing_exists P.A P.α P.γ K
      P.Lbar P.q P.a P.cap hP.A_pos hK hP.Lbar_pos hP.γ_pos hP.γ_lt_one hP.unitCost_pos
      hP.cap_nonneg hP.cap_pos
    exact ⟨(p, C), w, r, cons, invG, Mh, x, h⟩
  unfold clearPC
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

/-- **The clearing at capital `K` is unique and has two regimes.** The
price is unit cost exactly when firm demand at unit cost fits capacity;
otherwise it is above unit cost and the rent is positive. -/
theorem clearing_at {P : CanonicalPrimitives I κ J} (hP : Regular P) {K : ℝ} (hK : 0 < K) :
    ClearsAt P K (clearPC P K).1 (clearPC P K).2 ∧
    (∀ p C, ClearsAt P K p C → p = (clearPC P K).1 ∧ C = (clearPC P K).2) ∧
    ((clearPC P K).1 = JointComputeFactorChoice.unitCost P.q P.a ↔
      FirmOptimalComputeDemand.Cstar P.A P.α P.γ K P.Lbar
        (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j) ∧
    0 ≤ rent P K ∧
    (0 < rent P K ↔ ¬ FirmOptimalComputeDemand.Cstar P.A P.α P.γ K P.Lbar
        (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j) := by
  have hc := clearPC_spec hP hK
  obtain ⟨w, r, cons, invG, Mh, x, h⟩ := hc
  have huniq : ∀ p C, ClearsAt P K p C → p = (clearPC P K).1 ∧ C = (clearPC P K).2 := by
    rintro p C ⟨w', r', cons', invG', Mh', x', h'⟩
    obtain ⟨hp, hC, -⟩ := clearing_price_unique P.A P.α P.γ K P.Lbar P.q P.a P.cap _ _ _ _ _ _
      _ x' _ _ _ _ _ _ _ x hP.A_pos hK hP.Lbar_pos hP.γ_pos hP.γ_lt_one hP.unitCost_pos h' h
    exact ⟨hp, hC⟩
  have hiff : (clearPC P K).1 = JointComputeFactorChoice.unitCost P.q P.a ↔
      FirmOptimalComputeDemand.Cstar P.A P.α P.γ K P.Lbar
        (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j := by
    constructor
    · intro hp
      exact (unitCost_clears_iff P hP hK).mp ⟨w, r, _, cons, invG, Mh, x, hp ▸ h⟩
    · intro hfit
      obtain ⟨w', r', C', cons', invG', Mh', x', h'⟩ := (unitCost_clears_iff P hP hK).mpr hfit
      exact (huniq _ _ ⟨w', r', cons', invG', Mh', x', h'⟩).1.symm
  have hreg := clearing_regimes P.A P.α P.γ K P.Lbar P.q P.a P.cap _ _ _ _ _ _ _ x hP.A_pos hK
    hP.Lbar_pos hP.γ_pos h
  refine ⟨⟨w, r, cons, invG, Mh, x, h⟩, huniq, hiff, ?_, ?_⟩
  · unfold rent
    rcases hreg with ⟨-, h0, -⟩ | ⟨-, -, -, hpos⟩
    · exact h0.ge
    · exact hpos.le
  · unfold rent
    rw [← hiff]
    rcases hreg with ⟨hp, h0, -⟩ | ⟨hlt, -, -, hpos⟩
    · exact ⟨fun h1 => absurd h0 h1.ne', fun hne => absurd hp hne⟩
    · exact ⟨fun _ => hlt.ne', fun _ => hpos⟩

variable [Nonempty I]

/-- **B1 (PROVED). The complete loop with dated compute prices, no
capacity assumption.** The complete core's quantities close for any
regular economy, and at every date the compute market clears at a
unique price: unit cost while capacity is slack, above unit cost with
positive rent once it binds. The 17 Dec choice to pin the price at unit
cost, and the `PriceCapacity` assumption that made it consistent, are
both dropped. -/
theorem b1_loop_closes (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hβ1 : ∀ i, P.β i < 1) (u : ℝ) (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :
    CompleteQuantities P u x0 d (compPath P u x0 d) ∧
    ∀ t, ClearsAt P (compK P t) (clearPC P (compK P t)).1 (clearPC P (compK P t)).2 ∧
      (∀ p C, ClearsAt P (compK P t) p C →
        p = (clearPC P (compK P t)).1 ∧ C = (clearPC P (compK P t)).2) ∧
      ((clearPC P (compK P t)).1 = JointComputeFactorChoice.unitCost P.q P.a ↔
        FirmOptimalComputeDemand.Cstar P.A P.α P.γ (compK P t) P.Lbar
          (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j) ∧
      0 ≤ rent P (compK P t) ∧
      (0 < rent P (compK P t) ↔ ¬ FirmOptimalComputeDemand.Cstar P.A P.α P.γ (compK P t) P.Lbar
          (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j) :=
  ⟨loop_closes_quantities P hP hβ1 u x0 hx0 d hLevy, fun t => clearing_at hP (compK_pos P hP t)⟩

end B1

/-- Capacity one half binds at the start: demand at unit cost is one. -/
theorem halfCap_binds :
    ¬ FirmOptimalComputeDemand.Cstar halfCapPar.A halfCapPar.α halfCapPar.γ
        (compK halfCapPar 0) halfCapPar.Lbar
        (JointComputeFactorChoice.unitCost halfCapPar.q halfCapPar.a) ≤ ∑ j, halfCapPar.cap j := by
  intro hfit
  have hd := famPar_demand_one (A := 2) (by norm_num)
  simp only [compK, halfCapPar, shrinkPar, JointComputeFactorChoice.unitCost,
    Finset.univ_unique, Finset.sum_singleton] at hfit
  norm_num at hd hfit
  rw [hd] at hfit
  norm_num at hfit

/-- **B1 witness.** On the economy whose capacity is one half, where the
17 Dec core had no complete path (`complete_fails_without_capacity`),
the loop closes with dated prices, and at date zero the price is above
unit cost and the rent is positive. -/
theorem b1_witness :
    CompleteQuantities halfCapPar (1 / 1000) canonicalInstitutionalState
        (fun _ => Disturbance.none)
        (compPath halfCapPar (1 / 1000) canonicalInstitutionalState (fun _ => Disturbance.none)) ∧
    ClearsAt halfCapPar (compK halfCapPar 0) (clearPC halfCapPar (compK halfCapPar 0)).1
      (clearPC halfCapPar (compK halfCapPar 0)).2 ∧
    JointComputeFactorChoice.unitCost halfCapPar.q halfCapPar.a
      < (clearPC halfCapPar (compK halfCapPar 0)).1 ∧
    0 < rent halfCapPar (compK halfCapPar 0) := by
  obtain ⟨hq, ht⟩ := b1_loop_closes halfCapPar halfCapPar_regular shrink_patience_lt_one
    (1 / 1000) canonicalInstitutionalState canonical_institutional_viability
    (fun _ => Disturbance.none) shrink_levy
  obtain ⟨hc, -, hiff, hnn, hrent⟩ := ht 0
  have hne : (clearPC halfCapPar (compK halfCapPar 0)).1
      ≠ JointComputeFactorChoice.unitCost halfCapPar.q halfCapPar.a :=
    fun h => halfCap_binds (hiff.mp h)
  obtain ⟨w, r, cons, invG, Mh, x, h⟩ := hc
  have hfloor := EndogenousFactorPriceClearing.clearing_price_floor halfCapPar.A halfCapPar.α halfCapPar.γ _ halfCapPar.Lbar
    halfCapPar.q halfCapPar.a halfCapPar.cap _ _ _ _ _ _ _ x halfCapPar_regular.A_pos
    (compK_pos _ halfCapPar_regular 0) halfCapPar_regular.Lbar_pos halfCapPar_regular.γ_pos h
  exact ⟨hq, ⟨w, r, cons, invG, Mh, x, h⟩, lt_of_le_of_ne hfloor (Ne.symm hne),
    hrent.mpr halfCap_binds⟩

/-- **B1 NEGATIVE (the pinned price).** On the same economy the price
pinned at unit cost does not clear at date zero: there is no clearing
at unit cost, whatever the quantity. -/
theorem b1_pinned_price_NEGATIVE :
    ¬ ∃ C, ClearsAt halfCapPar (compK halfCapPar 0)
      (JointComputeFactorChoice.unitCost halfCapPar.q halfCapPar.a) C := by
  rintro ⟨C, w, r, cons, invG, Mh, x, h⟩
  exact halfCap_binds ((unitCost_clears_iff halfCapPar halfCapPar_regular
    (compK_pos _ halfCapPar_regular 0)).mp ⟨w, r, C, cons, invG, Mh, x, h⟩)

/-! ## W4: compute rent into Stage 1139's upkeep test -/

section W4

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I]

/-- **W4 (PROVED).** At every date of the complete core, a project with
replacement cost `q`, upkeep `δB`, repair rate `r` and band `X`, whose
upkeep is paid from that date's compute rent, is sustainable in Stage
1139's sense exactly when replacement is feasible and the rent covers
its upkeep. The rent is positive exactly when capacity binds. -/
theorem w4_rent_upkeep (P : CanonicalPrimitives I κ J) (hP : Regular P) (t : ℕ)
    {q δB r X : ℝ} (hq : 0 < q) (hd : 0 ≤ δB) (hX : 0 ≤ X) (hr : 0 ≤ r) :
    ((OWRV.RecursiveViability.Kern
        (OWRVUpkeepBridge.projectSys q δB r X (rent P (compK P t)))).Nonempty
      ↔ δB ≤ r ∧ q * δB ≤ rent P (compK P t)) ∧
    (0 < rent P (compK P t) ↔ ¬ FirmOptimalComputeDemand.Cstar P.A P.α P.γ (compK P t) P.Lbar
        (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j) :=
  ⟨OWRVUpkeepBridge.sustainable_iff hq hd hX hr, (clearing_at hP (compK_pos P hP t)).2.2.2.2⟩

end W4

/-- **W4 witness.** On the binding economy, a project with positive
upkeep equal to the date-zero rent is sustainable. -/
theorem w4_witness :
    0 < rent halfCapPar (compK halfCapPar 0) ∧
    (OWRV.RecursiveViability.Kern (OWRVUpkeepBridge.projectSys 1
      (rent halfCapPar (compK halfCapPar 0)) (rent halfCapPar (compK halfCapPar 0)) 0
      (rent halfCapPar (compK halfCapPar 0)))).Nonempty := by
  have hpos := b1_witness.2.2.2
  refine ⟨hpos, ((w4_rent_upkeep halfCapPar halfCapPar_regular 0 one_pos hpos.le le_rfl
    hpos.le).1.mpr ⟨le_rfl, by rw [one_mul]⟩)⟩

/-- **W4 NEGATIVE (drops the binding capacity).** On the slack economy
of `shrinkPar`, which satisfies `PriceCapacity`, the rent is zero at
every date, so a project with upkeep one is not sustainable from rent at
any date. -/
theorem w4_slack_NEGATIVE (t : ℕ) :
    rent shrinkPar (compK shrinkPar t) = 0 ∧
    ¬ (OWRV.RecursiveViability.Kern (OWRVUpkeepBridge.projectSys 1 1 1 0
      (rent shrinkPar (compK shrinkPar t)))).Nonempty := by
  have hP := shrinkPar_regular
  have hfit : FirmOptimalComputeDemand.Cstar shrinkPar.A shrinkPar.α shrinkPar.γ
      (compK shrinkPar t) shrinkPar.Lbar
      (JointComputeFactorChoice.unitCost shrinkPar.q shrinkPar.a) ≤ ∑ j, shrinkPar.cap j :=
    le_trans (cstar_mono_K hP.A_pos.le hP.α_pos.le hP.γ_pos.le hP.γ_lt_one hP.Lbar_pos.le
      hP.unitCost_pos (compK_pos _ hP t).le
      (compK_le_K0 _ hP shrinkPar_priceCapacity.1 t)) shrinkPar_priceCapacity.2
  obtain ⟨hnn, hrent⟩ := w4_rent_upkeep shrinkPar hP t (q := 1) (δB := 1) (r := 1) (X := 0)
    one_pos zero_le_one le_rfl zero_le_one
  have h0 : rent shrinkPar (compK shrinkPar t) = 0 :=
    le_antisymm (not_lt.mp (fun h => (hrent.mp h) hfit)) (clearing_at hP (compK_pos _ hP t)).2.2.2.1
  refine ⟨h0, fun hne => ?_⟩
  have := (hnn.mp hne).2
  rw [h0] at this
  norm_num at this

end CompleteLoopJoins

#print axioms CompleteLoopJoins.kern_eq_successorKernel
#print axioms CompleteLoopJoins.kernel_recursive
#print axioms CompleteLoopJoins.w3_witness
#print axioms CompleteLoopJoins.w3_NEGATIVE
#print axioms CompleteLoopJoins.complete_start_in_kernel
#print axioms CompleteLoopJoins.outY_power
#print axioms CompleteLoopJoins.Atil_pos
#print axioms CompleteLoopJoins.theta_pos
#print axioms CompleteLoopJoins.kp_step
#print axioms CompleteLoopJoins.b5_same_path
#print axioms CompleteLoopJoins.b5_converges
#print axioms CompleteLoopJoins.b5_unequal_patience_NEGATIVE
#print axioms CompleteLoopJoins.b2_claim_price
#print axioms CompleteLoopJoins.b2_NEGATIVE
#print axioms CompleteLoopJoins.clearPC_spec
#print axioms CompleteLoopJoins.clearing_at
#print axioms CompleteLoopJoins.b1_loop_closes
#print axioms CompleteLoopJoins.halfCap_binds
#print axioms CompleteLoopJoins.b1_witness
#print axioms CompleteLoopJoins.b1_pinned_price_NEGATIVE
#print axioms CompleteLoopJoins.w4_rent_upkeep
#print axioms CompleteLoopJoins.w4_witness
#print axioms CompleteLoopJoins.w4_slack_NEGATIVE
