/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DatedJointExistence
import UnequalPatienceComputeGE
import InstitutionalViabilityPreservation1862
import BindingPriceSamePath1794
import OpenWorldRecursiveViability.Core.RecursiveViability

/-!
# One theorem for the whole loop (loop closure, PARTIAL)

The loop is Events, Evidence, Recognition, Contracts, Financing,
Production, Household income, Saving, Ownership, Governance,
Settlement, and back to Events. This file states one theorem,
`endogenous_loop_closes_PARTIAL`, that runs the whole loop on one
dated path and proves each link from earlier stage results. Every
gap that is not derived is a named hypothesis in the statement.

**Why the 1771 core.** Stage 1771 builds the dated path from
primitives only: no supplied saving sequence, no kernel-selected
start, no outcome field in the primitives record. Stage 1656 (via
1321) uses supplied outcomes and a selected kernel. The two cores
do not meet, so this file uses 1771 alone and does not touch 1321,
1656 or 1708.

**What the proof composes.**
- Stage 1771 `dated_joint_existence_PARTIAL` and
  `equilibrium_path_unique`: the economic path (production, income,
  saving, capital, ownership successor, ballot, escrow).
- Join W1 (`successorShares_eq_saveStep`): the 1771 share update is
  the Stage 1181 saving step with weights `1 + β/(1+β)`. Stage 1181
  `patient_concentration` then runs on the canonical path.
- Join W2 (`institutionalSys`): Stage 1862
  `successor_preserves_viability` is the invariance step of an
  OpenWorldRecursiveViability system, so the institutional viable
  set lies inside that system's viability kernel. OWRV
  `recursive_iff` gives a strategy that stays safe forever, and
  `leave_doomed` turns 1862's idle-action NEGATIVE into a rule.
- Stages 1247 and 1794: the compute market clears at the dated
  price exactly when demand at unit cost fits capacity
  (`datedPrice_clears_iff`). Stage 1794 `scarcity_unit_cost_NEGATIVE`
  is the other direction.

**Named hypotheses (the open gaps this statement uses).**
- `hPrice : DatedPriceSlack P`. At every date, compute demand at the
  dated unit-cost price fits capacity. This is gap B1 in the exact
  form the proof needs: `datedPrice_clears_iff` shows it is
  equivalent to the dated price clearing the compute market.
- `hSettle : RetainedSettlement P x0 d`. At every date new saving
  does not exceed investment, and the shortfall plus the
  institution's maintenance funding fits in the retained pool. This
  covers the Stage 1105 settlement gap and the fiscal-revenue
  residual that Stage 1862 names as OPEN, since both draw on the same
  pool. Retained escrow is held pro rata (`esc_i = x_i * retained`),
  so financing part of investment from it leaves the 1771 share
  update unchanged. One institutional budget unit is read as one
  unit of output.

**Why not exact settlement.** The earlier form, saving amounts equal
to investment at every date (`SettlementMatchesInvestment`), fails
whenever two types differ in patience
(`settlement_forces_equal_patience_NEGATIVE`): the 1771 capital law
saves at patience out of wealth, the 1771 successor saves at
`β/(1+β)` out of dividends, and the two agree along a moving path
only at equal patience. Under exact settlement the loop closed only
with frozen ownership. `RetainedSettlement` is weaker
(`retainedSettlement_of_exact`) and lets ownership move. The
financing equation that replaced `issueRate` elsewhere
(`(1 - δ) K γ = I`) fixes the issuance volume to investment, but at
full sale (`lam = 1`) it leaves the share step unchanged, so it does
not address this gap on the 1771 successor and is not reused.

**Standing conditions (not gaps).** `Regular P`: positive patience,
technology, capital, labour and unit cost, `0 < α < 1`,
`0 < γ < 1`, `δ ≤ 1`, interior initial shares on the simplex,
nonnegative capacity with positive total. The institutional start
is in the viable set K_I.

**Not claimed, and so not assumed.** Three gaps on the original
list are not hypotheses here because the conclusion does not claim
what they would deliver:
- household optimality (Euler and envelope). The capital law allows
  any `δ ≤ 1`, but worker optimality with `δ < 1` is Stage 1108's open
  discount gap, and no conclusion here rests on optimality;
- the kappa level as an equilibrium outcome. Saving uses the
  adopted log first-order value `β/(1+β)` (Stage 1786). The Stage
  1793 clash stays OPEN;
- governance choosing the rules (Gate D joint fixed point, Stage
  1656). The maintenance policy, the issuance rule and the retained
  and floor rates are primitives or fixed policies here, so the path
  is built by forward iteration and no fixed point is needed or
  claimed.

None of the three is hidden in a definition: `Regular`,
`LinksAt`, `OwnershipLaw` and `LoopConclusion` contain no
optimality, kappa-level or fixed-point condition.

**Witnesses.** `moving_witness`: patience `1/4` and `1/2`, both
named gaps hold at every date, exact settlement fails, the impatient
type's share falls every date and the patient type's share tends to
one; capital falls from 10000 but stays above 7000; new saving covers
about seventy percent of investment and retained escrow the rest. The
institution's budget is wiped and refilled every date.
`balanced_witness`: the equal-patience case, where exact settlement
holds and shares are frozen.

**NEGATIVEs.** `loop_fails_without_price`: drop `hPrice` (capacity
below demand), keep `hSettle`, and the conclusion fails.
`loop_fails_excess_saving`: drop `hSettle` because new saving exceeds
investment; price and funding hold, and the conclusion fails.
`loop_fails_retained_short`: drop `hSettle` because the retained
pool is below the funding; price and exact settlement hold, and the
conclusion fails. `settlement_forces_equal_patience_NEGATIVE`: exact
settlement fails with unequal patience (kept from the earlier form).
`idle_start_doomed_NEGATIVE`: no institutional strategy starting
with the idle action is viable.

**Status: PARTIAL.** Remaining hypotheses: `hPrice`, `hSettle`.
Not claimed: optimality, kappa level, joint fixed point.
PROVED only when the hypothesis list is empty.

**Not routed through.** 1186, 1244, 1246, 1665, 1781, 1290, 1880,
1843's appeal condition, 255, 259, 1121, 1146, 1196, 1516, 1596,
1131's distribution_free NEGATIVE.
-/

namespace EndogenousLoopClosure

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- The canonical primitives: the Stage 1771 primitives-only record. -/
abbrev CanonicalPrimitives (I κ J : Type*) := DatedJointExistence.Primitives I κ J

/-- Standing conditions on the primitives. None is an open gap. -/
structure Regular (P : CanonicalPrimitives I κ J) : Prop where
  β_pos : ∀ i, 0 < P.β i
  A_pos : 0 < P.A
  α_pos : 0 < P.α
  α_lt_one : P.α < 1
  δ_le_one : P.δ ≤ 1
  K0_pos : 0 < P.K0
  x0_pos : ∀ i, 0 < P.x0 i
  x0_sum : (∑ i, P.x0 i) = 1
  Lbar_pos : 0 < P.Lbar
  γ_pos : 0 < P.γ
  γ_lt_one : P.γ < 1
  unitCost_pos : 0 < JointComputeFactorChoice.unitCost P.q P.a
  cap_nonneg : ∀ j, 0 ≤ P.cap j
  cap_pos : 0 < ∑ j, P.cap j

/-! ## Join W1: the 1771 share update is the 1181 saving step -/

/-- Saving weights of the 1771 successor: `1 + β/(1+β)`. -/
noncomputable def shareWeights (P : CanonicalPrimitives I κ J) : I → ℝ :=
  fun i => 1 + focKappa P i

omit [Fintype I] [Fintype κ] [Fintype J] in
theorem shareWeights_pos (P : CanonicalPrimitives I κ J)
    (hβ : ∀ i, 0 < P.β i) (i : I) : 0 < shareWeights P i := by
  have : 0 < focKappa P i := div_pos (hβ i) (by linarith [hβ i])
  unfold shareWeights
  linarith

omit [Fintype I] [Fintype κ] [Fintype J] in
/-- Weights order types exactly as patience does. -/
theorem shareWeights_lt_iff (P : CanonicalPrimitives I κ J)
    (hβ : ∀ i, 0 < P.β i) (i j : I) :
    shareWeights P j < shareWeights P i ↔ P.β j < P.β i := by
  unfold shareWeights focKappa
  have hi := hβ i
  have hj := hβ j
  rw [add_lt_add_iff_left, div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

omit [Fintype κ] [Fintype J] in
/-- **Join W1.** On the simplex, at positive capital, the 1771
stock-flow successor is the 1181 saving step at weights
`1 + β/(1+β)`. -/
theorem successorShares_eq_saveStep (P : CanonicalPrimitives I κ J)
    (hβ : ∀ i, 0 < P.β i) (hA : 0 < P.A) (hα : 0 < P.α) {K : ℝ} (hK : 0 < K)
    {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hxsum : (∑ i, x i) = 1) :
    successorShares P K x = ConstrainedShares.saveStep (shareWeights P) x := by
  have hV : 0 < dividendPool P K := mul_pos hα (mul_pos hA hK)
  have hS : 0 ≤ ∑ j, focKappa P j * x j :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (div_pos (hβ j) (by linarith [hβ j])).le (hx j)
  have hpos : (0 : ℝ) < 1 + ∑ j, focKappa P j * x j := by linarith
  funext i
  unfold successorShares CanonicalJointTuple.postIssuanceShares
    ConstrainedShares.saveStep shareWeights
  have hden : (∑ j, (1 + focKappa P j) * x j)
      = 1 + ∑ j, focKappa P j * x j := by
    rw [Finset.sum_congr rfl (fun j _ => add_mul 1 (focKappa P j) (x j)),
      Finset.sum_add_distrib]
    simp [hxsum]
  have hden2 : dividendPool P K + ∑ j, focKappa P j * (x j * dividendPool P K)
      = dividendPool P K * (1 + ∑ j, focKappa P j * x j) := by
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, hden2, div_eq_div_iff (mul_pos hV hpos).ne' hpos.ne']
  ring

/-! ## The economic path and the institutional path -/

/-- The economic path: Stage 1771's construction from the endowment. -/
noncomputable def econPath (P : CanonicalPrimitives I κ J) (t : ℕ) :
    JointState I κ J :=
  stateOf P (pairPath P t)

/-- The institutional path: from `x0`, each date a disturbance `d t`
strikes, then the Stage 1862 maintenance action is applied. -/
def instPath (x0 : InstitutionalState) (d : ℕ → Disturbance) :
    ℕ → InstitutionalState
  | 0 => x0
  | t + 1 => successorState (instPath x0 d t)
      (maintenanceAction (instPath x0 d t)) (d t)

/-- One date of the loop: the economic state and the institutional
state. -/
structure LoopState (I κ J : Type*) where
  econ : JointState I κ J
  inst : InstitutionalState

/-- The joint dated path. -/
noncomputable def loopPath (P : CanonicalPrimitives I κ J)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) (t : ℕ) :
    LoopState I κ J :=
  ⟨econPath P t, instPath x0 d t⟩

/-! ## Join W2: Stage 1862 inside an OWRV kernel -/

/-- The institutional system as an OWRV system: state, governance
action, disturbance (every disturbance admissible), safe set K_I. -/
def institutionalSys :
    OWRV.RecursiveViability.Sys InstitutionalState GovernanceAction Disturbance where
  F := successorState
  adm := fun _ => Set.univ
  K := {x | InstitutionalViability x}

instance : Nonempty GovernanceAction := ⟨idleAction⟩

/-- **Join W2.** K_I is controlled invariant (Stage 1862 is the
invariance step), so every viable institutional state lies in the
OWRV viability kernel. -/
theorem viable_subset_kernel :
    {x | InstitutionalViability x}
      ⊆ OWRV.RecursiveViability.Kern institutionalSys := by
  intro x hx
  refine ⟨{x | InstitutionalViability x}, ⟨fun y hy => hy, ?_⟩, hx⟩
  intro y hy
  exact ⟨maintenanceAction y, fun w _ => successor_preserves_viability y hy w⟩

/-- The kernel is exactly K_I here: the kernel always lies in the
safe set, and K_I lies in the kernel. -/
theorem kernel_eq_viable :
    OWRV.RecursiveViability.Kern institutionalSys
      = {x | InstitutionalViability x} :=
  Set.Subset.antisymm (OWRV.RecursiveViability.kern_inv institutionalSys).1
    viable_subset_kernel

/-- Every viable institutional state is recursively viable: one
strategy keeps it in K_I at every horizon against every named
disturbance (OWRV `recursive_iff`). -/
theorem viable_recursive {x : InstitutionalState}
    (hx : InstitutionalViability x) :
    OWRV.RecursiveViability.Recursive institutionalSys x :=
  (OWRV.RecursiveViability.recursive_iff institutionalSys x).mpr
    (viable_subset_kernel hx)

/-- **NEGATIVE as a rule (OWRV `leave_doomed`).** No strategy that
starts with the idle action is viable from the canonical state:
one budget cut already leaves the kernel. -/
theorem idle_start_doomed_NEGATIVE
    (σ : OWRV.RecursiveViability.Strat GovernanceAction Disturbance)
    (h0 : σ [] = idleAction) :
    ¬ ∀ n, OWRV.RecursiveViability.SafeFor institutionalSys n
        canonicalInstitutionalState σ := by
  refine OWRV.RecursiveViability.leave_doomed institutionalSys
    (w := Disturbance.budgetCut) (Set.mem_univ _) ?_ h0
  intro hk
  exact idle_action_breaks_viability_NEGATIVE.1
    ((OWRV.RecursiveViability.kern_inv institutionalSys).1 hk)

/-- The institutional path stays in K_I at every date. -/
theorem instPath_viable (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance) :
    ∀ t, InstitutionalViability (instPath x0 d t) := by
  intro t
  induction t with
  | zero => exact hx0
  | succ t ih => exact successor_preserves_viability _ ih (d t)

/-! ## Derived quantities on the economic path -/

/-- Saving amounts issued as new claims at one date: `∑ κ_i m_i`. -/
def settledSaving (z : JointState I κ J) : ℝ := ∑ i, z.kappa i * z.m i

/-- Investment at one date: the dated saving share of output. -/
def investment (P : CanonicalPrimitives I κ J) (z : JointState I κ J) : ℝ :=
  z.s * (P.A * z.K)

/-- Consumption at one date: owners consume the unsaved part of
dividends, workers consume wages. -/
def consumption (P : CanonicalPrimitives I κ J) (z : JointState I κ J) : ℝ :=
  (∑ i, (1 - z.kappa i) * z.m i) + z.w * P.Lbar

/-- Goods market clearing at one date. -/
def GoodsClear (P : CanonicalPrimitives I κ J) (z : JointState I κ J) : Prop :=
  consumption P z + investment P z = P.A * z.K

/-- The compute market clears at the dated price coordinate. -/
def DatedPriceClears (P : CanonicalPrimitives I κ J) (z : JointState I κ J) :
    Prop :=
  ∃ w r p C cons invG Mh : ℝ, ∃ alloc : J → ℝ,
    EndogenousFactorPriceClearing.FactorPriceClearing
      P.A P.α P.γ z.K P.Lbar P.q P.a P.cap w r p C cons invG Mh alloc ∧
    ∀ k, z.p k = p

/-- Every owner's escrow balance covers its pro-rata share of the
institution's funding. -/
def EscrowCoversFunding (z : JointState I κ J) (funding : ℝ) : Prop :=
  ∀ i, z.x i * funding ≤ z.esc i

/-! ## The named open gaps -/

/-- **Gap B1, in the form used.** At every date, compute demand at the
dated unit-cost price fits capacity. -/
def DatedPriceSlack (P : CanonicalPrimitives I κ J) : Prop :=
  ∀ t, FirmOptimalComputeDemand.Cstar P.A P.α P.γ (econPath P t).K P.Lbar
      (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j

/-- **Gap 1105.** At every date the saving amounts issued as new
claims equal investment. -/
def SettlementMatchesInvestment (P : CanonicalPrimitives I κ J) : Prop :=
  ∀ t, settledSaving (econPath P t) = investment P (econPath P t)

/-- **Fiscal-revenue gap (Stage 1862 OPEN residual).** At every date
the retained pool covers the maintenance funding the institution
draws. -/
def RetainedFundsAdministration (P : CanonicalPrimitives I κ J)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) : Prop :=
  ∀ t, ((maintenanceAction (instPath x0 d t)).funding : ℝ)
    ≤ (econPath P t).retained

/-- Financing closes inside the economy at one date: new saving does
not exceed investment, investment is paid by that saving plus a
nonnegative draw on retained escrow, and every owner's escrow covers
its pro-rata share of the draw and of the institution's funding. -/
def FinancedInside (P : CanonicalPrimitives I κ J) (z : JointState I κ J)
    (funding : ℝ) : Prop :=
  settledSaving z ≤ investment P z ∧
    ∀ i, z.x i * (investment P z - settledSaving z + funding) ≤ z.esc i

/-- **Settlement gap, in the form used.** At every date, new saving
does not exceed investment, and the shortfall plus the institution's
maintenance funding fits in the retained pool. This replaces exact
settlement (`SettlementMatchesInvestment`), which forces equal
patience (`settlement_forces_equal_patience_NEGATIVE`). It covers the
Stage 1105 gap and the Stage 1862 fiscal residual together, because
both draw on the same retained pool. -/
def RetainedSettlement (P : CanonicalPrimitives I κ J)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) : Prop :=
  ∀ t, settledSaving (econPath P t) ≤ investment P (econPath P t) ∧
    investment P (econPath P t) - settledSaving (econPath P t)
        + ((maintenanceAction (instPath x0 d t)).funding : ℝ)
      ≤ (econPath P t).retained

/-- The new condition is weaker: exact settlement with retained
funding implies it. -/
theorem retainedSettlement_of_exact {P : CanonicalPrimitives I κ J}
    {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (hS : SettlementMatchesInvestment P) (hF : RetainedFundsAdministration P x0 d) :
    RetainedSettlement P x0 d := fun t =>
  ⟨(hS t).le, by rw [hS t, sub_self, zero_add]; exact hF t⟩

/-! ## Links of the loop -/

/-- The links of the loop between one date and the next. -/
structure LinksAt (P : CanonicalPrimitives I κ J) (dt : Disturbance)
    (u u' : LoopState I κ J) : Prop where
  /-- Production to household income: dividends by ownership share. -/
  income : ∀ i, u.econ.m i = u.econ.x i * dividendPool P u.econ.K
  /-- Income exhausts output: dividends plus wages equal output. -/
  income_exhausts : (∑ i, u.econ.m i) + u.econ.w * P.Lbar = P.A * u.econ.K
  /-- Recognition to contracts: escrow claims by ownership share. -/
  escrow : ∀ i, u.econ.esc i = u.econ.x i * u.econ.retained
  /-- Financing to production: next capital from investment. -/
  capital : u'.econ.K = (1 - P.δ) * u.econ.K + investment P u.econ
  /-- Saving to ownership: the 1181 saving step (join W1). -/
  ownership : u'.econ.x = ConstrainedShares.saveStep (shareWeights P) u.econ.x
  /-- Ownership to governance: ballot weights are the shares. -/
  governance : u.econ.ballot = u.econ.x
  /-- Governance, settlement and the next date's events. -/
  institutions : u'.inst = successorState u.inst (maintenanceAction u.inst) dt

/-- The ownership law on a path: the 1181 step every date, frozen
shares at equal patience, and full concentration on a uniquely most
patient type. -/
def OwnershipLaw (P : CanonicalPrimitives I κ J) (path : ℕ → LoopState I κ J) :
    Prop :=
  ((∀ i j, P.β i = P.β j) → ∀ t, (path t).econ.x = P.x0) ∧
  ∀ i, (∀ j, j ≠ i → P.β j < P.β i) →
    Tendsto (fun t => (path t).econ.x i) atTop (𝓝 1) ∧
    ∀ j, j ≠ i → Tendsto (fun t => (path t).econ.x j) atTop (𝓝 0)

/-- **The loop conclusion.** A dated path from the primitives and
the institutional start on which every link holds at every date,
the institution stays in K_I and in the OWRV kernel, ownership
follows its law, the dated price clears the compute market, and
financing closes inside the economy. -/
def LoopConclusion (P : CanonicalPrimitives I κ J) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) : Prop :=
  ∃ path : ℕ → LoopState I κ J,
    JointEquilibrium P (fun t => (path t).econ) ∧
    (path 0).inst = x0 ∧
    (∀ t, LinksAt P (d t) (path t) (path (t + 1))) ∧
    (∀ t, InstitutionalViability (path t).inst ∧
      (path t).inst ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
    OwnershipLaw P path ∧
    (∀ t, DatedPriceClears P (path t).econ) ∧
    (∀ t, FinancedInside P (path t).econ
      ((maintenanceAction (path t).inst).funding : ℝ))

/-! ## Lemmas used by the headline -/

variable [Nonempty I]

theorem pairPath_spec' (P : CanonicalPrimitives I κ J) (hP : Regular P) :
    ∀ t, 0 < (pairPath P t).1 ∧ (∀ i, 0 < (pairPath P t).2 i)
      ∧ (∑ i, (pairPath P t).2 i) = 1 :=
  pairPath_spec P hP.β_pos hP.A_pos hP.α_pos hP.δ_le_one hP.K0_pos
    hP.x0_pos hP.x0_sum

/-- The economic path is a Stage 1771 equilibrium. -/
theorem econPath_equilibrium (P : CanonicalPrimitives I κ J) (hP : Regular P) :
    JointEquilibrium P (econPath P) := by
  refine ⟨fun t => ?_, fun t => rfl, fun t => rfl, rfl, rfl⟩
  obtain ⟨hK, hx, hxsum⟩ := pairPath_spec' P hP t
  exact ⟨hK, hx, hxsum, rfl, rfl, rfl, fun i => rfl, rfl,
    fun k => rfl, rfl, rfl, rfl, fun i => rfl, rfl, rfl⟩

omit [Nonempty I] in
/-- Income exhausts output on any state satisfying the 1771 legs. -/
theorem income_exhausts_of_legs (P : CanonicalPrimitives I κ J)
    (hL : 0 < P.Lbar) {z : JointState I κ J} (hz : StateLegs P z) :
    (∑ i, z.m i) + z.w * P.Lbar = P.A * z.K := by
  obtain ⟨-, -, hxsum, -, -, -, hm, hw, -⟩ := hz
  rw [Finset.sum_congr rfl (fun i _ => hm i), ← Finset.sum_mul, hxsum, hw]
  unfold dividendPool
  field_simp
  ring

omit [Nonempty I] in
/-- **Settlement is goods clearing.** On any state satisfying the
1771 legs, goods clear exactly when the saving amounts equal
investment. -/
theorem goodsClear_iff_settlement (P : CanonicalPrimitives I κ J)
    (hL : 0 < P.Lbar) {z : JointState I κ J} (hz : StateLegs P z) :
    GoodsClear P z ↔ settledSaving z = investment P z := by
  have hY := income_exhausts_of_legs P hL hz
  unfold GoodsClear consumption settledSaving
  have hsplit : (∑ i, (1 - z.kappa i) * z.m i)
      = (∑ i, z.m i) - ∑ i, z.kappa i * z.m i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsplit]
  constructor <;> intro h <;> linarith

omit [Nonempty I] in
/-- **Gap B1, characterised.** At capital `K > 0` the compute market
clears at the unit-cost price exactly when demand at that price fits
capacity (Stage 1247 construction one way, Stage 1794 scarcity
NEGATIVE the other way). -/
theorem unitCost_clears_iff (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {K : ℝ} (hK : 0 < K) :
    (∃ w r C cons invG Mh : ℝ, ∃ alloc : J → ℝ,
      EndogenousFactorPriceClearing.FactorPriceClearing
        P.A P.α P.γ K P.Lbar P.q P.a P.cap w r
        (JointComputeFactorChoice.unitCost P.q P.a) C cons invG Mh alloc)
      ↔ FirmOptimalComputeDemand.Cstar P.A P.α P.γ K P.Lbar
          (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j := by
  classical
  constructor
  · rintro ⟨w, r, C, cons, invG, Mh, alloc, h⟩
    by_contra hlt
    push Not at hlt
    exact BindingPriceSamePath1794.scarcity_unit_cost_NEGATIVE P hP.A_pos hK
      hP.Lbar_pos hP.γ_pos hlt w r C cons invG Mh alloc h
  · intro hfit
    set u := JointComputeFactorChoice.unitCost P.q P.a
    set C := FirmOptimalComputeDemand.Cstar P.A P.α P.γ K P.Lbar u with hCdef
    have hCpos : 0 < C :=
      FirmOptimalComputeDemand.cstar_pos P.A P.α P.γ K P.Lbar u hP.A_pos hK
        hP.Lbar_pos hP.γ_pos hP.unitCost_pos
    have hratio0 : 0 ≤ C / (∑ j, P.cap j) := div_nonneg hCpos.le hP.cap_pos.le
    have hratio1 : C / (∑ j, P.cap j) ≤ 1 := (div_le_one hP.cap_pos).mpr hfit
    set x : J → ℝ := fun j => P.cap j * (C / (∑ j, P.cap j)) with hxdef
    have hxsum : (∑ j, x j) = C := by
      rw [hxdef]
      dsimp only
      rw [← Finset.sum_mul, mul_comm, div_mul_cancel₀ C hP.cap_pos.ne']
    have hxbr : x ∈ OperatorBestResponseCorrespondence.supplyBR
        P.q (fun _ => P.a) P.cap u := by
      refine (OperatorBestResponseCorrespondence.supplyBR_characterisation
        (J := J) (ι := κ) P.q (fun _ => P.a) P.cap u x).mpr
        ⟨fun j => ⟨mul_nonneg (hP.cap_nonneg j) hratio0, ?_⟩,
          fun j => ⟨fun hlt => absurd hlt (lt_irrefl _),
            fun hlt => absurd hlt (lt_irrefl _)⟩⟩
      calc x j = P.cap j * (C / (∑ j, P.cap j)) := rfl
        _ ≤ P.cap j * 1 := mul_le_mul_of_nonneg_left hratio1 (hP.cap_nonneg j)
        _ = P.cap j := mul_one _
    obtain ⟨w, r, cons, invG, Mh, hclear, -, -⟩ :=
      EndogenousFactorPriceClearing.clearing_of_price P.A P.α P.γ K P.Lbar
        P.q P.a P.cap u x hP.A_pos hK hP.Lbar_pos hP.γ_pos hP.γ_lt_one
        hP.unitCost_pos le_rfl hxbr hxsum
    exact ⟨w, r, C, cons, invG, Mh, x, hclear⟩

omit [Nonempty I] in
/-- At a 1771 state the dated price clears exactly when demand at
unit cost fits capacity. -/
theorem datedPrice_clears_iff (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {z : JointState I κ J} (hz : StateLegs P z) :
    DatedPriceClears P z ↔
      FirmOptimalComputeDemand.Cstar P.A P.α P.γ z.K P.Lbar
        (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j := by
  have hp : ∀ k, z.p k = JointComputeFactorChoice.unitCost P.q P.a :=
    hz.2.2.2.2.2.2.2.2.1
  -- the unit cost is positive, so some compute input exists
  have hκ : Nonempty κ := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : JointComputeFactorChoice.unitCost P.q P.a = 0 := by
      have := hne
      simp [JointComputeFactorChoice.unitCost]
    linarith [hP.unitCost_pos]
  obtain ⟨k0⟩ := hκ
  rw [← unitCost_clears_iff P hP hz.1]
  constructor
  · rintro ⟨w, r, p, C, cons, invG, Mh, alloc, h, hpk⟩
    have : p = JointComputeFactorChoice.unitCost P.q P.a := by
      rw [← hpk k0, hp k0]
    subst this
    exact ⟨w, r, C, cons, invG, Mh, alloc, h⟩
  · rintro ⟨w, r, C, cons, invG, Mh, alloc, h⟩
    exact ⟨w, r, _, C, cons, invG, Mh, alloc, h, hp⟩

/-- Shares on the 1771 path are the 1181 share path at weights
`1 + β/(1+β)` with every unit sold. -/
theorem pairPath_shares_eq (P : CanonicalPrimitives I κ J) (hP : Regular P) :
    ∀ t, (pairPath P t).2
      = UnequalPatienceComputeGE.sharePath 0 1 (shareWeights P) P.x0 t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨hK, hx, hxsum⟩ := pairPath_spec' P hP t
    show successorShares P (pairPath P t).1 (pairPath P t).2 = _
    rw [successorShares_eq_saveStep P hP.β_pos hP.A_pos hP.α_pos hK (fun i => (hx i).le) hxsum, ih]
    show _ = ConstrainedShares.pathK 0 1 (fun _ => shareWeights P) P.x0 (t + 1)
    rw [ConstrainedShares.pathK_succ, VotedOwnership.issue_one 0 _ le_rfl]
    rfl

omit [Nonempty I] in
/-- Equal weights leave shares on the simplex unchanged. -/
theorem saveStep_const {c : ℝ} (hc : 0 < c) {x : I → ℝ} (hxsum : (∑ i, x i) = 1) :
    ConstrainedShares.saveStep (fun _ => c) x = x := by
  funext i
  unfold ConstrainedShares.saveStep
  rw [← Finset.mul_sum, hxsum, mul_one]
  field_simp

/-- **The ownership law on the canonical path** (join W1 plus Stage
1181). -/
theorem ownership_law_econ (P : CanonicalPrimitives I κ J) (hP : Regular P) :
    ((∀ i j, P.β i = P.β j) → ∀ t, (econPath P t).x = P.x0) ∧
    ∀ i, (∀ j, j ≠ i → P.β j < P.β i) →
      Tendsto (fun t => (econPath P t).x i) atTop (𝓝 1) ∧
      ∀ j, j ≠ i → Tendsto (fun t => (econPath P t).x j) atTop (𝓝 0) := by
  refine ⟨fun heq t => ?_, fun i hmax => ?_⟩
  · show (pairPath P t).2 = P.x0
    induction t with
    | zero => rfl
    | succ t ih =>
      obtain ⟨hK, hx, hxsum⟩ := pairPath_spec' P hP t
      show successorShares P (pairPath P t).1 (pairPath P t).2 = P.x0
      rw [successorShares_eq_saveStep P hP.β_pos hP.A_pos hP.α_pos hK (fun i => (hx i).le) hxsum, ih]
      obtain ⟨i0⟩ := (inferInstance : Nonempty I)
      have hw : shareWeights P = fun _ => shareWeights P i0 := by
        funext i
        unfold shareWeights focKappa
        rw [heq i i0]
      rw [hw]
      exact saveStep_const (shareWeights_pos P hP.β_pos i0) hP.x0_sum
  · have hsimp : VotedOwnership.Simplex P.x0 :=
      ⟨fun i => (hP.x0_pos i).le, hP.x0_sum⟩
    obtain ⟨-, hvan, hone⟩ := UnequalPatienceComputeGE.patient_concentration
      (γ := 0) (β := shareWeights P) (x0 := P.x0) (i := i) le_rfl
      (shareWeights_pos P hP.β_pos) hsimp (hP.x0_pos i)
      (fun j hj => (shareWeights_lt_iff P hP.β_pos i j).mpr (hmax j hj))
    have hEq : ∀ t, (econPath P t).x
        = UnequalPatienceComputeGE.sharePath 0 1 (shareWeights P) P.x0 t :=
      pairPath_shares_eq P hP
    refine ⟨?_, fun j hj => ?_⟩
    · exact hone.congr (fun t => by rw [hEq t])
    · exact (hvan j hj).congr (fun t => by rw [hEq t])

/-! ## The headline -/

/-- **One theorem for the loop (PARTIAL).** From the Stage 1771
primitives, a viable institutional start and any sequence of named
disturbances, under the two named gaps `hPrice` and `hSettle`, there
is a dated path on which every link of the loop holds
at every date: production pays income that exhausts output, saving
finances investment that builds next capital, ownership moves by the
1181 saving step and concentrates on the most patient, ballots follow
shares, the institution absorbs the disturbance and stays in K_I and
in its OWRV kernel, the dated price clears the compute market, and
investment and the institution are paid for by new saving and
retained escrow, with every owner's escrow covering its share.

Remaining hypotheses: `hPrice`, `hSettle`. Not claimed:
household optimality (1108), kappa level (1793), joint fixed point
(Gate D). -/
theorem endogenous_loop_closes_PARTIAL (P : CanonicalPrimitives I κ J)
    (hP : Regular P) (x0 : InstitutionalState) (hx0 : InstitutionalViability x0)
    (d : ℕ → Disturbance)
    (hPrice : DatedPriceSlack P)
    (hSettle : RetainedSettlement P x0 d) :
    LoopConclusion P x0 d := by
  have hEq := econPath_equilibrium P hP
  have hlegs : ∀ t, StateLegs P (econPath P t) := hEq.1
  refine ⟨loopPath P x0 d, hEq, rfl, fun t => ?_, fun t => ?_, ?_,
    fun t => ?_, fun t => ?_⟩
  · -- the links
    obtain ⟨hK, hx, hxsum, hbal, -, -, hm, -, -, -, -, -, hesc, -, -⟩ := hlegs t
    refine ⟨hm, income_exhausts_of_legs P hP.Lbar_pos (hlegs t), hesc,
      hEq.2.1 t, ?_, hbal, rfl⟩
    show (econPath P (t + 1)).x = _
    rw [hEq.2.2.1 t]
    exact successorShares_eq_saveStep P hP.β_pos hP.A_pos hP.α_pos hK (fun i => (hx i).le) hxsum
  · -- institutions
    have hv := instPath_viable x0 hx0 d t
    exact ⟨hv, viable_subset_kernel hv⟩
  · -- ownership law
    exact ownership_law_econ P hP
  · -- prices (gap B1)
    exact (datedPrice_clears_iff P hP (hlegs t)).mpr (hPrice t)
  · -- financing closes inside (settlement gap)
    refine ⟨(hSettle t).1, fun i => ?_⟩
    obtain ⟨-, hx, -, -, -, -, -, -, -, -, -, -, hesc, -, -⟩ := hlegs t
    show (econPath P t).x i * _ ≤ (econPath P t).esc i
    rw [hesc i]
    exact mul_le_mul_of_nonneg_left (hSettle t).2 (hx i).le

/-- The loop path is the only economic path: any path meeting the
conclusion carries the 1771 path (Stage 1771 uniqueness). -/
theorem loop_econ_unique (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {path : ℕ → LoopState I κ J} (h : JointEquilibrium P (fun t => (path t).econ)) :
    ∀ t, (path t).econ.K = (econPath P t).K ∧ (path t).econ.x = (econPath P t).x := by
  intro t
  obtain ⟨hK, hx, -⟩ := equilibrium_path_unique P h (econPath_equilibrium P hP) t
  exact ⟨hK, hx⟩

/-! ## Witness and NEGATIVEs -/

/-- A family of two-type economies: equal patience `1/2`, technology
`A`, capital share `1/2`, compute share `1/4`, depreciation `δ`,
initial capital `K0`, shares `1/4` and `3/4`, compute input price
`q` at unit requirement, one operator of capacity `cap`, retained
rate `1/10`. -/
noncomputable def famPar (A δ K0 q cap : ℝ) :
    CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) where
  β := fun _ => 1 / 2
  A := A
  α := 1 / 2
  γ := 1 / 4
  δ := δ
  lam := 1
  Lbar := 1
  K0 := K0
  x0 := ![1 / 4, 3 / 4]
  q := fun _ => q
  a := fun _ => 1
  cap := fun _ => cap
  retainedRate := 1 / 10
  floorRate := 0

theorem famPar_regular {A δ K0 q cap : ℝ} (hA : 0 < A) (hδ : δ ≤ 1)
    (hK0 : 0 < K0) (hq : 0 < q) (hcap : 0 < cap) :
    Regular (famPar A δ K0 q cap) where
  β_pos := fun _ => by norm_num [famPar]
  A_pos := hA
  α_pos := by norm_num [famPar]
  α_lt_one := by norm_num [famPar]
  δ_le_one := hδ
  K0_pos := hK0
  x0_pos := fun i => by fin_cases i <;> norm_num [famPar]
  x0_sum := by simp [famPar, Fin.sum_univ_two]; norm_num
  Lbar_pos := by norm_num [famPar]
  γ_pos := by norm_num [famPar]
  γ_lt_one := by norm_num [famPar]
  unitCost_pos := by simp [famPar, JointComputeFactorChoice.unitCost, hq]
  cap_nonneg := fun _ => hcap.le
  cap_pos := by simp [famPar, hcap]

/-- On a balanced family member (capital is a fixed point of the
capital law), the 1771 path is constant at the endowment. -/
theorem famPar_pairPath {A δ K0 q cap : ℝ} (hA : 0 < A) (hδ : δ ≤ 1)
    (hK0 : 0 < K0) (hq : 0 < q) (hcap : 0 < cap)
    (hbal : (1 - δ) * K0
      + sOf (famPar A δ K0 q cap) K0 ![1 / 4, 3 / 4] * (A * K0) = K0) :
    ∀ t, pairPath (famPar A δ K0 q cap) t = (K0, ![1 / 4, 3 / 4]) := by
  have hP := famPar_regular hA hδ hK0 hq hcap
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepPair _ (pairPath _ t) = _
    rw [ih]
    have hsh : successorShares (famPar A δ K0 q cap) K0 ![1 / 4, 3 / 4]
        = ![1 / 4, 3 / 4] := by
      show successorShares _ K0 (famPar A δ K0 q cap).x0 = (famPar A δ K0 q cap).x0
      have hx := hP.x0_pos
      rw [successorShares_eq_saveStep _ hP.β_pos hA hP.α_pos hK0
        (fun i => (hx i).le) hP.x0_sum]
      have hw : shareWeights (famPar A δ K0 q cap)
          = fun _ => shareWeights (famPar A δ K0 q cap) 0 := by
        funext i
        rfl
      rw [hw]
      exact saveStep_const (shareWeights_pos _ hP.β_pos 0) hP.x0_sum
    exact Prod.ext hbal hsh

/-- Compute demand of the family at capital `10000`, unit labour and
price `q = 75 A / 3` is exactly one unit. -/
theorem famPar_demand_one {A : ℝ} (hA : 0 < A) :
    FirmOptimalComputeDemand.Cstar A (1 / 2) (1 / 4) 10000 1 (A * 25) = 1 := by
  unfold FirmOptimalComputeDemand.Cstar FirmOptimalComputeDemand.base
  have h1 : (10000 : ℝ) ^ (1 / 2 : ℝ) = 100 := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num)]
  rw [h1, Real.one_rpow]
  have : 1 / 4 * (A * 100 * 1) / (A * 25) = 1 := by
    rw [div_eq_one_iff_eq (mul_pos hA (by norm_num : (0 : ℝ) < 25)).ne']
    ring
  rw [this, Real.one_rpow]

/-- The disturbance sequence of the witness: the budget is wiped at
every date. -/
def cutEveryDate : ℕ → Disturbance := fun _ => Disturbance.budgetCut

/-- Under repeated budget cuts the costs do not move, the date
advances by one each period, and the budget is refilled. -/
theorem instPath_cut (t : ℕ) :
    adminCost (instPath canonicalInstitutionalState cutEveryDate t) = 100 ∧
      (instPath canonicalInstitutionalState cutEveryDate t).time = 10 + t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hc, ht⟩ := ih
    refine ⟨?_, ?_⟩
    · show adminCost (successorState _ _ Disturbance.budgetCut) = 100
      simp only [successorState, disturbedState, applyGovernanceAction,
        adminCost] at hc ⊢
      exact hc
    · show (instPath canonicalInstitutionalState cutEveryDate t).time + 1
        = 10 + (t + 1)
      rw [ht]
      exact Nat.add_assoc 10 t 1

/-- The witness economy: `A = 3`, `δ = 1/2`, `K0 = 10000`, `q = 75`,
capacity one. -/
noncomputable def witnessPar : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  famPar 3 (1 / 2) 10000 75 1

theorem witness_balanced :
    ∀ t, pairPath witnessPar t = (10000, ![1 / 4, 3 / 4]) := by
  refine famPar_pairPath (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  norm_num [sOf, aggPatience, famPar, Fin.sum_univ_two]

/-- **Balanced witness (exact settlement).** At equal patience exact
settlement and retained funding hold, so the weaker settlement gap
holds and the loop conclusion follows. The institution's date
advances and its budget is wiped and refilled every period. The
economy is balanced: capital stays at `10000` and shares stay at
`1/4, 3/4`. `moving_witness` below is the case where shares move. -/
theorem balanced_witness :
    Regular witnessPar ∧
      InstitutionalViability canonicalInstitutionalState ∧
      DatedPriceSlack witnessPar ∧
      SettlementMatchesInvestment witnessPar ∧
      RetainedFundsAdministration witnessPar canonicalInstitutionalState
        cutEveryDate ∧
      LoopConclusion witnessPar canonicalInstitutionalState cutEveryDate ∧
      (∀ t, (instPath canonicalInstitutionalState cutEveryDate t).time = 10 + t) ∧
      (∀ t, (econPath witnessPar t).K = 10000) := by
  have hP : Regular witnessPar :=
    famPar_regular (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbal := witness_balanced
  have hK : ∀ t, (econPath witnessPar t).K = 10000 := fun t => by
    show (pairPath witnessPar t).1 = 10000
    rw [hbal t]
  have hPrice : DatedPriceSlack witnessPar := by
    intro t
    rw [hK t]
    have h := famPar_demand_one (A := 3) (by norm_num)
    simp only [witnessPar, famPar, JointComputeFactorChoice.unitCost,
      Finset.univ_unique, Finset.sum_singleton]
    norm_num at h ⊢
    rw [h]
  have hSettle : SettlementMatchesInvestment witnessPar := by
    intro t
    show settledSaving (stateOf witnessPar (pairPath witnessPar t))
      = investment witnessPar (stateOf witnessPar (pairPath witnessPar t))
    rw [hbal t]
    norm_num [settledSaving, investment, stateOf, sOf, aggPatience, focKappa,
      dividendPool, witnessPar, famPar, Fin.sum_univ_two]
  have hFund : RetainedFundsAdministration witnessPar canonicalInstitutionalState
      cutEveryDate := by
    intro t
    show ((4 * adminCost (instPath canonicalInstitutionalState cutEveryDate t) : ℕ) : ℝ)
      ≤ (stateOf witnessPar (pairPath witnessPar t)).retained
    rw [(instPath_cut t).1, hbal t]
    norm_num [stateOf, dividendPool, witnessPar, famPar]
  exact ⟨hP, canonical_institutional_viability, hPrice, hSettle, hFund,
    endogenous_loop_closes_PARTIAL witnessPar hP _ canonical_institutional_viability
      _ hPrice (retainedSettlement_of_exact hSettle hFund),
    fun t => (instPath_cut t).2, hK⟩

/-- **NEGATIVE: drop the price gap.** Same economy with capacity
`1/2`. The settlement gap still holds and the institution starts
viable, but compute demand at the dated price exceeds capacity, so
the loop conclusion fails. -/
theorem loop_fails_without_price :
    Regular (famPar 3 (1 / 2) 10000 75 (1 / 2)) ∧
      RetainedSettlement (famPar 3 (1 / 2) 10000 75 (1 / 2))
        canonicalInstitutionalState cutEveryDate ∧
      ¬ DatedPriceSlack (famPar 3 (1 / 2) 10000 75 (1 / 2)) ∧
      ¬ LoopConclusion (famPar 3 (1 / 2) 10000 75 (1 / 2))
        canonicalInstitutionalState cutEveryDate := by
  set P := famPar 3 (1 / 2) 10000 75 (1 / 2) with hPdef
  have hP : Regular P :=
    famPar_regular (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbal : ∀ t, pairPath P t = (10000, ![1 / 4, 3 / 4]) := by
    refine famPar_pairPath (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    norm_num [sOf, aggPatience, famPar, Fin.sum_univ_two]
  have hdem : ¬ FirmOptimalComputeDemand.Cstar P.A P.α P.γ 10000 P.Lbar
      (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j := by
    have h := famPar_demand_one (A := 3) (by norm_num)
    simp only [hPdef, famPar, JointComputeFactorChoice.unitCost,
      Finset.univ_unique, Finset.sum_singleton]
    norm_num at h ⊢
    rw [h]
    norm_num
  have hS : SettlementMatchesInvestment P := fun t => by
    show settledSaving (stateOf P (pairPath P t))
      = investment P (stateOf P (pairPath P t))
    rw [hbal t]
    norm_num [settledSaving, investment, stateOf, sOf, aggPatience, focKappa,
      dividendPool, hPdef, famPar, Fin.sum_univ_two]
  have hF : RetainedFundsAdministration P canonicalInstitutionalState
      cutEveryDate := fun t => by
    show ((4 * adminCost (instPath canonicalInstitutionalState cutEveryDate t) : ℕ) : ℝ)
      ≤ (stateOf P (pairPath P t)).retained
    rw [(instPath_cut t).1, hbal t]
    norm_num [stateOf, dividendPool, hPdef, famPar]
  refine ⟨hP, retainedSettlement_of_exact hS hF, fun h => hdem ?_, ?_⟩
  · have := h 0
    rwa [show (econPath P 0).K = 10000 from by
      show (pairPath P 0).1 = 10000
      rw [hbal 0]] at this
  · intro hc0
    unfold LoopConclusion at hc0
    obtain ⟨path, hEq, -, -, -, -, hprice, -⟩ := hc0
    have hlegs := hEq.1 0
    have hK0 : (path 0).econ.K = 10000 := hEq.2.2.2.1
    have hc := (datedPrice_clears_iff P hP hlegs).mp (hprice 0)
    rw [hK0] at hc
    exact hdem hc

/-- Any path meeting the 1771 equilibrium carries the 1771 saving
and investment at every date (Stage 1771 uniqueness). -/
theorem saving_investment_unique (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {path : ℕ → LoopState I κ J} (hEq : JointEquilibrium P (fun t => (path t).econ))
    (t : ℕ) :
    settledSaving (path t).econ = settledSaving (econPath P t) ∧
      investment P (path t).econ = investment P (econPath P t) := by
  obtain ⟨hK, -, hs, hk, hm, -⟩ :=
    equilibrium_path_unique P hEq (econPath_equilibrium P hP) t
  refine ⟨?_, ?_⟩
  · unfold settledSaving
    rw [hk, hm]
  · unfold investment
    rw [hs, hK]

/-- **NEGATIVE: drop the settlement gap (excess saving).** `A = 5/2`,
`δ = 1/4`, `q = 125/2`. Capital is balanced, demand fits capacity and
retained funding holds, but new saving (one sixth of output) exceeds
investment (one tenth of output): saving has nowhere to go, the
settlement gap fails and so does the loop conclusion. -/
theorem loop_fails_excess_saving :
    Regular (famPar (5 / 2) (1 / 4) 10000 (125 / 2) 1) ∧
      DatedPriceSlack (famPar (5 / 2) (1 / 4) 10000 (125 / 2) 1) ∧
      RetainedFundsAdministration (famPar (5 / 2) (1 / 4) 10000 (125 / 2) 1)
        canonicalInstitutionalState cutEveryDate ∧
      ¬ RetainedSettlement (famPar (5 / 2) (1 / 4) 10000 (125 / 2) 1)
        canonicalInstitutionalState cutEveryDate ∧
      ¬ LoopConclusion (famPar (5 / 2) (1 / 4) 10000 (125 / 2) 1)
        canonicalInstitutionalState cutEveryDate := by
  set P := famPar (5 / 2) (1 / 4) 10000 (125 / 2) 1 with hPdef
  have hP : Regular P :=
    famPar_regular (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbal : ∀ t, pairPath P t = (10000, ![1 / 4, 3 / 4]) := by
    refine famPar_pairPath (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    norm_num [sOf, aggPatience, famPar, Fin.sum_univ_two]
  have hgap : investment P (econPath P 0) < settledSaving (econPath P 0) := by
    show investment P (stateOf P (pairPath P 0))
      < settledSaving (stateOf P (pairPath P 0))
    rw [hbal 0]
    norm_num [settledSaving, investment, stateOf, sOf, aggPatience, focKappa,
      dividendPool, hPdef, famPar, Fin.sum_univ_two]
  refine ⟨hP, fun t => ?_, fun t => ?_, fun h => absurd (h 0).1 (not_le.mpr hgap), ?_⟩
  · rw [show (econPath P t).K = 10000 from by
      show (pairPath P t).1 = 10000
      rw [hbal t]]
    have h := famPar_demand_one (A := 5 / 2) (by norm_num)
    simp only [hPdef, famPar, JointComputeFactorChoice.unitCost,
      Finset.univ_unique, Finset.sum_singleton]
    norm_num at h ⊢
    rw [h]
  · show ((4 * adminCost (instPath canonicalInstitutionalState cutEveryDate t) : ℕ) : ℝ)
      ≤ (stateOf P (pairPath P t)).retained
    rw [(instPath_cut t).1, hbal t]
    norm_num [stateOf, dividendPool, hPdef, famPar]
  · intro hc0
    unfold LoopConclusion at hc0
    obtain ⟨path, hEq, -, -, -, -, -, hfin⟩ := hc0
    obtain ⟨h1, h2⟩ := saving_investment_unique P hP hEq 0
    have := (hfin 0).1
    rw [h1, h2] at this
    linarith

/-- **NEGATIVE: drop the settlement gap (retained pool too small).**
Same economy as the balanced witness with initial capital `100`.
Demand fits capacity and exact settlement holds, but the retained pool
(15) is below the maintenance funding (400), so the settlement gap
fails, owners' escrow cannot cover the institution and the loop
conclusion fails. -/
theorem loop_fails_retained_short :
    Regular (famPar 3 (1 / 2) 100 75 1) ∧
      DatedPriceSlack (famPar 3 (1 / 2) 100 75 1) ∧
      SettlementMatchesInvestment (famPar 3 (1 / 2) 100 75 1) ∧
      ¬ RetainedSettlement (famPar 3 (1 / 2) 100 75 1)
        canonicalInstitutionalState cutEveryDate ∧
      ¬ LoopConclusion (famPar 3 (1 / 2) 100 75 1)
        canonicalInstitutionalState cutEveryDate := by
  set P := famPar 3 (1 / 2) 100 75 1 with hPdef
  have hP : Regular P :=
    famPar_regular (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hbal : ∀ t, pairPath P t = (100, ![1 / 4, 3 / 4]) := by
    refine famPar_pairPath (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    norm_num [sOf, aggPatience, famPar, Fin.sum_univ_two]
  have hret : (econPath P 0).retained = 15 := by
    show (stateOf P (pairPath P 0)).retained = 15
    rw [hbal 0]
    norm_num [stateOf, dividendPool, hPdef, famPar]
  have hfund0 : ((maintenanceAction canonicalInstitutionalState).funding : ℝ) = 400 := by
    norm_num [maintenanceAction, adminCost, canonicalInstitutionalState]
  have hS : SettlementMatchesInvestment P := fun t => by
    show settledSaving (stateOf P (pairPath P t))
      = investment P (stateOf P (pairPath P t))
    rw [hbal t]
    norm_num [settledSaving, investment, stateOf, sOf, aggPatience, focKappa,
      dividendPool, hPdef, famPar, Fin.sum_univ_two]
  have hS0 : investment P (econPath P 0) = settledSaving (econPath P 0) := (hS 0).symm
  refine ⟨hP, fun t => ?_, hS, fun h => ?_, ?_⟩
  · rw [show (econPath P t).K = 100 from by
      show (pairPath P t).1 = 100
      rw [hbal t]]
    simp only [hPdef, famPar, JointComputeFactorChoice.unitCost,
      Finset.univ_unique, Finset.sum_singleton]
    unfold FirmOptimalComputeDemand.Cstar FirmOptimalComputeDemand.base
    have h1 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by norm_num)]
    rw [h1, Real.one_rpow]
    norm_num
    exact Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  · have h0 := (h 0).2
    have hi0 : instPath canonicalInstitutionalState cutEveryDate 0
        = canonicalInstitutionalState := rfl
    rw [hi0, hfund0, hret, hS0, sub_self] at h0
    norm_num at h0
  · intro hc0
    unfold LoopConclusion at hc0
    obtain ⟨path, hEq, hinst, -, -, -, -, hfin⟩ := hc0
    obtain ⟨h1, h2⟩ := saving_investment_unique P hP hEq 0
    have hlegs := hEq.1 0
    obtain ⟨-, hx, -, -, -, -, -, -, -, -, hretl, -, hescl, -, -⟩ := hlegs
    have hK0 : (path 0).econ.K = 100 := hEq.2.2.2.1
    have h0 := (hfin 0).2 0
    rw [hinst, hfund0, hescl 0, hretl, hK0, h1, h2, hS0, sub_self, zero_add] at h0
    norm_num [dividendPool, hPdef, famPar] at h0
    nlinarith [hx 0]

/-- Two types: the 1771 share of type 0 moves in one date exactly when
patience differs. -/
theorem share_moves_of_unequal (P : CanonicalPrimitives (Fin 2) κ J)
    (hP : Regular P) (hne : P.β 0 ≠ P.β 1) :
    (pairPath P 1).2 0 ≠ P.x0 0 := by
  have hx := hP.x0_pos
  have h1 : (pairPath P 1).2
      = ConstrainedShares.saveStep (shareWeights P) P.x0 :=
    successorShares_eq_saveStep P hP.β_pos hP.A_pos hP.α_pos hP.K0_pos
      (fun i => (hx i).le) hP.x0_sum
  rw [h1]
  unfold ConstrainedShares.saveStep
  rw [Fin.sum_univ_two]
  have hw0 := shareWeights_pos P hP.β_pos 0
  have hw1 := shareWeights_pos P hP.β_pos 1
  have hsum : P.x0 0 + P.x0 1 = 1 := by
    have := hP.x0_sum
    rwa [Fin.sum_univ_two] at this
  have hwne : shareWeights P 0 ≠ shareWeights P 1 := by
    intro h
    rcases lt_trichotomy (P.β 0) (P.β 1) with hlt | heq | hgt
    · exact (ne_of_lt ((shareWeights_lt_iff P hP.β_pos 1 0).mpr hlt)) h
    · exact hne heq
    · exact (ne_of_lt ((shareWeights_lt_iff P hP.β_pos 0 1).mpr hgt)) h.symm
  intro heq
  have hden : 0 < shareWeights P 0 * P.x0 0 + shareWeights P 1 * P.x0 1 :=
    add_pos (mul_pos hw0 (hx 0)) (mul_pos hw1 (hx 1))
  rw [div_eq_iff hden.ne'] at heq
  apply hwne
  have hx0 := hx 0
  have hx1 := hx 1
  have h2 : P.x0 0 * P.x0 1 * (shareWeights P 0 - shareWeights P 1) = 0 := by
    linear_combination heq + shareWeights P 0 * P.x0 0 * hsum
  have h3 : P.x0 0 * P.x0 1 ≠ 0 := (mul_pos hx0 hx1).ne'
  have := (mul_eq_zero.mp h2).resolve_left h3
  linarith

/-- The settlement gap at one 1771 state, scaled by output, is affine
in type 0's share. -/
theorem settlement_gap_two (P : CanonicalPrimitives (Fin 2) κ J)
    (hA : 0 < P.A) {K : ℝ} (hK : 0 < K) {x : Fin 2 → ℝ}
    (hxsum : x 0 + x 1 = 1) :
    settledSaving (stateOf P (K, x)) - investment P (stateOf P (K, x))
      = P.A * K * (x 0 * (P.α * focKappa P 0 - P.α * P.β 0
          + (1 - P.β 0) * (1 - P.δ) / P.A)
        + x 1 * (P.α * focKappa P 1 - P.α * P.β 1
          + (1 - P.β 1) * (1 - P.δ) / P.A)) := by
  simp only [settledSaving, investment, stateOf, sOf, aggPatience,
    dividendPool, Fin.sum_univ_two]
  have hx1 : x 1 = 1 - x 0 := by linarith
  have hA' := hA.ne'
  have hK' := hK.ne'
  rw [hx1]
  field_simp
  ring

/-- **NEGATIVE: exact settlement forces equal patience (two types).**
On the 1771 core with two types, `hSettle` fails whenever patience
differs: settlement at dates 0 and 1, where shares differ, pins the
two types' settlement gaps equal, and the gap is strictly monotone in
patience. So on this core the loop with exact settlement closes only
at equal patience, where ownership does not move. -/
theorem settlement_forces_equal_patience_NEGATIVE
    (P : CanonicalPrimitives (Fin 2) κ J) (hP : Regular P)
    (hne : P.β 0 ≠ P.β 1) : ¬ SettlementMatchesInvestment P := by
  intro h
  have hspec0 := pairPath_spec' P hP 0
  have hspec1 := pairPath_spec' P hP 1
  have hs2 : ∀ t, (pairPath P t).2 0 + (pairPath P t).2 1 = 1 := fun t => by
    have := (pairPath_spec' P hP t).2.2
    rwa [Fin.sum_univ_two] at this
  have e0 := h 0
  have e1 := h 1
  have g0 := settlement_gap_two P hP.A_pos hspec0.1 (hs2 0)
  have g1 := settlement_gap_two P hP.A_pos hspec1.1 (hs2 1)
  have e0' : settledSaving (stateOf P ((pairPath P 0).1, (pairPath P 0).2))
      - investment P (stateOf P ((pairPath P 0).1, (pairPath P 0).2)) = 0 :=
    sub_eq_zero.mpr e0
  have e1' : settledSaving (stateOf P ((pairPath P 1).1, (pairPath P 1).2))
      - investment P (stateOf P ((pairPath P 1).1, (pairPath P 1).2)) = 0 :=
    sub_eq_zero.mpr e1
  rw [g0] at e0'
  rw [g1] at e1'
  set h0 := P.α * focKappa P 0 - P.α * P.β 0 + (1 - P.β 0) * (1 - P.δ) / P.A
    with hh0
  set h1 := P.α * focKappa P 1 - P.α * P.β 1 + (1 - P.β 1) * (1 - P.δ) / P.A
    with hh1
  have hAK0 : P.A * (pairPath P 0).1 ≠ 0 := (mul_pos hP.A_pos hspec0.1).ne'
  have hAK1 : P.A * (pairPath P 1).1 ≠ 0 := (mul_pos hP.A_pos hspec1.1).ne'
  have l0 := (mul_eq_zero.mp e0').resolve_left hAK0
  have l1 := (mul_eq_zero.mp e1').resolve_left hAK1
  have hmove : (pairPath P 1).2 0 ≠ (pairPath P 0).2 0 :=
    share_moves_of_unequal P hP hne
  have hh : h0 = h1 := by
    have a0 : (pairPath P 0).2 1 = 1 - (pairPath P 0).2 0 := by linarith [hs2 0]
    have a1 : (pairPath P 1).2 1 = 1 - (pairPath P 1).2 0 := by linarith [hs2 1]
    rw [a0] at l0
    rw [a1] at l1
    have : ((pairPath P 1).2 0 - (pairPath P 0).2 0) * (h0 - h1) = 0 := by
      linear_combination l1 - l0
    have := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hmove)
    linarith
  -- the gap is strictly decreasing in patience
  have hb0 := hP.β_pos 0
  have hb1 := hP.β_pos 1
  have hA := hP.A_pos
  have hα := hP.α_pos
  have hδ : 0 ≤ 1 - P.δ := by linarith [hP.δ_le_one]
  have key : h0 - h1 = (P.β 0 - P.β 1)
      * (P.α / ((1 + P.β 0) * (1 + P.β 1)) - P.α - (1 - P.δ) / P.A) := by
    rw [hh0, hh1]
    unfold focKappa
    have hA' := hA.ne'
    have h0' : 1 + P.β 0 ≠ 0 := by linarith
    have h1' : 1 + P.β 1 ≠ 0 := by linarith
    field_simp
    ring
  have hneg : P.α / ((1 + P.β 0) * (1 + P.β 1)) - P.α - (1 - P.δ) / P.A < 0 := by
    have hd : 1 < (1 + P.β 0) * (1 + P.β 1) := by nlinarith
    have hlt : P.α / ((1 + P.β 0) * (1 + P.β 1)) < P.α :=
      div_lt_self hα hd
    have : 0 ≤ (1 - P.δ) / P.A := div_nonneg hδ hA.le
    linarith
  have : (P.β 0 - P.β 1)
      * (P.α / ((1 + P.β 0) * (1 + P.β 1)) - P.α - (1 - P.δ) / P.A) = 0 := by
    rw [← key, hh, sub_self]
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hneg.ne))

/-! ## Witness with moving ownership -/

/-- Compute demand rises with capital. -/
theorem cstar_mono_K {A α γ L p K K' : ℝ} (hA : 0 ≤ A) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hγ1 : γ < 1) (hL : 0 ≤ L) (hp : 0 < p) (hK : 0 ≤ K) (hKK : K ≤ K') :
    FirmOptimalComputeDemand.Cstar A α γ K L p
      ≤ FirmOptimalComputeDemand.Cstar A α γ K' L p := by
  unfold FirmOptimalComputeDemand.Cstar FirmOptimalComputeDemand.base
  have h1 : K ^ α ≤ K' ^ α := Real.rpow_le_rpow hK hKK hα
  have hLe := Real.rpow_nonneg hL (1 - α - γ)
  apply Real.rpow_le_rpow
  · exact div_nonneg (mul_nonneg hγ (mul_nonneg (mul_nonneg hA
      (Real.rpow_nonneg hK _)) hLe)) hp.le
  · apply div_le_div_of_nonneg_right _ hp.le
    apply mul_le_mul_of_nonneg_left _ hγ
    apply mul_le_mul_of_nonneg_right _ hLe
    exact mul_le_mul_of_nonneg_left h1 hA
  · exact div_nonneg zero_le_one (by linarith)

/-- The moving witness: two types with patience `1/4` and `1/2`,
`A = 19/5`, `α = 1/2`, `γ = 1/4`, `δ = 9/10`, `K0 = 10000`, shares
`1/20` and `19/20`, unit-cost price 95, capacity one, retained rate
`1/2`. -/
noncomputable def movePar : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) where
  β := ![1 / 4, 1 / 2]
  A := 19 / 5
  α := 1 / 2
  γ := 1 / 4
  δ := 9 / 10
  lam := 1
  Lbar := 1
  K0 := 10000
  x0 := ![1 / 20, 19 / 20]
  q := fun _ => 95
  a := fun _ => 1
  cap := fun _ => 1
  retainedRate := 1 / 2
  floorRate := 0

theorem movePar_regular : Regular movePar where
  β_pos := fun i => by fin_cases i <;> norm_num [movePar]
  A_pos := by norm_num [movePar]
  α_pos := by norm_num [movePar]
  α_lt_one := by norm_num [movePar]
  δ_le_one := by norm_num [movePar]
  K0_pos := by norm_num [movePar]
  x0_pos := fun i => by fin_cases i <;> norm_num [movePar]
  x0_sum := by norm_num [movePar, Fin.sum_univ_two]
  Lbar_pos := by norm_num [movePar]
  γ_pos := by norm_num [movePar]
  γ_lt_one := by norm_num [movePar]
  unitCost_pos := by norm_num [movePar, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [movePar]
  cap_pos := by norm_num [movePar]

/-- One date of the moving witness: capital shrinks by half the
impatient share, and the share ratio shrinks by `9/10`. -/
theorem move_step (t : ℕ) :
    (pairPath movePar (t + 1)).1
        = (1 - (pairPath movePar t).2 0 / 2) * (pairPath movePar t).1 ∧
      (pairPath movePar (t + 1)).2 0 * (4 / 3 * (pairPath movePar t).2 1)
        = 9 / 10 * (pairPath movePar (t + 1)).2 1 * (pairPath movePar t).2 0 * (4 / 3) := by
  obtain ⟨hK, hx, hxsum⟩ := pairPath_spec' movePar movePar_regular t
  set K := (pairPath movePar t).1 with hKdef
  set x := (pairPath movePar t).2 with hxdef
  have hs : x 0 + x 1 = 1 := by rwa [Fin.sum_univ_two] at hxsum
  have hsh : (pairPath movePar (t + 1)).2
      = ConstrainedShares.saveStep (shareWeights movePar) x :=
    successorShares_eq_saveStep movePar movePar_regular.β_pos
      movePar_regular.A_pos movePar_regular.α_pos hK (fun i => (hx i).le) hxsum
  have hw0 : shareWeights movePar 0 = 6 / 5 := by
    norm_num [shareWeights, focKappa, movePar]
  have hw1 : shareWeights movePar 1 = 4 / 3 := by
    norm_num [shareWeights, focKappa, movePar]
  refine ⟨?_, ?_⟩
  · show (stepPair movePar (K, x)).1 = _
    have hx1 : x 1 = 1 - x 0 := by linarith
    simp only [stepPair, sOf, aggPatience, Fin.sum_univ_two]
    simp only [movePar, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hx1]
    have hK' := hK.ne'
    field_simp
    ring
  · rw [hsh]
    unfold ConstrainedShares.saveStep
    rw [Fin.sum_univ_two, hw0, hw1]
    have hD : 0 < 6 / 5 * x 0 + 4 / 3 * x 1 := by
      have := hx 0
      have := hx 1
      linarith
    field_simp
    ring

/-- The moving witness path: shares stay on the simplex with the
impatient share falling geometrically, and capital falls but stays
above `10000 * 28/38`. -/
theorem move_spec (t : ℕ) :
    0 < (pairPath movePar t).2 0 ∧ 0 < (pairPath movePar t).2 1 ∧
      (pairPath movePar t).2 0 + (pairPath movePar t).2 1 = 1 ∧
      (pairPath movePar t).2 0 * 19 = (9 / 10) ^ t * (pairPath movePar t).2 1 ∧
      (pairPath movePar t).1 ≤ 10000 ∧
      10000 * (1 - 10 / 38 * (1 - (9 / 10) ^ t)) ≤ (pairPath movePar t).1 := by
  induction t with
  | zero =>
    refine ⟨by norm_num [pairPath, movePar], by norm_num [pairPath, movePar],
      by norm_num [pairPath, movePar], by norm_num [pairPath, movePar],
      by norm_num [pairPath, movePar], by norm_num [pairPath, movePar]⟩
  | succ t ih =>
    obtain ⟨hx0, hx1, hs, hr, hKu, hKl⟩ := ih
    obtain ⟨hK', hx', hxsum'⟩ := pairPath_spec' movePar movePar_regular (t + 1)
    have hs' : (pairPath movePar (t + 1)).2 0 + (pairPath movePar (t + 1)).2 1 = 1 := by
      rwa [Fin.sum_univ_two] at hxsum'
    obtain ⟨hKstep, hshare⟩ := move_step t
    have hu0 : (0 : ℝ) ≤ (9 / 10) ^ t := by positivity
    have hu1 : (9 / 10 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hxb : (pairPath movePar t).2 0 ≤ (9 / 10) ^ t / 19 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    refine ⟨hx' 0, hx' 1, hs', ?_, ?_, ?_⟩
    · -- ratio invariant
      have h43 : (0 : ℝ) < 4 / 3 * (pairPath movePar t).2 1 := by positivity
      rw [pow_succ]
      have := hshare
      nlinarith [hr, hx1]
    · rw [hKstep]
      have hK0 : 0 ≤ (pairPath movePar t).1 := by linarith [hKl, hu1]
      nlinarith
    · rw [hKstep, pow_succ]
      have hB : 10000 * (1 - 10 / 38 * (1 - (9 / 10) ^ t)) ≤ (pairPath movePar t).1 := hKl
      have hfac : 1 - (9 / 10) ^ t / 38 ≤ 1 - (pairPath movePar t).2 0 / 2 := by
        linarith
      have hfac0 : (0 : ℝ) ≤ 1 - (9 / 10) ^ t / 38 := by linarith
      have hKpos : 0 ≤ (pairPath movePar t).1 := by nlinarith
      calc 10000 * (1 - 10 / 38 * (1 - (9 / 10) ^ t * (9 / 10)))
          ≤ (1 - (9 / 10) ^ t / 38) * (10000 * (1 - 10 / 38 * (1 - (9 / 10) ^ t))) := by
            nlinarith
        _ ≤ (1 - (9 / 10) ^ t / 38) * (pairPath movePar t).1 :=
            mul_le_mul_of_nonneg_left hB hfac0
        _ ≤ (1 - (pairPath movePar t).2 0 / 2) * (pairPath movePar t).1 :=
            mul_le_mul_of_nonneg_right hfac hKpos

/-- **Witness with moving ownership.** Patience `1/4` and `1/2`. Both
named gaps hold at every date, so the loop conclusion holds. Exact
settlement fails here (new saving falls short of investment, and
retained escrow covers the rest), shares move every date, and the
patient type's share tends to one. -/
theorem moving_witness :
    Regular movePar ∧
      InstitutionalViability canonicalInstitutionalState ∧
      DatedPriceSlack movePar ∧
      RetainedSettlement movePar canonicalInstitutionalState cutEveryDate ∧
      LoopConclusion movePar canonicalInstitutionalState cutEveryDate ∧
      ¬ SettlementMatchesInvestment movePar ∧
      (∀ t, (econPath movePar (t + 1)).x 0 < (econPath movePar t).x 0) ∧
      Tendsto (fun t => (econPath movePar t).x 1) atTop (𝓝 1) := by
  have hP := movePar_regular
  have hne : movePar.β 0 ≠ movePar.β 1 := by norm_num [movePar]
  have hPrice : DatedPriceSlack movePar := by
    intro t
    obtain ⟨-, -, -, -, hKu, -⟩ := move_spec t
    obtain ⟨hK, -, -⟩ := pairPath_spec' movePar hP t
    have hmono := cstar_mono_K (A := movePar.A) (α := movePar.α) (γ := movePar.γ)
      (L := movePar.Lbar) (p := JointComputeFactorChoice.unitCost movePar.q movePar.a)
      (by norm_num [movePar]) (by norm_num [movePar]) (by norm_num [movePar])
      (by norm_num [movePar]) (by norm_num [movePar]) hP.unitCost_pos hK.le hKu
    refine le_trans hmono ?_
    have h := famPar_demand_one (A := 19 / 5) (by norm_num)
    simp only [movePar, JointComputeFactorChoice.unitCost,
      Finset.univ_unique, Finset.sum_singleton]
    norm_num at h ⊢
    rw [h]
  have hSettle : RetainedSettlement movePar canonicalInstitutionalState
      cutEveryDate := by
    intro t
    obtain ⟨hx0, hx1, hs, -, hKu, hKl⟩ := move_spec t
    obtain ⟨hK, -, -⟩ := pairPath_spec' movePar hP t
    have hu1 : (9 / 10 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hKl' : 7000 ≤ (pairPath movePar t).1 := by
      have : (0 : ℝ) ≤ (9 / 10) ^ t := by positivity
      nlinarith
    have hx1e : (pairPath movePar t).2 1 = 1 - (pairPath movePar t).2 0 := by linarith
    have hfund : ((maintenanceAction (instPath canonicalInstitutionalState
        cutEveryDate t)).funding : ℝ) = 400 := by
      show ((4 * adminCost (instPath canonicalInstitutionalState cutEveryDate t) : ℕ) : ℝ)
        = 400
      rw [(instPath_cut t).1]
      norm_num
    rw [hfund]
    show settledSaving (stateOf movePar (pairPath movePar t))
        ≤ investment movePar (stateOf movePar (pairPath movePar t)) ∧
      investment movePar (stateOf movePar (pairPath movePar t))
          - settledSaving (stateOf movePar (pairPath movePar t)) + 400
        ≤ (stateOf movePar (pairPath movePar t)).retained
    generalize pairPath movePar t = u at *
    obtain ⟨K, x⟩ := u
    simp only at hx0 hx1 hKl' hx1e hK ⊢
    simp only [settledSaving, investment, stateOf, sOf, aggPatience, focKappa,
      dividendPool, Fin.sum_univ_two]
    simp only [movePar, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hx1e]
    have hKne := hK.ne'
    have hdiv : (1 - (x 0 * (1 / 4) + (1 - x 0) * (1 / 2))) * (1 - 9 / 10) * K
        / (19 / 5 * K) = (1 - (x 0 * (1 / 4) + (1 - x 0) * (1 / 2))) * (1 / 38) := by
      field_simp
      ring
    rw [hdiv]
    constructor <;> nlinarith
  refine ⟨hP, canonical_institutional_viability, hPrice, hSettle,
    endogenous_loop_closes_PARTIAL movePar hP _ canonical_institutional_viability
      _ hPrice hSettle,
    settlement_forces_equal_patience_NEGATIVE movePar hP hne, fun t => ?_, ?_⟩
  · obtain ⟨hx0, hx1, -, hr, -, -⟩ := move_spec t
    obtain ⟨hx0', hx1', hs', hr', -, -⟩ := move_spec (t + 1)
    show (pairPath movePar (t + 1)).2 0 < (pairPath movePar t).2 0
    have hs : (pairPath movePar t).2 0 + (pairPath movePar t).2 1 = 1 := (move_spec t).2.2.1
    have hu : (0 : ℝ) < (9 / 10) ^ t := by positivity
    rw [pow_succ] at hr'
    -- ratio falls by 9/10 while shares sum to one
    by_contra hge
    push Not at hge
    nlinarith [mul_pos hu hx1, mul_pos hu hx1']
  · have hlaw := (ownership_law_econ movePar hP).2 1 (fun j hj => by
      fin_cases j
      · norm_num [movePar]
      · exact absurd rfl hj)
    exact hlaw.1

end EndogenousLoopClosure

#print axioms EndogenousLoopClosure.successorShares_eq_saveStep
#print axioms EndogenousLoopClosure.viable_subset_kernel
#print axioms EndogenousLoopClosure.kernel_eq_viable
#print axioms EndogenousLoopClosure.viable_recursive
#print axioms EndogenousLoopClosure.idle_start_doomed_NEGATIVE
#print axioms EndogenousLoopClosure.goodsClear_iff_settlement
#print axioms EndogenousLoopClosure.datedPrice_clears_iff
#print axioms EndogenousLoopClosure.ownership_law_econ
#print axioms EndogenousLoopClosure.retainedSettlement_of_exact
#print axioms EndogenousLoopClosure.endogenous_loop_closes_PARTIAL
#print axioms EndogenousLoopClosure.loop_econ_unique
#print axioms EndogenousLoopClosure.balanced_witness
#print axioms EndogenousLoopClosure.loop_fails_without_price
#print axioms EndogenousLoopClosure.loop_fails_excess_saving
#print axioms EndogenousLoopClosure.loop_fails_retained_short
#print axioms EndogenousLoopClosure.settlement_forces_equal_patience_NEGATIVE
#print axioms EndogenousLoopClosure.moving_witness
