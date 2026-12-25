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
- `hSettle : StockSettlement P R0 x0 d`. At every date new saving
  does not exceed investment, and the retained escrow stock, started
  at `R0` and run along the path, never goes negative. The stock is a
  state variable (`retainedStock`): it fills with each date's
  retention out of output and is drawn down by the financing draw
  (investment less new saving) and by the institution's maintenance
  funding. This covers the Stage 1105 settlement gap and the
  fiscal-revenue residual that Stage 1862 names as OPEN. Escrow is
  held pro rata (`esc_i = x_i * retained`), so drawing on it leaves
  the 1771 share update unchanged. One institutional budget unit is
  read as one unit of output.

**Per-owner financing.** The headline concludes, for every owner and
date, that its escrow plus its pro-rata share of the stock covers its
share of the draw and of the funding. `loop_closes_flow_form`
recovers the earlier, stronger per-owner form (escrow alone covers
the share, `FinancedInside`) whenever the earlier flow hypothesis
`RetainedSettlement` holds, so nothing proved before is lost.

**Owner consumption (separate corollary).** `ownerConsumption_path`:
under the primitive condition `PayoutCoversSaving P`
(`β/(1+β) ≤ 1 - retainedRate` for every type) every owner's
consumption is nonnegative at every date. This condition is not a
hypothesis of the headline.

**What is derived about the stock.** Output splits exactly into
paid-out dividends, wages and retention (`payout_split_of_legs`).
Goods balance with the stock included: consumption, investment,
funding and the stock's change use up output (`goodsBalance_of_legs`).
Both named gaps are necessary as well as sufficient:
`stockSettlement_of_conclusion` and `priceSlack_of_conclusion` read
them back from the conclusion.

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

**Not claimed, and so not assumed.** Four gaps on the original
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
  claimed;
- where the unused levy goes. The maintenance action raises four times
  the administration cost, and one times that cost is used. Goods balance
  counts all of it as used. The rest stays in the institution's budget
  until a budget cut removes it. No household receives it.

None of the first three is hidden in a definition: `Regular`,
`LinksAt`, `OwnershipLaw` and `LoopConclusion` contain no
optimality, kappa-level or fixed-point condition.

**Witnesses.** `moving_witness`: patience `1/4` and `1/2`, retained
rate `1/2`, starting stock zero. Both named gaps hold at every date.
Retention covers the draw and the funding at every date, so the stock
never falls and stays nonnegative forever. Exact settlement fails,
the impatient type's share falls every date and the patient type's
share tends to one; capital falls from 10000 but stays above 7000;
new saving pays about seventy percent of investment and the retained
stock the rest. The institution's budget is wiped and refilled every
date. `balanced_witness`: the equal-patience case, where exact
settlement holds and shares are frozen.

**NEGATIVEs.** Each NEGATIVE keeps every other headline hypothesis (standing
conditions, viable start) and drops one named gap.
`loop_fails_without_price`: drop `hPrice` (capacity below demand),
keep `hSettle`, and the conclusion fails.
`loop_fails_excess_saving`: new saving exceeds investment, so the
settlement gap fails from every starting stock, and so does the
conclusion. `loop_fails_retained_short`: price and exact settlement
hold, but from a zero stock the retained flow (15) is below the
funding (400), so the stock is negative at date 1.
`stock_runs_dry_NEGATIVE`: the moving economy with retained rate
`1/10` and starting stock `10000`; retention falls short of the draw
plus funding by at least 800 every date, so the stock is at most
`10000 - 800 t` and is negative by date 13.
`settlement_forces_equal_patience_NEGATIVE`: exact settlement fails
with unequal patience (kept from the first form).
`idle_start_doomed_NEGATIVE`: no institutional strategy starting
with the idle action is viable.

**Status: PARTIAL.** Remaining hypotheses: `hPrice`, `hSettle`.
Not claimed: optimality, kappa level, joint fixed point.
PROVED only when the hypothesis list is empty.

**Not routed through.** 1186, 1244, 1246, 1665, 1781, 1290, 1880,
1843's appeal condition, 255, 259, 1121, 1146, 1196, 1516, 1596,
1131's distribution_free NEGATIVE.

**Composition correction.** `dated_joint_existence_PARTIAL` is related and NOT used in the proof in this file. Wording above saying this file composes or joins it should be read that way.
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

/-! ## The retained escrow stock -/

/-- Owner `i`'s consumption: the dividend paid out (gross dividend
less its escrowed part) less new saving. -/
def ownerConsumption (z : JointState I κ J) (i : I) : ℝ :=
  z.m i - z.esc i - z.kappa i * z.m i

/-- Consumption with retention carved out of dividends: owners consume
paid-out dividends net of new saving, workers consume wages. -/
def consumptionNet (P : CanonicalPrimitives I κ J) (z : JointState I κ J) : ℝ :=
  (∑ i, ownerConsumption z i) + z.w * P.Lbar

/-- The draw on the retained stock that finances investment beyond new
saving. -/
def draw (P : CanonicalPrimitives I κ J) (z : JointState I κ J) : ℝ :=
  investment P z - settledSaving z

/-- **The retained escrow stock.** It starts at `R0`, fills with each
date's retention out of output, and is drawn down by the financing
draw and by the institution's funding. -/
def retainedStock (P : CanonicalPrimitives I κ J) (R0 : ℝ)
    (e : ℕ → JointState I κ J) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => R0
  | t + 1 => retainedStock P R0 e f t + (e t).retained - draw P (e t) - f t

/-- Funding drawn by the institution along the institutional path. -/
def fundingPath (x0 : InstitutionalState) (d : ℕ → Disturbance) (t : ℕ) : ℝ :=
  ((maintenanceAction (instPath x0 d t)).funding : ℝ)

/-- **Goods balance with the stock.** Consumption, investment, the
institution's funding and the net addition to the retained stock use
up output. -/
def GoodsBalance (P : CanonicalPrimitives I κ J) (z : JointState I κ J)
    (f R R' : ℝ) : Prop :=
  consumptionNet P z + investment P z + f + (R' - R) = P.A * z.K

/-- **Settlement gap, stock form (the hypothesis used).** At every date
new saving does not exceed investment, and the retained stock, started
at `R0` and run along the path, never goes negative. -/
def StockSettlement (P : CanonicalPrimitives I κ J) (R0 : ℝ)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) : Prop :=
  (∀ t, settledSaving (econPath P t) ≤ investment P (econPath P t)) ∧
    ∀ t, 0 ≤ retainedStock P R0 (econPath P) (fundingPath x0 d) t

/-- Paid-out dividends cover new saving: `β/(1+β) ≤ 1 - retainedRate`
for every type. A condition on primitives only. -/
def PayoutCoversSaving (P : CanonicalPrimitives I κ J) : Prop :=
  ∀ i, focKappa P i ≤ 1 - P.retainedRate

/-- The flow form implies the stock form from any nonnegative start:
when retention covers the draw and the funding at every date, the
stock never falls. -/
theorem stockSettlement_of_flow {P : CanonicalPrimitives I κ J} {R0 : ℝ}
    {x0 : InstitutionalState} {d : ℕ → Disturbance} (hR0 : 0 ≤ R0)
    (h : RetainedSettlement P x0 d) : StockSettlement P R0 x0 d := by
  refine ⟨fun t => (h t).1, fun t => ?_⟩
  induction t with
  | zero => exact hR0
  | succ t ih =>
    have h2 : investment P (econPath P t) - settledSaving (econPath P t)
        + fundingPath x0 d t ≤ (econPath P t).retained := (h t).2
    show 0 ≤ retainedStock P R0 (econPath P) (fundingPath x0 d) t
      + (econPath P t).retained - draw P (econPath P t) - fundingPath x0 d t
    unfold draw
    linarith

/-! ## Links of the loop -/

/-- The links of the loop between one date and the next. -/
structure LinksAt (P : CanonicalPrimitives I κ J) (dt : Disturbance)
    (u u' : LoopState I κ J) : Prop where
  /-- Production to household income: dividends by ownership share. -/
  income : ∀ i, u.econ.m i = u.econ.x i * dividendPool P u.econ.K
  /-- Income exhausts output: dividends plus wages equal output. -/
  income_exhausts : (∑ i, u.econ.m i) + u.econ.w * P.Lbar = P.A * u.econ.K
  /-- Output splits into paid-out dividends, wages and retention. -/
  payout_split : (∑ i, (u.econ.m i - u.econ.esc i)) + u.econ.w * P.Lbar
    + u.econ.retained = P.A * u.econ.K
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
follows its law, the dated price clears the compute market, new
saving does not exceed investment, the retained stock stays
nonnegative, goods balance with the stock's drawdown included, and
each owner's escrow plus its pro-rata share of the stock covers its
share of the draw and of the institution's funding. -/
def LoopConclusion (P : CanonicalPrimitives I κ J) (R0 : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) : Prop :=
  ∃ path : ℕ → LoopState I κ J,
    JointEquilibrium P (fun t => (path t).econ) ∧
    (path 0).inst = x0 ∧
    (∀ t, LinksAt P (d t) (path t) (path (t + 1))) ∧
    (∀ t, InstitutionalViability (path t).inst ∧
      (path t).inst ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
    OwnershipLaw P path ∧
    (∀ t, DatedPriceClears P (path t).econ) ∧
    (∀ t, settledSaving (path t).econ ≤ investment P (path t).econ) ∧
    (∀ t, 0 ≤ retainedStock P R0 (fun s => (path s).econ)
      (fun s => ((maintenanceAction (path s).inst).funding : ℝ)) t) ∧
    (∀ t, GoodsBalance P (path t).econ ((maintenanceAction (path t).inst).funding : ℝ)
      (retainedStock P R0 (fun s => (path s).econ)
        (fun s => ((maintenanceAction (path s).inst).funding : ℝ)) t)
      (retainedStock P R0 (fun s => (path s).econ)
        (fun s => ((maintenanceAction (path s).inst).funding : ℝ)) (t + 1))) ∧
    (∀ t i, (path t).econ.x i * (draw P (path t).econ
        + ((maintenanceAction (path t).inst).funding : ℝ))
      ≤ (path t).econ.esc i + (path t).econ.x i * retainedStock P R0
        (fun s => (path s).econ) (fun s => ((maintenanceAction (path s).inst).funding : ℝ)) t)

/-- Financing closes inside the economy at one date, flow form: new
saving does not exceed investment, and every owner's escrow covers its
pro-rata share of the draw and of the institution's funding. -/
def FinancedInside (P : CanonicalPrimitives I κ J) (z : JointState I κ J)
    (funding : ℝ) : Prop :=
  settledSaving z ≤ investment P z ∧
    ∀ i, z.x i * (investment P z - settledSaving z + funding) ≤ z.esc i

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

omit [Nonempty I] in
/-- Output splits into paid-out dividends, wages and retention on any
state satisfying the 1771 legs. -/
theorem payout_split_of_legs (P : CanonicalPrimitives I κ J)
    (hL : 0 < P.Lbar) {z : JointState I κ J} (hz : StateLegs P z) :
    (∑ i, (z.m i - z.esc i)) + z.w * P.Lbar + z.retained = P.A * z.K := by
  have hY := income_exhausts_of_legs P hL hz
  obtain ⟨-, -, hxsum, -, -, -, -, -, -, -, -, -, hesc, -, -⟩ := hz
  have hE : (∑ i, z.esc i) = z.retained := by
    rw [Finset.sum_congr rfl (fun i _ => hesc i), ← Finset.sum_mul, hxsum, one_mul]
  rw [Finset.sum_sub_distrib, hE]
  linarith

omit [Nonempty I] in
/-- **Goods balance, derived.** On any state satisfying the 1771 legs,
with the stock moving by retention less draw less funding, goods
balance with the stock's change included. -/
theorem goodsBalance_of_legs (P : CanonicalPrimitives I κ J)
    (hL : 0 < P.Lbar) {z : JointState I κ J} (hz : StateLegs P z) (f R : ℝ) :
    GoodsBalance P z f R (R + z.retained - draw P z - f) := by
  have hpay := payout_split_of_legs P hL hz
  unfold GoodsBalance consumptionNet ownerConsumption draw settledSaving
  have hsplit : (∑ i, (z.m i - z.esc i - z.kappa i * z.m i))
      = (∑ i, (z.m i - z.esc i)) - ∑ i, z.kappa i * z.m i := by
    rw [← Finset.sum_sub_distrib]
  rw [hsplit]
  linarith

omit [Nonempty I] in
/-- Owner consumption is nonnegative on any state satisfying the 1771
legs, when paid-out dividends cover new saving. -/
theorem ownerConsumption_nonneg (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hPay : PayoutCoversSaving P) {z : JointState I κ J} (hz : StateLegs P z) (i : I) :
    0 ≤ ownerConsumption z i := by
  obtain ⟨hK, hx, -, -, hk, -, hm, -, -, -, hret, -, hesc, -, -⟩ := hz
  unfold ownerConsumption
  rw [hesc i, hm i, hret, hk]
  have hV : 0 < dividendPool P z.K := mul_pos hP.α_pos (mul_pos hP.A_pos hK)
  have h := hPay i
  have : z.x i * dividendPool P z.K - z.x i * (P.retainedRate * dividendPool P z.K)
      - focKappa P i * (z.x i * dividendPool P z.K)
      = z.x i * dividendPool P z.K * (1 - P.retainedRate - focKappa P i) := by ring
  rw [this]
  exact mul_nonneg (mul_pos (hx i) hV).le (by linarith)

omit [Nonempty I] [Fintype κ] [Fintype J] in
/-- The institutional coordinate of any path meeting the links is the
institutional path. -/
theorem path_inst_eq {P : CanonicalPrimitives I κ J} {x0 : InstitutionalState}
    {d : ℕ → Disturbance} {path : ℕ → LoopState I κ J} (h0 : (path 0).inst = x0)
    (hl : ∀ t, LinksAt P (d t) (path t) (path (t + 1))) :
    ∀ t, (path t).inst = instPath x0 d t := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [(hl t).institutions, ih]
    rfl

/-! ## The headline -/

/-- **One theorem for the loop (PARTIAL).** From the Stage 1771
primitives, a viable institutional start and any sequence of named
disturbances, under the two named gaps `hPrice` and `hSettle`, there
is a dated path on which every link of the loop holds
at every date: production pays income that exhausts output, saving
finances investment that builds next capital, ownership moves by the
1181 saving step and concentrates on the most patient, ballots follow
shares, the institution absorbs the disturbance and stays in K_I and
in its OWRV kernel, the dated price clears the compute market, new
saving does not exceed investment, the retained escrow stock stays
nonnegative while it pays the rest of investment and the institution,
goods balance with the stock's drawdown included, and each owner's
escrow plus its share of the stock covers its share of the draw and of
the institution's funding.

Remaining hypotheses: `hPrice`, `hSettle`. Not claimed:
household optimality (1108), kappa level (1793), joint fixed point
(Gate D). -/
theorem endogenous_loop_closes_PARTIAL (P : CanonicalPrimitives I κ J)
    (hP : Regular P) (R0 : ℝ) (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hPrice : DatedPriceSlack P)
    (hSettle : StockSettlement P R0 x0 d) :
    LoopConclusion P R0 x0 d := by
  have hEq := econPath_equilibrium P hP
  have hlegs : ∀ t, StateLegs P (econPath P t) := hEq.1
  refine ⟨loopPath P x0 d, hEq, rfl, fun t => ?_, fun t => ?_, ?_,
    fun t => ?_, hSettle.1, hSettle.2, fun t => ?_, fun t i => ?_⟩
  · -- the links
    obtain ⟨hK, hx, hxsum, hbal, -, -, hm, -, -, -, -, -, hesc, -, -⟩ := hlegs t
    refine ⟨hm, income_exhausts_of_legs P hP.Lbar_pos (hlegs t),
      payout_split_of_legs P hP.Lbar_pos (hlegs t), hesc,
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
  · -- goods balance with the stock (derived)
    exact goodsBalance_of_legs P hP.Lbar_pos (hlegs t) _ _
  · -- per-owner financing from the stock (derived from `hSettle`)
    obtain ⟨-, hx, -, -, -, -, -, -, -, -, -, -, hesc, -, -⟩ := hlegs t
    have h1 : 0 ≤ retainedStock P R0 (econPath P) (fundingPath x0 d) t
        + (econPath P t).retained - draw P (econPath P t) - fundingPath x0 d t :=
      hSettle.2 (t + 1)
    show (econPath P t).x i * (draw P (econPath P t) + fundingPath x0 d t)
      ≤ (econPath P t).esc i
        + (econPath P t).x i * retainedStock P R0 (econPath P) (fundingPath x0 d) t
    rw [hesc i]
    nlinarith [mul_nonneg (hx i).le h1]

/-- **Flow form recovers the per-owner escrow conclusion.** When
retention covers the draw and the funding at every date
(`RetainedSettlement`, the earlier hypothesis), the loop conclusion
holds from a zero stock and, at every date, each owner's escrow alone
covers its share of the draw and of the funding (`FinancedInside`). -/
theorem loop_closes_flow_form (P : CanonicalPrimitives I κ J)
    (hP : Regular P) (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hPrice : DatedPriceSlack P) (hFlow : RetainedSettlement P x0 d) :
    LoopConclusion P 0 x0 d ∧
      ∀ t, FinancedInside P (econPath P t) (fundingPath x0 d t) := by
  refine ⟨endogenous_loop_closes_PARTIAL P hP 0 x0 hx0 d hPrice
    (stockSettlement_of_flow le_rfl hFlow), fun t => ⟨(hFlow t).1, fun i => ?_⟩⟩
  obtain ⟨-, hx, -, -, -, -, -, -, -, -, -, -, hesc, -, -⟩ :=
    (econPath_equilibrium P hP).1 t
  rw [hesc i]
  exact mul_le_mul_of_nonneg_left (hFlow t).2 (hx i).le

/-- **Owner consumption on the path.** Under the primitive condition
`hPay` (paid-out dividends cover new saving), every owner's
consumption is nonnegative at every date. -/
theorem ownerConsumption_path (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hPay : PayoutCoversSaving P) :
    ∀ t i, 0 ≤ ownerConsumption (econPath P t) i := fun t i =>
  ownerConsumption_nonneg P hP hPay ((econPath_equilibrium P hP).1 t) i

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

/-- The institution's funding under repeated budget cuts is 400 at
every date. -/
theorem fundingPath_cut (t : ℕ) :
    fundingPath canonicalInstitutionalState cutEveryDate t = 400 := by
  show ((4 * adminCost (instPath canonicalInstitutionalState cutEveryDate t) : ℕ) : ℝ) = 400
  rw [(instPath_cut t).1]
  norm_num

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
      LoopConclusion witnessPar 0 canonicalInstitutionalState cutEveryDate ∧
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
    endogenous_loop_closes_PARTIAL witnessPar hP 0 _ canonical_institutional_viability
      _ hPrice (stockSettlement_of_flow le_rfl (retainedSettlement_of_exact hSettle hFund)),
    fun t => (instPath_cut t).2, hK⟩

/-- **NEGATIVE: drop the price gap.** Same economy with capacity
`1/2`. Every other hypothesis of the headline holds (standing
conditions, viable start, the stock settlement gap from a zero stock),
but compute demand at the dated price exceeds capacity, so the loop
conclusion fails. -/
theorem loop_fails_without_price :
    Regular (famPar 3 (1 / 2) 10000 75 (1 / 2)) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      StockSettlement (famPar 3 (1 / 2) 10000 75 (1 / 2)) 0
        canonicalInstitutionalState cutEveryDate ∧
      ¬ DatedPriceSlack (famPar 3 (1 / 2) 10000 75 (1 / 2)) ∧
      ¬ LoopConclusion (famPar 3 (1 / 2) 10000 75 (1 / 2)) 0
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
  refine ⟨hP, canonical_institutional_viability,
    stockSettlement_of_flow le_rfl (retainedSettlement_of_exact hS hF), fun h => hdem ?_, ?_⟩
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

/-- **The settlement gap is necessary.** Any path meeting the loop
conclusion carries the 1771 path, its saving, investment, retention
and institutional funding, so the conclusion gives back the stock
form of the settlement gap. -/
theorem stockSettlement_of_conclusion {P : CanonicalPrimitives I κ J} (hP : Regular P)
    {R0 : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (h : LoopConclusion P R0 x0 d) : StockSettlement P R0 x0 d := by
  unfold LoopConclusion at h
  obtain ⟨path, hEq, h0, hl, -, -, -, hsav, hstock, -, -⟩ := h
  have hinst := path_inst_eq h0 hl
  have hst : ∀ t, retainedStock P R0 (fun s => (path s).econ)
      (fun s => ((maintenanceAction (path s).inst).funding : ℝ)) t
        = retainedStock P R0 (econPath P) (fundingPath x0 d) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      obtain ⟨h1, h2⟩ := saving_investment_unique P hP hEq t
      have hret : (path t).econ.retained = (econPath P t).retained :=
        (equilibrium_path_unique P hEq (econPath_equilibrium P hP) t).2.2.2.2.2.2.2.2.1
      have e1 : draw P (path t).econ = draw P (econPath P t) := by
        unfold draw
        rw [h1, h2]
      simp only [retainedStock]
      rw [ih, hret, e1, hinst t]
      rfl
  refine ⟨fun t => ?_, fun t => ?_⟩
  · obtain ⟨h1, h2⟩ := saving_investment_unique P hP hEq t
    have := hsav t
    rwa [h1, h2] at this
  · rw [← hst t]
    exact hstock t

/-- **The price gap is necessary.** Any path meeting the loop
conclusion carries the 1771 capital path, so the conclusion gives
back `DatedPriceSlack`. -/
theorem priceSlack_of_conclusion {P : CanonicalPrimitives I κ J} (hP : Regular P)
    {R0 : ℝ} {x0 : InstitutionalState} {d : ℕ → Disturbance}
    (h : LoopConclusion P R0 x0 d) : DatedPriceSlack P := by
  unfold LoopConclusion at h
  obtain ⟨path, hEq, -, -, -, -, hprice, -⟩ := h
  intro t
  have hc := (datedPrice_clears_iff P hP (hEq.1 t)).mp (hprice t)
  have hK : (path t).econ.K = (econPath P t).K := (loop_econ_unique P hP hEq t).1
  rwa [hK] at hc

/-- **NEGATIVE: drop the settlement gap (excess saving).** `A = 5/2`,
`δ = 1/4`, `q = 125/2`. Capital is balanced, demand fits capacity and
retained funding holds, but new saving (one sixth of output) exceeds
investment (one tenth of output): saving has nowhere to go, the
settlement gap fails and so does the loop conclusion. -/
theorem loop_fails_excess_saving :
    Regular (famPar (5 / 2) (1 / 4) 10000 (125 / 2) 1) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      DatedPriceSlack (famPar (5 / 2) (1 / 4) 10000 (125 / 2) 1) ∧
      RetainedFundsAdministration (famPar (5 / 2) (1 / 4) 10000 (125 / 2) 1)
        canonicalInstitutionalState cutEveryDate ∧
      ∀ R0, ¬ StockSettlement (famPar (5 / 2) (1 / 4) 10000 (125 / 2) 1) R0
          canonicalInstitutionalState cutEveryDate ∧
        ¬ LoopConclusion (famPar (5 / 2) (1 / 4) 10000 (125 / 2) 1) R0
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
  refine ⟨hP, canonical_institutional_viability, fun t => ?_, fun t => ?_,
    fun R0 => ⟨fun h => absurd (h.1 0) (not_le.mpr hgap),
    fun h => absurd ((stockSettlement_of_conclusion hP h).1 0) (not_le.mpr hgap)⟩⟩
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
/-- **NEGATIVE: drop the settlement gap (retained pool too small).**
Same economy as the balanced witness with initial capital `100`.
Demand fits capacity and exact settlement holds, but the retained pool
(15) is below the maintenance funding (400), so the settlement gap
fails, owners' escrow cannot cover the institution and the loop
conclusion fails. -/
theorem loop_fails_retained_short :
    Regular (famPar 3 (1 / 2) 100 75 1) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      DatedPriceSlack (famPar 3 (1 / 2) 100 75 1) ∧
      SettlementMatchesInvestment (famPar 3 (1 / 2) 100 75 1) ∧
      ¬ StockSettlement (famPar 3 (1 / 2) 100 75 1) 0
        canonicalInstitutionalState cutEveryDate ∧
      ¬ LoopConclusion (famPar 3 (1 / 2) 100 75 1) 0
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
  have hS : SettlementMatchesInvestment P := fun t => by
    show settledSaving (stateOf P (pairPath P t))
      = investment P (stateOf P (pairPath P t))
    rw [hbal t]
    norm_num [settledSaving, investment, stateOf, sOf, aggPatience, focKappa,
      dividendPool, hPdef, famPar, Fin.sum_univ_two]
  have hS0 : investment P (econPath P 0) = settledSaving (econPath P 0) := (hS 0).symm
  refine ⟨hP, canonical_institutional_viability, fun t => ?_, hS, fun h => ?_, ?_⟩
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
  · have h1 := h.2 1
    have hfd : fundingPath canonicalInstitutionalState cutEveryDate 0 = 400 :=
      fundingPath_cut 0
    simp only [retainedStock] at h1
    unfold draw at h1
    rw [hret, hS0, sub_self, hfd] at h1
    norm_num at h1
  · intro hc
    have h := stockSettlement_of_conclusion hP hc
    have h1 := h.2 1
    have hfd : fundingPath canonicalInstitutionalState cutEveryDate 0 = 400 :=
      fundingPath_cut 0
    simp only [retainedStock] at h1
    unfold draw at h1
    rw [hret, hS0, sub_self, hfd] at h1
    norm_num at h1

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
`1/20` and `19/20`, unit-cost price 95, capacity one, retained rate `r`. -/
noncomputable def moveParR (r : ℝ) : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) where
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
  retainedRate := r
  floorRate := 0

theorem movePar_regular (r : ℝ) : Regular (moveParR r) where
  β_pos := fun i => by fin_cases i <;> norm_num [moveParR]
  A_pos := by norm_num [moveParR]
  α_pos := by norm_num [moveParR]
  α_lt_one := by norm_num [moveParR]
  δ_le_one := by norm_num [moveParR]
  K0_pos := by norm_num [moveParR]
  x0_pos := fun i => by fin_cases i <;> norm_num [moveParR]
  x0_sum := by norm_num [moveParR, Fin.sum_univ_two]
  Lbar_pos := by norm_num [moveParR]
  γ_pos := by norm_num [moveParR]
  γ_lt_one := by norm_num [moveParR]
  unitCost_pos := by norm_num [moveParR, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => by norm_num [moveParR]
  cap_pos := by norm_num [moveParR]

/-- One date of the moving witness: capital shrinks by half the
impatient share, and the share ratio shrinks by `9/10`. -/
theorem move_step (r : ℝ) (t : ℕ) :
    (pairPath (moveParR r) (t + 1)).1
        = (1 - (pairPath (moveParR r) t).2 0 / 2) * (pairPath (moveParR r) t).1 ∧
      (pairPath (moveParR r) (t + 1)).2 0 * (4 / 3 * (pairPath (moveParR r) t).2 1)
        = 9 / 10 * (pairPath (moveParR r) (t + 1)).2 1 * (pairPath (moveParR r) t).2 0 * (4 / 3) := by
  obtain ⟨hK, hx, hxsum⟩ := pairPath_spec' (moveParR r) (movePar_regular r) t
  set K := (pairPath (moveParR r) t).1 with hKdef
  set x := (pairPath (moveParR r) t).2 with hxdef
  have hs : x 0 + x 1 = 1 := by rwa [Fin.sum_univ_two] at hxsum
  have hsh : (pairPath (moveParR r) (t + 1)).2
      = ConstrainedShares.saveStep (shareWeights (moveParR r)) x :=
    successorShares_eq_saveStep (moveParR r) (movePar_regular r).β_pos
      (movePar_regular r).A_pos (movePar_regular r).α_pos hK (fun i => (hx i).le) hxsum
  have hw0 : shareWeights (moveParR r) 0 = 6 / 5 := by
    norm_num [shareWeights, focKappa, moveParR]
  have hw1 : shareWeights (moveParR r) 1 = 4 / 3 := by
    norm_num [shareWeights, focKappa, moveParR]
  refine ⟨?_, ?_⟩
  · show (stepPair (moveParR r) (K, x)).1 = _
    have hx1 : x 1 = 1 - x 0 := by linarith
    simp only [stepPair, sOf, aggPatience, Fin.sum_univ_two]
    simp only [moveParR, Matrix.cons_val_zero, Matrix.cons_val_one]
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
theorem move_spec (r : ℝ) (t : ℕ) :
    0 < (pairPath (moveParR r) t).2 0 ∧ 0 < (pairPath (moveParR r) t).2 1 ∧
      (pairPath (moveParR r) t).2 0 + (pairPath (moveParR r) t).2 1 = 1 ∧
      (pairPath (moveParR r) t).2 0 * 19 = (9 / 10) ^ t * (pairPath (moveParR r) t).2 1 ∧
      (pairPath (moveParR r) t).1 ≤ 10000 ∧
      10000 * (1 - 10 / 38 * (1 - (9 / 10) ^ t)) ≤ (pairPath (moveParR r) t).1 := by
  induction t with
  | zero =>
    refine ⟨by norm_num [pairPath, moveParR], by norm_num [pairPath, moveParR],
      by norm_num [pairPath, moveParR], by norm_num [pairPath, moveParR],
      by norm_num [pairPath, moveParR], by norm_num [pairPath, moveParR]⟩
  | succ t ih =>
    obtain ⟨hx0, hx1, hs, hr, hKu, hKl⟩ := ih
    obtain ⟨hK', hx', hxsum'⟩ := pairPath_spec' (moveParR r) (movePar_regular r) (t + 1)
    have hs' : (pairPath (moveParR r) (t + 1)).2 0 + (pairPath (moveParR r) (t + 1)).2 1 = 1 := by
      rwa [Fin.sum_univ_two] at hxsum'
    obtain ⟨hKstep, hshare⟩ := move_step r t
    have hu0 : (0 : ℝ) ≤ (9 / 10) ^ t := by positivity
    have hu1 : (9 / 10 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hxb : (pairPath (moveParR r) t).2 0 ≤ (9 / 10) ^ t / 19 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    refine ⟨hx' 0, hx' 1, hs', ?_, ?_, ?_⟩
    · -- ratio invariant
      have h43 : (0 : ℝ) < 4 / 3 * (pairPath (moveParR r) t).2 1 := by positivity
      rw [pow_succ]
      have := hshare
      nlinarith [hr, hx1]
    · rw [hKstep]
      have hK0 : 0 ≤ (pairPath (moveParR r) t).1 := by linarith [hKl, hu1]
      nlinarith
    · rw [hKstep, pow_succ]
      have hB : 10000 * (1 - 10 / 38 * (1 - (9 / 10) ^ t)) ≤ (pairPath (moveParR r) t).1 := hKl
      have hfac : 1 - (9 / 10) ^ t / 38 ≤ 1 - (pairPath (moveParR r) t).2 0 / 2 := by
        linarith
      have hfac0 : (0 : ℝ) ≤ 1 - (9 / 10) ^ t / 38 := by linarith
      have hKpos : 0 ≤ (pairPath (moveParR r) t).1 := by nlinarith
      calc 10000 * (1 - 10 / 38 * (1 - (9 / 10) ^ t * (9 / 10)))
          ≤ (1 - (9 / 10) ^ t / 38) * (10000 * (1 - 10 / 38 * (1 - (9 / 10) ^ t))) := by
            nlinarith
        _ ≤ (1 - (9 / 10) ^ t / 38) * (pairPath (moveParR r) t).1 :=
            mul_le_mul_of_nonneg_left hB hfac0
        _ ≤ (1 - (pairPath (moveParR r) t).2 0 / 2) * (pairPath (moveParR r) t).1 :=
            mul_le_mul_of_nonneg_right hfac hKpos

/-- Flows on the moving witness at one date, in terms of capital `K`
and the impatient share `x0`: new saving is `19/10 K (1/3 - 2/15 x0)`,
investment is `K (9/10 - x0/2)`, retention is `19/10 r K`. -/
theorem move_flows (r : ℝ) (t : ℕ) :
    settledSaving (econPath (moveParR r) t)
        = 19 / 10 * (pairPath (moveParR r) t).1 * (1 / 3 - 2 / 15 * (pairPath (moveParR r) t).2 0) ∧
      investment (moveParR r) (econPath (moveParR r) t)
        = (pairPath (moveParR r) t).1 * (9 / 10 - (pairPath (moveParR r) t).2 0 / 2) ∧
      (econPath (moveParR r) t).retained = 19 / 10 * r * (pairPath (moveParR r) t).1 := by
  obtain ⟨-, -, hs, -, -, -⟩ := move_spec r t
  obtain ⟨hK, -, -⟩ := pairPath_spec' (moveParR r) (movePar_regular r) t
  have hx1e : (pairPath (moveParR r) t).2 1 = 1 - (pairPath (moveParR r) t).2 0 := by linarith
  show settledSaving (stateOf (moveParR r) (pairPath (moveParR r) t)) = _ ∧
    investment (moveParR r) (stateOf (moveParR r) (pairPath (moveParR r) t)) = _ ∧
    (stateOf (moveParR r) (pairPath (moveParR r) t)).retained = _
  generalize pairPath (moveParR r) t = u at *
  obtain ⟨K, x⟩ := u
  simp only at hx1e hK ⊢
  simp only [settledSaving, investment, stateOf, sOf, aggPatience, focKappa,
    dividendPool, Fin.sum_univ_two]
  simp only [moveParR, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hx1e]
  have hKne := hK.ne'
  refine ⟨by ring, ?_, by ring⟩
  field_simp
  ring

/-- Bounds on the moving witness at one date: capital in
`[7000, 10000]` and the impatient share in `(0, 1/19]`. -/
theorem move_bounds (r : ℝ) (t : ℕ) :
    7000 ≤ (pairPath (moveParR r) t).1 ∧ (pairPath (moveParR r) t).1 ≤ 10000 ∧
      0 < (pairPath (moveParR r) t).2 0 ∧ (pairPath (moveParR r) t).2 0 ≤ 1 / 19 := by
  obtain ⟨hx0, hx1, hs, hr, hKu, hKl⟩ := move_spec r t
  have hu0 : (0 : ℝ) ≤ (9 / 10) ^ t := by positivity
  have hu1 : (9 / 10 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨by nlinarith, hKu, hx0, ?_⟩
  have : (pairPath (moveParR r) t).2 0 * 19 ≤ 1 := by
    rw [hr]
    nlinarith
  linarith

/-- New saving never exceeds investment on the moving witness. -/
theorem move_saving_le (r : ℝ) (t : ℕ) :
    settledSaving (econPath (moveParR r) t) ≤ investment (moveParR r) (econPath (moveParR r) t) := by
  obtain ⟨h1, h2, -⟩ := move_flows r t
  obtain ⟨hKl, -, hx0, hx0u⟩ := move_bounds r t
  rw [h1, h2]
  nlinarith

/-- The dated price clears on the moving witness at every date. -/
theorem move_priceSlack (r : ℝ) : DatedPriceSlack (moveParR r) := by
  have hP := movePar_regular r
  intro t
  obtain ⟨-, hKu, -, -⟩ := move_bounds r t
  obtain ⟨hK, -, -⟩ := pairPath_spec' (moveParR r) hP t
  have hmono := cstar_mono_K (A := (moveParR r).A) (α := (moveParR r).α)
    (γ := (moveParR r).γ) (L := (moveParR r).Lbar)
    (p := JointComputeFactorChoice.unitCost (moveParR r).q (moveParR r).a)
    (by norm_num [moveParR]) (by norm_num [moveParR]) (by norm_num [moveParR])
    (by norm_num [moveParR]) (by norm_num [moveParR]) hP.unitCost_pos hK.le hKu
  refine le_trans hmono ?_
  have h := famPar_demand_one (A := 19 / 5) (by norm_num)
  simp only [moveParR, JointComputeFactorChoice.unitCost,
    Finset.univ_unique, Finset.sum_singleton]
  norm_num at h ⊢
  rw [h]

theorem move_payout (r : ℝ) (hr : r ≤ 1 / 2) : PayoutCoversSaving (moveParR r) := by
  intro i
  fin_cases i <;> norm_num [focKappa, moveParR] <;> linarith

/-- **Witness with moving ownership.** Patience `1/4` and `1/2`,
retained rate `1/2`, starting stock zero. Both named gaps hold at
every date, so the loop conclusion holds. Retention covers the draw
and the funding at every date, so the retained stock never falls and
stays nonnegative forever. Exact settlement fails, the impatient
type's share falls every date and the patient type's share tends to
one. -/
theorem moving_witness :
    Regular (moveParR (1 / 2)) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      DatedPriceSlack (moveParR (1 / 2)) ∧
      StockSettlement (moveParR (1 / 2)) 0 canonicalInstitutionalState cutEveryDate ∧
      PayoutCoversSaving (moveParR (1 / 2)) ∧
      LoopConclusion (moveParR (1 / 2)) 0 canonicalInstitutionalState cutEveryDate ∧
      (∀ t, retainedStock (moveParR (1 / 2)) 0 (econPath (moveParR (1 / 2)))
          (fundingPath canonicalInstitutionalState cutEveryDate) t
        ≤ retainedStock (moveParR (1 / 2)) 0 (econPath (moveParR (1 / 2)))
          (fundingPath canonicalInstitutionalState cutEveryDate) (t + 1)) ∧
      ¬ SettlementMatchesInvestment (moveParR (1 / 2)) ∧
      (∀ t, (econPath (moveParR (1 / 2)) (t + 1)).x 0 < (econPath (moveParR (1 / 2)) t).x 0) ∧
      Tendsto (fun t => (econPath (moveParR (1 / 2)) t).x 1) atTop (𝓝 1) := by
  have hP := movePar_regular (1 / 2)
  have hne : (moveParR (1 / 2)).β 0 ≠ (moveParR (1 / 2)).β 1 := by norm_num [moveParR]
  have hflow : ∀ t, draw (moveParR (1 / 2)) (econPath (moveParR (1 / 2)) t)
      + fundingPath canonicalInstitutionalState cutEveryDate t
      ≤ (econPath (moveParR (1 / 2)) t).retained := by
    intro t
    obtain ⟨h1, h2, h3⟩ := move_flows (1 / 2) t
    obtain ⟨hKl, -, hx0, hx0u⟩ := move_bounds (1 / 2) t
    unfold draw
    rw [h1, h2, h3, fundingPath_cut]
    nlinarith
  have hSettle : RetainedSettlement (moveParR (1 / 2)) canonicalInstitutionalState
      cutEveryDate := fun t => ⟨move_saving_le _ t, by
    have := hflow t
    unfold draw fundingPath at this
    linarith⟩
  have hStock := stockSettlement_of_flow (R0 := 0) le_rfl hSettle
  have hPay := move_payout (1 / 2) le_rfl
  refine ⟨hP, canonical_institutional_viability, move_priceSlack _, hStock, hPay,
    endogenous_loop_closes_PARTIAL _ hP 0 _ canonical_institutional_viability
      _ (move_priceSlack _) hStock, fun t => ?_,
    settlement_forces_equal_patience_NEGATIVE _ hP hne, fun t => ?_, ?_⟩
  · have := hflow t
    show _ ≤ _ + _ - _ - _
    linarith
  · obtain ⟨hx0, hx1, -, hr, -, -⟩ := move_spec (1 / 2) t
    obtain ⟨hx0', hx1', hs', hr', -, -⟩ := move_spec (1 / 2) (t + 1)
    show (pairPath (moveParR (1 / 2)) (t + 1)).2 0 < (pairPath (moveParR (1 / 2)) t).2 0
    have hs : (pairPath (moveParR (1 / 2)) t).2 0 + (pairPath (moveParR (1 / 2)) t).2 1 = 1 :=
      (move_spec (1 / 2) t).2.2.1
    have hu : (0 : ℝ) < (9 / 10) ^ t := by positivity
    rw [pow_succ] at hr'
    by_contra hge
    push Not at hge
    nlinarith [mul_pos hu hx1, mul_pos hu hx1']
  · have hlaw := (ownership_law_econ (moveParR (1 / 2)) hP).2 1 (fun j hj => by
      fin_cases j
      · norm_num [moveParR]
      · exact absurd rfl hj)
    exact hlaw.1

/-- **NEGATIVE: the stock runs dry.** The same economy with retained
rate `1/10` and starting stock `10000`. Price clears, new saving never
exceeds investment and payouts cover saving, but retention falls short
of the draw plus the funding by at least `800` every date, so the
stock is at most `10000 - 800 t` and is negative by date `13`. The
settlement gap and the loop conclusion fail. -/
theorem stock_runs_dry_NEGATIVE :
    Regular (moveParR (1 / 10)) ∧
      InstitutionalViability canonicalInstitutionalState ∧
      DatedPriceSlack (moveParR (1 / 10)) ∧
      PayoutCoversSaving (moveParR (1 / 10)) ∧
      (∀ t, settledSaving (econPath (moveParR (1 / 10)) t)
        ≤ investment (moveParR (1 / 10)) (econPath (moveParR (1 / 10)) t)) ∧
      (∀ t : ℕ, retainedStock (moveParR (1 / 10)) 10000 (econPath (moveParR (1 / 10)))
          (fundingPath canonicalInstitutionalState cutEveryDate) t ≤ 10000 - 800 * t) ∧
      retainedStock (moveParR (1 / 10)) 10000 (econPath (moveParR (1 / 10)))
          (fundingPath canonicalInstitutionalState cutEveryDate) 13 < 0 ∧
      ¬ StockSettlement (moveParR (1 / 10)) 10000 canonicalInstitutionalState cutEveryDate ∧
      ¬ LoopConclusion (moveParR (1 / 10)) 10000 canonicalInstitutionalState
        cutEveryDate := by
  have hP := movePar_regular (1 / 10)
  have hdef : ∀ t, (econPath (moveParR (1 / 10)) t).retained + 800
      ≤ draw (moveParR (1 / 10)) (econPath (moveParR (1 / 10)) t)
        + fundingPath canonicalInstitutionalState cutEveryDate t := by
    intro t
    obtain ⟨h1, h2, h3⟩ := move_flows (1 / 10) t
    obtain ⟨hKl, -, hx0, hx0u⟩ := move_bounds (1 / 10) t
    unfold draw
    rw [h1, h2, h3, fundingPath_cut]
    nlinarith
  have hbound : ∀ t : ℕ, retainedStock (moveParR (1 / 10)) 10000
      (econPath (moveParR (1 / 10))) (fundingPath canonicalInstitutionalState cutEveryDate) t
        ≤ 10000 - 800 * t := by
    intro t
    induction t with
    | zero => norm_num [retainedStock]
    | succ t ih =>
      have := hdef t
      show _ + _ - _ - _ ≤ _
      push_cast
      linarith
  have h13 : retainedStock (moveParR (1 / 10)) 10000 (econPath (moveParR (1 / 10)))
      (fundingPath canonicalInstitutionalState cutEveryDate) 13 < 0 := by
    have := hbound 13
    norm_num at this
    linarith
  have hnot : ¬ StockSettlement (moveParR (1 / 10)) 10000 canonicalInstitutionalState
      cutEveryDate := fun h => absurd (h.2 13) (not_le.mpr h13)
  exact ⟨hP, canonical_institutional_viability, move_priceSlack _,
    move_payout _ (by norm_num), move_saving_le _,
    hbound, h13, hnot, fun h => hnot (stockSettlement_of_conclusion hP h)⟩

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
#print axioms EndogenousLoopClosure.stockSettlement_of_flow
#print axioms EndogenousLoopClosure.goodsBalance_of_legs
#print axioms EndogenousLoopClosure.endogenous_loop_closes_PARTIAL
#print axioms EndogenousLoopClosure.loop_closes_flow_form
#print axioms EndogenousLoopClosure.ownerConsumption_path
#print axioms EndogenousLoopClosure.loop_econ_unique
#print axioms EndogenousLoopClosure.stockSettlement_of_conclusion
#print axioms EndogenousLoopClosure.priceSlack_of_conclusion
#print axioms EndogenousLoopClosure.balanced_witness
#print axioms EndogenousLoopClosure.loop_fails_without_price
#print axioms EndogenousLoopClosure.loop_fails_excess_saving
#print axioms EndogenousLoopClosure.loop_fails_retained_short
#print axioms EndogenousLoopClosure.settlement_forces_equal_patience_NEGATIVE
#print axioms EndogenousLoopClosure.moving_witness
#print axioms EndogenousLoopClosure.stock_runs_dry_NEGATIVE
