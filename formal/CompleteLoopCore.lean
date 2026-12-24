/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousLoopKappa

/-!
# The complete loop core (model change, PROVED)

**Status: PROVED.**

This file builds a second core beside the Stage 1771 core. The 1771
core, `EndogenousLoopClosure`, `EndogenousLoopGaps` and
`EndogenousLoopKappa` are unchanged and stay as the record, with their
NEGATIVEs. On this core all four remaining loop gaps close: household
optimality, the kappa level, fixed-capacity settlement and the joint
fixed point.

## Reversed modelling choices

Each reversal is named with why it blocked a complete core and the
NEGATIVE that records the old version.

1. **Saving rate `β/(1+β)` out of dividends (Stage 1786, 17 Dec).**
   Replaced by the pinned rate `κ*_i = (β_i g - (1 - δ))/(α A)`
   (`EndogenousLoopKappa.pinnedKappa`), the rate at which each owner's
   next holding is its log-optimal saving `β_i W_i`. Blocked: new saving
   never equals investment under unequal patience, so a settlement
   draw and a kappa clash remained. Old version:
   `EndogenousLoopKappa.adopted_kappa_not_pinned_NEGATIVE`,
   `adopted_kappa_underfunds`,
   `EndogenousLoopClosure.settlement_forces_equal_patience_NEGATIVE`.
2. **Existing claims valued at the dividend pool in the share update
   (Stage 1791 `successorShares`).** Replaced by book value
   `(1 - δ) K`. With rate `κ*` the stock-flow issuance is then exactly
   the optimal wealth step `saveStep β x` (`issuance_at_book_value`).
   Blocked: individual ownership was not the owners' optimal plan. Old
   version: `EndogenousLoopKappa.successor_optimal_iff_equal_patience`.
3. **The institution funded by a levy on owners' dividends (retained
   rate).** Replaced by a levy on the wage bill, set each date to the
   institution's maintenance funding (balanced budget, no idle stock).
   Blocked: a dividend levy lowers the owners' return, so the 1771
   capital law at the gross return is not the after-levy optimum.
   Old version: `dividend_levy_capital_law_NEGATIVE`.
4. **One institutional budget unit read as one unit of output (fixed
   amounts).** Replaced by: one budget unit is the share `u` of
   current output, so institutional costs scale with the economy. The
   Stage 1862 institution itself is unchanged. Blocked: with fixed
   capacity and a fixed positive funding floor, settlement forced the
   knife edge `β g = 1` under every retention policy. Old version:
   `EndogenousLoopKappa.knife_edge_forced_any_policy`,
   `loop_fails_without_indexed_funding`,
   `EndogenousLoopGaps.gaps_force_knife_edge`.

**Choices kept (not reversed).** Log utility and the reduced-form
output `A K`, from the 1771 core. Workers hold no claims and consume
their wage net of the levy; on this core that is their only feasible
plan, so it is optimal under that constraint. Letting workers save
turns the household problem into one over the whole future wage path,
a separate stage. Stage 1131's NEGATIVE (zero-capital workers stay at
zero) still describes this core.

## The core

Primitives: the 1771 record `P` and the budget-unit share `u`. Shares
follow the Stage 1181 step at patience, `x' = saveStep β x`
(`compX`, reusing `UnequalPatienceComputeGE.sharePath`), and capital
the 1771 law `K' = x̄β g K` (`compK`). Every other coordinate is read
off: dividends `x_i α A K`, wage `(1 - α) A K / L`, unit-cost price,
ballot `x`, saving rate `κ*`, levy equal to funding (`compState`).

## Results

- `loop_closes_complete` (**PROVED**): from regular primitives with
  patience below one, the price condition with fixed capacity
  (`PriceCapacity`), a viable institutional start and the levy bound
  `u f_t ≤ 1 - α` on the institutional events, one dated path
  satisfies every link: income, capital, ownership by optimal saving,
  ballot, pinned saving rate, levy equal to funding, institutions in
  K_I and the OWRV kernel; the dated price clears; new saving equals
  investment exactly; goods balance; workers' net consumption is
  nonnegative; every owner consumes `(1 - β_i) W_i`, attains the log
  saver's value and moves to next wealth `g β_i W_i`; the share update
  is stock-flow issuance at book value; and ownership concentrates on a
  uniquely most patient type (Stage 1181). No knife edge: every type
  may have `β g < 1`.
- `joint_fixed_point` (**PROVED, Gate D on this core**): the joint map,
  which recomputes every coordinate of every date from the previous
  date's state by the agents' optimal choices, the institution's
  maintenance rule and the levy rule, and anchors date zero at the
  primitives, has exactly one fixed point, and that fixed point
  satisfies the whole conclusion. No kernel selection, no supplied
  outcome field.

**Witness.** `complete_witness`: patience `1/4` and `1/2`, full
depreciation, fixed capacity one, the canonical institution drawing
400 budget units every date, `u = 1/1000`. Every type has `β g < 1`,
capital tends to zero, the institution's costs are positive at every
date, and the loop closes with saving equal to investment.

**NEGATIVEs (each drops one hypothesis of the headline and keeps the
others).**
- `complete_fails_without_levy_bound`: `u = 1`, so the levy exceeds
  the wage bill; workers' net consumption is negative and the loop
  fails.
- `complete_fails_without_capacity`: capacity `1/2`; the price fails
  at date zero and so does the loop.
- `free_map_not_unique_NEGATIVE`: drop the anchor of date zero at the
  primitives; the joint map then has two distinct fixed points.

**Status: PROVED** on this core, under the reversals above. On the
1771 core the results of `EndogenousLoopKappa` stand.
-/

namespace CompleteLoopCore

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  EndogenousLoopGaps EndogenousLoopKappa

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [Nonempty I]

/-! ## The path -/

/-- Shares on the complete core: the Stage 1181 step at patience. -/
noncomputable def compX (P : CanonicalPrimitives I κ J) : ℕ → I → ℝ :=
  UnequalPatienceComputeGE.sharePath 0 1 P.β P.x0

/-- Capital on the complete core: the 1771 law `K' = x̄β g K`. -/
noncomputable def compK (P : CanonicalPrimitives I κ J) : ℕ → ℝ
  | 0 => P.K0
  | t + 1 => aggPatience P (compX P t) * growth P * compK P t

theorem compX_spec (P : CanonicalPrimitives I κ J) (hP : Regular P) :
    (∀ t i, 0 < compX P t i) ∧ (∀ t, (∑ i, compX P t i) = 1) ∧
      ∀ t, compX P (t + 1) = ConstrainedShares.saveStep P.β (compX P t) := by
  obtain ⟨hs, hpos, hstep⟩ := UnequalPatienceComputeGE.share_dynamics (γ := 0) (lam := 1)
    (β := P.β) (x0 := P.x0) le_rfl zero_le_one le_rfl hP.β_pos
    ⟨fun i => (hP.x0_pos i).le, hP.x0_sum⟩
  refine ⟨fun t i => hpos i (hP.x0_pos i) t, fun t => (hs t).2, fun t => funext fun i => ?_⟩
  unfold compX
  rw [hstep t i, VotedOwnership.issue_one 0 _ le_rfl]

theorem compK_pos (P : CanonicalPrimitives I κ J) (hP : Regular P) (t : ℕ) :
    0 < compK P t := by
  induction t with
  | zero => exact hP.K0_pos
  | succ t ih =>
    exact mul_pos (mul_pos (aggPatience_pos P hP.β_pos ((compX_spec P hP).1 t))
      (growth_pos hP)) ih

/-- With no growing type, capital never rises above its start. -/
theorem compK_le_K0 (P : CanonicalPrimitives I κ J) (hP : Regular P) (hN : NoGrowth P)
    (t : ℕ) : compK P t ≤ P.K0 := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    show aggPatience P (compX P t) * growth P * compK P t ≤ P.K0
    have hm : aggPatience P (compX P t) * growth P ≤ 1 := by
      rw [agg_growth_eq]
      exact wmean_le (fun i => ((compX_spec P hP).1 t i).le) ((compX_spec P hP).2.1 t) hN
    have hK := compK_pos P hP t
    have hm0 : 0 ≤ aggPatience P (compX P t) * growth P :=
      (mul_pos (aggPatience_pos P hP.β_pos ((compX_spec P hP).1 t)) (growth_pos hP)).le
    nlinarith

/-- **Real funding.** The institution's budget units are read as the
share `u` of current output. -/
noncomputable def realFunding (P : CanonicalPrimitives I κ J) (u K : ℝ)
    (s : InstitutionalState) : ℝ :=
  u * (P.A * K) * ((maintenanceAction s).funding : ℝ)

/-- **The complete state** at capital `K`, shares `x` and institutional
state `s`: the 1771 legs read off, with the pinned saving rate, the
levy equal to the real funding and no escrow. -/
noncomputable def compState (P : CanonicalPrimitives I κ J) (u K : ℝ) (x : I → ℝ)
    (s : InstitutionalState) : JointState I κ J :=
  { stateOf P (K, x) with
    kappa := pinnedKappa P
    retained := realFunding P u K s
    esc := fun _ => 0 }

/-- **The complete loop path.** -/
noncomputable def compPath (P : CanonicalPrimitives I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (t : ℕ) : LoopState I κ J :=
  ⟨compState P u (compK P t) (compX P t) (instPath x0 d t), instPath x0 d t⟩

/-! ## The conclusion -/

/-- Owner `i`'s consumption: the unsaved part of its dividend. -/
def ownerCons (z : JointState I κ J) (i : I) : ℝ := (1 - z.kappa i) * z.m i

/-- Workers' consumption: the wage bill less the levy. -/
def workerNet (P : CanonicalPrimitives I κ J) (z : JointState I κ J) : ℝ :=
  z.w * P.Lbar - z.retained

/-- **The links of the complete loop** between one date and the next. -/
structure CompleteLinks (P : CanonicalPrimitives I κ J) (u : ℝ) (dt : Disturbance)
    (v v' : LoopState I κ J) : Prop where
  income : ∀ i, v.econ.m i = v.econ.x i * dividendPool P v.econ.K
  wage : v.econ.w = (1 - P.α) * (P.A * v.econ.K) / P.Lbar
  price : ∀ k, v.econ.p k = JointComputeFactorChoice.unitCost P.q P.a
  share : v.econ.s = sOf P v.econ.K v.econ.x
  capital : v'.econ.K = (1 - P.δ) * v.econ.K + investment P v.econ
  ownership : v'.econ.x = ConstrainedShares.saveStep P.β v.econ.x
  governance : v.econ.ballot = v.econ.x
  kappa : v.econ.kappa = pinnedKappa P
  levy : v.econ.retained = realFunding P u v.econ.K v.inst
  institutions : v'.inst = successorState v.inst (maintenanceAction v.inst) dt

/-- **Everything the complete loop delivers on one path.** -/
def CompleteProperties (P : CanonicalPrimitives I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (path : ℕ → LoopState I κ J) : Prop :=
  (path 0).econ.K = P.K0 ∧ (path 0).econ.x = P.x0 ∧ (path 0).inst = x0 ∧
  (∀ t, CompleteLinks P u (d t) (path t) (path (t + 1))) ∧
  (∀ t, InstitutionalViability (path t).inst ∧
    (path t).inst ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
  (∀ t, DatedPriceClears P (path t).econ) ∧
  (∀ t, settledSaving (path t).econ = investment P (path t).econ) ∧
  (∀ t, (∑ i, ownerCons (path t).econ i) + workerNet P (path t).econ
      + investment P (path t).econ + (path t).econ.retained = P.A * (path t).econ.K) ∧
  (∀ t, 0 ≤ workerNet P (path t).econ) ∧
  (∀ t i, ownerCons (path t).econ i = (1 - P.β i) * ownerWealth P (path t).econ i) ∧
  (∀ t i, Real.log ((1 - P.β i) * ownerWealth P (path t).econ i)
      + P.β i * BellmanContraction.saverValue (P.β i) (growth P)
          (growth P * (P.β i * ownerWealth P (path t).econ i))
    = BellmanContraction.saverValue (P.β i) (growth P) (ownerWealth P (path t).econ i)) ∧
  (∀ t i c, 0 < c → c < ownerWealth P (path t).econ i →
    Real.log c + P.β i * BellmanContraction.saverValue (P.β i) (growth P)
        (growth P * (ownerWealth P (path t).econ i - c))
      ≤ BellmanContraction.saverValue (P.β i) (growth P) (ownerWealth P (path t).econ i)) ∧
  (∀ t i, ownerWealth P (path (t + 1)).econ i
    = growth P * (P.β i * ownerWealth P (path t).econ i)) ∧
  (∀ t, (path (t + 1)).econ.x = CanonicalJointTuple.postIssuanceShares
    ((1 - P.δ) * (path t).econ.K) 1
    (fun i => (path t).econ.kappa i * (path t).econ.m i) (path t).econ.x) ∧
  (∀ i, (∀ j, j ≠ i → P.β j < P.β i) →
    Tendsto (fun t => (path t).econ.x i) atTop (𝓝 1) ∧
    ∀ j, j ≠ i → Tendsto (fun t => (path t).econ.x j) atTop (𝓝 0))

/-- **Everything the complete loop delivers on one path except the
compute price.** These conclusions need no capacity assumption. -/
def CompleteQuantities (P : CanonicalPrimitives I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (path : ℕ → LoopState I κ J) : Prop :=
  (path 0).econ.K = P.K0 ∧ (path 0).econ.x = P.x0 ∧ (path 0).inst = x0 ∧
  (∀ t, CompleteLinks P u (d t) (path t) (path (t + 1))) ∧
  (∀ t, InstitutionalViability (path t).inst ∧
    (path t).inst ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
  (∀ t, settledSaving (path t).econ = investment P (path t).econ) ∧
  (∀ t, (∑ i, ownerCons (path t).econ i) + workerNet P (path t).econ
      + investment P (path t).econ + (path t).econ.retained = P.A * (path t).econ.K) ∧
  (∀ t, 0 ≤ workerNet P (path t).econ) ∧
  (∀ t i, ownerCons (path t).econ i = (1 - P.β i) * ownerWealth P (path t).econ i) ∧
  (∀ t i, Real.log ((1 - P.β i) * ownerWealth P (path t).econ i)
      + P.β i * BellmanContraction.saverValue (P.β i) (growth P)
          (growth P * (P.β i * ownerWealth P (path t).econ i))
    = BellmanContraction.saverValue (P.β i) (growth P) (ownerWealth P (path t).econ i)) ∧
  (∀ t i c, 0 < c → c < ownerWealth P (path t).econ i →
    Real.log c + P.β i * BellmanContraction.saverValue (P.β i) (growth P)
        (growth P * (ownerWealth P (path t).econ i - c))
      ≤ BellmanContraction.saverValue (P.β i) (growth P) (ownerWealth P (path t).econ i)) ∧
  (∀ t i, ownerWealth P (path (t + 1)).econ i
    = growth P * (P.β i * ownerWealth P (path t).econ i)) ∧
  (∀ t, (path (t + 1)).econ.x = CanonicalJointTuple.postIssuanceShares
    ((1 - P.δ) * (path t).econ.K) 1
    (fun i => (path t).econ.kappa i * (path t).econ.m i) (path t).econ.x) ∧
  (∀ i, (∀ j, j ≠ i → P.β j < P.β i) →
    Tendsto (fun t => (path t).econ.x i) atTop (𝓝 1) ∧
    ∀ j, j ≠ i → Tendsto (fun t => (path t).econ.x j) atTop (𝓝 0))

/-- The complete loop closes: some path has every property. -/
def CompleteConclusion (P : CanonicalPrimitives I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) : Prop :=
  ∃ path, CompleteProperties P u x0 d path

/-! ## Algebra at one state -/

omit [Nonempty I] in
theorem pinned_mul (P : CanonicalPrimitives I κ J) (hP : Regular P) (i : I) :
    P.α * P.A * pinnedKappa P i = P.β i * growth P - (1 - P.δ) := by
  have hαA : 0 < P.α * P.A := mul_pos hP.α_pos hP.A_pos
  unfold pinnedKappa
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hαA.ne']

omit [Nonempty I] in
/-- Next capital by the 1771 law equals the capital link. -/
theorem capital_link (P : CanonicalPrimitives I κ J) (hP : Regular P) {K : ℝ} (hK : 0 < K)
    (x : I → ℝ) :
    aggPatience P x * growth P * K = (1 - P.δ) * K + sOf P K x * (P.A * K) := by
  rw [sOf_mul_output P hP.A_pos hK]
  unfold growth
  ring

/-- **Issuance at book value.** With saving rate `κ*` and existing
claims valued at `(1 - δ) K`, the stock-flow share update is the
optimal wealth step. -/
theorem issuance_at_book_value (P : CanonicalPrimitives I κ J) (hP : Regular P) {K : ℝ}
    (hK : 0 < K) {x : I → ℝ} (hx : ∀ i, 0 < x i) (hxsum : (∑ i, x i) = 1) :
    CanonicalJointTuple.postIssuanceShares ((1 - P.δ) * K) 1
      (fun i => pinnedKappa P i * (x i * dividendPool P K)) x
      = ConstrainedShares.saveStep P.β x := by
  have hβx : 0 < ∑ j, P.β j * x j :=
    Finset.sum_pos (fun j _ => mul_pos (hP.β_pos j) (hx j)) Finset.univ_nonempty
  have hg := growth_pos hP
  have ha : ∀ i, pinnedKappa P i * (x i * dividendPool P K)
      = x i * (P.β i * growth P - (1 - P.δ)) * K := by
    intro i
    have := pinned_mul P hP i
    unfold dividendPool
    linear_combination (x i * K) * this
  have hsum : (∑ j, pinnedKappa P j * (x j * dividendPool P K))
      = (∑ j, P.β j * x j) * growth P * K - (1 - P.δ) * K := by
    rw [Finset.sum_congr rfl (fun j _ => ha j)]
    have e : ∀ j, x j * (P.β j * growth P - (1 - P.δ)) * K
        = growth P * K * (P.β j * x j) - (1 - P.δ) * K * x j := fun j => by ring
    rw [Finset.sum_congr rfl (fun j _ => e j), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hxsum]
    ring
  funext i
  unfold CanonicalJointTuple.postIssuanceShares ConstrainedShares.saveStep
  dsimp only
  rw [hsum, ha i]
  have hden : (1 - P.δ) * K + ((∑ j, P.β j * x j) * growth P * K - (1 - P.δ) * K)
      = (∑ j, P.β j * x j) * growth P * K := by ring
  have hpos : 0 < (∑ j, P.β j * x j) * growth P * K := by positivity
  rw [show (1 - P.δ) * K * x i + 1 * (x i * (P.β i * growth P - (1 - P.δ)) * K)
      + (1 - 1) * ((∑ j, P.β j * x j) * growth P * K - (1 - P.δ) * K)
        / (Fintype.card I : ℝ)
      = P.β i * x i * (growth P * K) by ring]
  rw [hden, div_eq_div_iff hpos.ne' hβx.ne']
  ring

/-! ## The headline -/

/-- **The complete loop's quantities close with no capacity assumption
(PROVED).** Every conclusion of `loop_closes_complete` except the
compute price holds for any regular economy. -/
theorem loop_closes_quantities (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hβ1 : ∀ i, P.β i < 1) (u : ℝ) (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :
    CompleteQuantities P u x0 d (compPath P u x0 d) := by
  obtain ⟨hxpos, hxsum, hxstep⟩ := compX_spec P hP
  have hKpos := compK_pos P hP
  have hg := growth_pos hP
  have hαA : 0 < P.α * P.A := mul_pos hP.α_pos hP.A_pos
  -- owner consumption and wealth at each date
  have hcons : ∀ t i, ownerCons (compPath P u x0 d t).econ i
      = (1 - P.β i) * ownerWealth P (compPath P u x0 d t).econ i := by
    intro t i
    show (1 - pinnedKappa P i) * (compX P t i * dividendPool P (compK P t))
      = (1 - P.β i) * (compX P t i * growth P * compK P t)
    have := pinned_mul P hP i
    unfold dividendPool
    unfold growth at this ⊢
    linear_combination (-(compX P t i * compK P t)) * this
  have hW : ∀ t i, ownerWealth P (compPath P u x0 d t).econ i
      = compX P t i * growth P * compK P t := fun t i => rfl
  have hWpos : ∀ t i, 0 < ownerWealth P (compPath P u x0 d t).econ i := fun t i => by
    rw [hW]; exact mul_pos (mul_pos (hxpos t i) hg) (hKpos t)
  have hsettle : ∀ t, settledSaving (compPath P u x0 d t).econ
      = investment P (compPath P u x0 d t).econ := by
    intro t
    exact (settlement_exact_iff_pinned P hP (pinnedKappa P)).mpr rfl (compK P t) (compX P t)
      (hKpos t) (hxpos t) (hxsum t)
  refine ⟨rfl, rfl, rfl, fun t => ?_, fun t => ?_, hsettle, fun t => ?_,
    fun t => ?_, hcons, fun t i => ?_, fun t i c hc hcW => ?_, fun t i => ?_, fun t => ?_,
    fun i hmax => ?_⟩
  · -- links
    refine ⟨fun i => rfl, rfl, fun k => rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · show compK P (t + 1) = (1 - P.δ) * compK P t + sOf P (compK P t) (compX P t)
        * (P.A * compK P t)
      exact capital_link P hP (hKpos t) _
    · exact hxstep t
  · exact ⟨instPath_viable x0 hx0 d t, viable_subset_kernel (instPath_viable x0 hx0 d t)⟩
  · -- goods balance
    have hs := hsettle t
    unfold settledSaving at hs
    unfold workerNet
    rw [← hs]
    show (∑ i, (1 - pinnedKappa P i) * (compX P t i * dividendPool P (compK P t)))
      + ((1 - P.α) * (P.A * compK P t) / P.Lbar * P.Lbar - realFunding P u (compK P t)
        (instPath x0 d t))
      + (∑ i, pinnedKappa P i * (compX P t i * dividendPool P (compK P t)))
      + realFunding P u (compK P t) (instPath x0 d t) = P.A * compK P t
    rw [div_mul_cancel₀ _ hP.Lbar_pos.ne']
    have e : (∑ i, (1 - pinnedKappa P i) * (compX P t i * dividendPool P (compK P t)))
        + (∑ i, pinnedKappa P i * (compX P t i * dividendPool P (compK P t)))
        = dividendPool P (compK P t) := by
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl (fun i _ => by ring :
        ∀ i ∈ Finset.univ, (1 - pinnedKappa P i) * (compX P t i * dividendPool P (compK P t))
          + pinnedKappa P i * (compX P t i * dividendPool P (compK P t))
          = dividendPool P (compK P t) * compX P t i)]
      rw [← Finset.mul_sum, hxsum t, mul_one]
    unfold dividendPool at e ⊢
    linarith
  · -- workers
    unfold workerNet
    show 0 ≤ (1 - P.α) * (P.A * compK P t) / P.Lbar * P.Lbar
      - u * (P.A * compK P t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ)
    rw [div_mul_cancel₀ _ hP.Lbar_pos.ne']
    have hAK : 0 < P.A * compK P t := mul_pos hP.A_pos (hKpos t)
    have := hLevy t
    nlinarith
  · exact BellmanContraction.saver_bellman_eq _ _ _ (hP.β_pos i) (hβ1 i) hg (hWpos t i)
  · exact BellmanContraction.saver_bellman_le _ _ _ _ (hP.β_pos i) (hβ1 i) hg hc hcW
  · -- next wealth
    rw [hW, hW]
    show compX P (t + 1) i * growth P * (aggPatience P (compX P t) * growth P * compK P t) = _
    rw [hxstep t]
    unfold ConstrainedShares.saveStep aggPatience
    have hβx : 0 < ∑ j, P.β j * compX P t j :=
      Finset.sum_pos (fun j _ => mul_pos (hP.β_pos j) (hxpos t j)) Finset.univ_nonempty
    have e : (∑ j, compX P t j * P.β j) = ∑ j, P.β j * compX P t j :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [e]
    field_simp
  · -- issuance at book value
    show compX P (t + 1) = CanonicalJointTuple.postIssuanceShares ((1 - P.δ) * compK P t) 1
      (fun i => pinnedKappa P i * (compX P t i * dividendPool P (compK P t))) (compX P t)
    rw [hxstep t]
    exact (issuance_at_book_value P hP (hKpos t) (hxpos t) (hxsum t)).symm
  · -- ownership law (Stage 1181)
    have hsimp : VotedOwnership.Simplex P.x0 := ⟨fun i => (hP.x0_pos i).le, hP.x0_sum⟩
    obtain ⟨-, hvan, hone⟩ := UnequalPatienceComputeGE.patient_concentration
      (γ := 0) (β := P.β) (x0 := P.x0) (i := i) le_rfl hP.β_pos hsimp (hP.x0_pos i) hmax
    exact ⟨hone, hvan⟩

/-- Under `PriceCapacity`, the complete core's compute price clears at
unit cost at every date. -/
theorem compPath_price (P : CanonicalPrimitives I κ J) (hP : Regular P) (u : ℝ)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) (hCap : PriceCapacity P) (t : ℕ) :
    DatedPriceClears P (compPath P u x0 d t).econ := by
  have hKpos := compK_pos P hP
  have hfit : FirmOptimalComputeDemand.Cstar P.A P.α P.γ (compK P t) P.Lbar
      (JointComputeFactorChoice.unitCost P.q P.a) ≤ ∑ j, P.cap j := by
    refine le_trans (cstar_mono_K hP.A_pos.le hP.α_pos.le hP.γ_pos.le hP.γ_lt_one
      hP.Lbar_pos.le hP.unitCost_pos (hKpos t).le (compK_le_K0 P hP hCap.1 t)) hCap.2
  obtain ⟨w, r, C, cons, invG, Mh, alloc, h⟩ := (unitCost_clears_iff P hP (hKpos t)).mpr hfit
  exact ⟨w, r, _, C, cons, invG, Mh, alloc, h, fun k => rfl⟩

/-- **The complete loop closes (PROVED).** -/
theorem loop_closes_complete (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hβ1 : ∀ i, P.β i < 1) (u : ℝ) (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance) (hCap : PriceCapacity P)
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :
    CompleteProperties P u x0 d (compPath P u x0 d) := by
  obtain ⟨h1, h2, h3, h4, h5, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    loop_closes_quantities P hP hβ1 u x0 hx0 d hLevy
  exact ⟨h1, h2, h3, h4, h5, compPath_price P hP u x0 d hCap, h7, h8, h9, h10, h11, h12, h13,
    h14, h15⟩

/-- The headline in existential form. -/
theorem complete_conclusion (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hβ1 : ∀ i, P.β i < 1) (u : ℝ) (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance) (hCap : PriceCapacity P)
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :
    CompleteConclusion P u x0 d :=
  ⟨_, loop_closes_complete P hP hβ1 u x0 hx0 d hCap hLevy⟩

/-! ## The joint fixed point (Gate D on this core) -/

/-- One date of the joint map: the institution applies its maintenance
action against the date's disturbance; owners save `β` of wealth, so
capital moves by the 1771 law and shares by the optimal step; every
other coordinate, the levy included, is read off. -/
noncomputable def nextLoop (P : CanonicalPrimitives I κ J) (u : ℝ) (dt : Disturbance)
    (v : LoopState I κ J) : LoopState I κ J :=
  ⟨compState P u (aggPatience P v.econ.x * growth P * v.econ.K)
      (ConstrainedShares.saveStep P.β v.econ.x)
      (successorState v.inst (maintenanceAction v.inst) dt),
    successorState v.inst (maintenanceAction v.inst) dt⟩

/-- **The joint map.** Date zero is the primitive endowment; each later
date is recomputed from the previous date of the candidate path. -/
noncomputable def jointMap (P : CanonicalPrimitives I κ J) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (path : ℕ → LoopState I κ J) : ℕ → LoopState I κ J
  | 0 => ⟨compState P u P.K0 P.x0 x0, x0⟩
  | t + 1 => nextLoop P u (d t) (path t)

theorem compPath_fixed (P : CanonicalPrimitives I κ J) (hP : Regular P) (u : ℝ)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) :
    jointMap P u x0 d (compPath P u x0 d) = compPath P u x0 d := by
  funext t
  cases t with
  | zero => rfl
  | succ t =>
    show nextLoop P u (d t) (compPath P u x0 d t) = compPath P u x0 d (t + 1)
    unfold nextLoop compPath
    rw [(compX_spec P hP).2.2 t]
    rfl

/-- **Gate D on the complete core (PROVED).** The joint map has exactly
one fixed point, and it satisfies the whole complete conclusion. -/
theorem joint_fixed_point (P : CanonicalPrimitives I κ J) (hP : Regular P)
    (hβ1 : ∀ i, P.β i < 1) (u : ℝ) (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance) (hCap : PriceCapacity P)
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α) :
    (∃! path, jointMap P u x0 d path = path) ∧
      ∀ path, jointMap P u x0 d path = path → CompleteProperties P u x0 d path := by
  have huniq : ∀ path, jointMap P u x0 d path = path → path = compPath P u x0 d := by
    intro path hfix
    funext t
    induction t with
    | zero => rw [← hfix]; rfl
    | succ t ih =>
      rw [← hfix, ← compPath_fixed P hP u x0 d]
      show nextLoop P u (d t) (path t) = nextLoop P u (d t) (compPath P u x0 d t)
      rw [ih]
  refine ⟨⟨compPath P u x0 d, compPath_fixed P hP u x0 d, huniq⟩, fun path hfix => ?_⟩
  rw [huniq path hfix]
  exact loop_closes_complete P hP hβ1 u x0 hx0 d hCap hLevy

/-- The joint map without the anchor at the primitives: date zero is
left as the candidate path has it. -/
noncomputable def freeMap (P : CanonicalPrimitives I κ J) (u : ℝ) (d : ℕ → Disturbance)
    (path : ℕ → LoopState I κ J) : ℕ → LoopState I κ J
  | 0 => path 0
  | t + 1 => nextLoop P u (d t) (path t)

/-- The forward path of the joint step from any start. -/
noncomputable def pathFrom (P : CanonicalPrimitives I κ J) (u : ℝ) (d : ℕ → Disturbance)
    (v0 : LoopState I κ J) : ℕ → LoopState I κ J
  | 0 => v0
  | t + 1 => nextLoop P u (d t) (pathFrom P u d v0 t)

omit [Nonempty I] in
theorem pathFrom_fixed (P : CanonicalPrimitives I κ J) (u : ℝ) (d : ℕ → Disturbance)
    (v0 : LoopState I κ J) : freeMap P u d (pathFrom P u d v0) = pathFrom P u d v0 := by
  funext t
  cases t <;> rfl

omit [Nonempty I] in
/-- **NEGATIVE (drops the anchor at the primitives).** Without date
zero pinned to the primitive endowment, the joint map has two distinct
fixed points, so uniqueness fails. -/
theorem free_map_not_unique_NEGATIVE (P : CanonicalPrimitives I κ J) (u : ℝ)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) :
    ¬ ∃! path, freeMap P u d path = path := by
  rintro ⟨p, -, huniq⟩
  set v0 : LoopState I κ J := ⟨compState P u P.K0 P.x0 x0, x0⟩
  set v1 : LoopState I κ J := ⟨compState P u (P.K0 + 1) P.x0 x0, x0⟩
  have h0 := huniq _ (pathFrom_fixed P u d v0)
  have h1 := huniq _ (pathFrom_fixed P u d v1)
  have h01 : pathFrom P u d v0 0 = pathFrom P u d v1 0 := by rw [h0, h1]
  have hK : (pathFrom P u d v0 0).econ.K = (pathFrom P u d v1 0).econ.K := by rw [h01]
  change P.K0 = P.K0 + 1 at hK
  linarith

/-! ## The old dividend levy -/

omit [Nonempty I] in
/-- **NEGATIVE for reversed choice 3.** A levy at rate `τ > 0` on
dividends lowers the owners' return to `1 - δ + (1 - τ) α A`, and the
after-levy optimum `x̄β (1 - δ + (1 - τ) α A) K` lies strictly below
the 1771 capital law `x̄β g K`. So with a dividend levy the 1771 capital
law is not the owners' optimal saving. -/
theorem dividend_levy_capital_law_NEGATIVE (P : CanonicalPrimitives I κ J) (hP : Regular P)
    {τ : ℝ} (hτ : 0 < τ) {K : ℝ} (hK : 0 < K) {x : I → ℝ} (hx : ∀ i, 0 < x i)
    [Nonempty I] :
    aggPatience P x * (1 - P.δ + (1 - τ) * (P.α * P.A)) * K
      < aggPatience P x * growth P * K := by
  have hagg := aggPatience_pos P hP.β_pos hx
  have hαA : 0 < P.α * P.A := mul_pos hP.α_pos hP.A_pos
  unfold growth
  have : 1 - P.δ + (1 - τ) * (P.α * P.A) < 1 - P.δ + P.α * P.A := by nlinarith
  have h2 := mul_lt_mul_of_pos_left this hagg
  nlinarith

/-! ## Witness and NEGATIVEs -/

/-- Capital on the complete core is at most `K0 ρ^t` when every type has
`β g ≤ ρ`. -/
theorem compK_le_geometric (P : CanonicalPrimitives I κ J) (hP : Regular P) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ∀ i, P.β i * growth P ≤ ρ) (t : ℕ) : compK P t ≤ P.K0 * ρ ^ t := by
  induction t with
  | zero => simp [compK]
  | succ t ih =>
    show aggPatience P (compX P t) * growth P * compK P t ≤ _
    have hm : aggPatience P (compX P t) * growth P ≤ ρ := by
      rw [agg_growth_eq]
      exact wmean_le (fun i => ((compX_spec P hP).1 t i).le) ((compX_spec P hP).2.1 t) hρ
    rw [pow_succ]
    calc aggPatience P (compX P t) * growth P * compK P t ≤ ρ * (P.K0 * ρ ^ t) :=
          mul_le_mul hm ih (compK_pos P hP t).le hρ0
      _ = P.K0 * (ρ ^ t * ρ) := by ring

theorem shrink_levy (t : ℕ) :
    (1 / 1000 : ℝ) * ((maintenanceAction (instPath canonicalInstitutionalState
      (fun _ => Disturbance.none) t)).funding : ℝ) ≤ 1 - shrinkPar.α := by
  have h : ((maintenanceAction (instPath canonicalInstitutionalState
      (fun _ => Disturbance.none) t)).funding : ℝ) = 400 := by
    have := fundingPath_none canonicalInstitutionalState t
    unfold fundingPath at this
    rw [this]
    norm_num [canonicalInstitutionalState, adminCost]
  rw [h]
  norm_num [shrinkPar]

theorem shrink_patience_lt_one : ∀ i, shrinkPar.β i < 1 := by
  intro i; fin_cases i <;> norm_num [shrinkPar]

/-- **Witness.** Patience `1/4` and `1/2`, full depreciation, fixed
capacity one, the canonical institution drawing 400 budget units at
every date, budget unit `1/1000` of output. Every type has `β g < 1`,
capital is at most `10000 (1/2)^t`, the joint map has exactly one fixed
point, and the complete loop closes on it with saving equal to
investment and the patient type's share tending to one. -/
theorem complete_witness :
    (∀ i, shrinkPar.β i * growth shrinkPar < 1) ∧
    (∀ t, fundingPath canonicalInstitutionalState (fun _ => Disturbance.none) t = 400) ∧
    (∀ t, compK shrinkPar t ≤ 10000 * (1 / 2) ^ t) ∧
    (∃! path, jointMap shrinkPar (1 / 1000) canonicalInstitutionalState
      (fun _ => Disturbance.none) path = path) ∧
    CompleteProperties shrinkPar (1 / 1000) canonicalInstitutionalState
      (fun _ => Disturbance.none)
      (compPath shrinkPar (1 / 1000) canonicalInstitutionalState (fun _ => Disturbance.none)) := by
  refine ⟨shrinkPar_shrinks, (loop_fails_without_indexed_funding).1, fun t => ?_,
    (joint_fixed_point shrinkPar shrinkPar_regular shrink_patience_lt_one _ _
      canonical_institutional_viability _ shrinkPar_priceCapacity shrink_levy).1,
    loop_closes_complete shrinkPar shrinkPar_regular shrink_patience_lt_one _ _
      canonical_institutional_viability _ shrinkPar_priceCapacity shrink_levy⟩
  have := compK_le_geometric shrinkPar shrinkPar_regular (ρ := 1 / 2) (by norm_num)
    (fun i => by rw [shrinkPar_growth]; fin_cases i <;> norm_num [shrinkPar]) t
  simpa [shrinkPar] using this

/-- **NEGATIVE (drops the levy bound, keeps every other hypothesis).**
With the budget unit at all of output (`u = 1`) the levy of 400 units
exceeds the wage bill, workers' net consumption is negative at date
zero, and no path has the complete properties. -/
theorem complete_fails_without_levy_bound :
    Regular shrinkPar ∧ (∀ i, shrinkPar.β i < 1) ∧ PriceCapacity shrinkPar ∧
    InstitutionalViability canonicalInstitutionalState ∧
    ¬ ∃ path, CompleteProperties shrinkPar 1 canonicalInstitutionalState
      (fun _ => Disturbance.none) path := by
  refine ⟨shrinkPar_regular, shrink_patience_lt_one, shrinkPar_priceCapacity,
    canonical_institutional_viability, ?_⟩
  rintro ⟨path, hK0, -, hinst0, hlink, -, -, -, -, hw, -⟩
  have hl := hlink 0
  have hnet := hw 0
  unfold workerNet at hnet
  rw [hl.wage, hl.levy, hinst0, hK0] at hnet
  unfold realFunding at hnet
  norm_num [shrinkPar, maintenanceAction, canonicalInstitutionalState, adminCost] at hnet

/-- The shrinking economy with capacity one half. -/
noncomputable def halfCapPar : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { shrinkPar with cap := fun _ => 1 / 2 }

theorem halfCapPar_regular : Regular halfCapPar where
  β_pos := shrinkPar_regular.β_pos
  A_pos := shrinkPar_regular.A_pos
  α_pos := shrinkPar_regular.α_pos
  α_lt_one := shrinkPar_regular.α_lt_one
  δ_le_one := shrinkPar_regular.δ_le_one
  K0_pos := shrinkPar_regular.K0_pos
  x0_pos := shrinkPar_regular.x0_pos
  x0_sum := shrinkPar_regular.x0_sum
  Lbar_pos := shrinkPar_regular.Lbar_pos
  γ_pos := shrinkPar_regular.γ_pos
  γ_lt_one := shrinkPar_regular.γ_lt_one
  unitCost_pos := shrinkPar_regular.unitCost_pos
  cap_nonneg := fun _ => by norm_num [halfCapPar]
  cap_pos := by norm_num [halfCapPar]

/-- **NEGATIVE (drops the price condition, keeps every other
hypothesis).** With capacity one half, demand at the start capital is
one unit, the dated price fails at date zero, and no path has the
complete properties. -/
theorem complete_fails_without_capacity :
    Regular halfCapPar ∧ (∀ i, halfCapPar.β i < 1) ∧
    InstitutionalViability canonicalInstitutionalState ∧
    (∀ t, (1 / 1000 : ℝ) * ((maintenanceAction (instPath canonicalInstitutionalState
      (fun _ => Disturbance.none) t)).funding : ℝ) ≤ 1 - halfCapPar.α) ∧
    ¬ ∃ path, CompleteProperties halfCapPar (1 / 1000) canonicalInstitutionalState
      (fun _ => Disturbance.none) path := by
  refine ⟨halfCapPar_regular, shrink_patience_lt_one, canonical_institutional_viability,
    shrink_levy, ?_⟩
  rintro ⟨path, hK0, -, -, hlink, -, hprice, -⟩
  obtain ⟨w, r, p, C, cons, invG, Mh, alloc, h, hp⟩ := hprice 0
  have hpe : p = JointComputeFactorChoice.unitCost halfCapPar.q halfCapPar.a := by
    rw [← hp 0, (hlink 0).price 0]
  subst hpe
  have hfit := (unitCost_clears_iff halfCapPar halfCapPar_regular
    (by rw [hK0]; exact halfCapPar_regular.K0_pos)).mp ⟨w, r, C, cons, invG, Mh, alloc, h⟩
  rw [hK0] at hfit
  have hd := famPar_demand_one (A := 2) (by norm_num)
  simp only [halfCapPar, shrinkPar, JointComputeFactorChoice.unitCost,
    Finset.univ_unique, Finset.sum_singleton] at hfit
  norm_num at hd hfit
  rw [hd] at hfit
  norm_num at hfit

end CompleteLoopCore

#print axioms CompleteLoopCore.compX_spec
#print axioms CompleteLoopCore.compK_pos
#print axioms CompleteLoopCore.compK_le_K0
#print axioms CompleteLoopCore.pinned_mul
#print axioms CompleteLoopCore.capital_link
#print axioms CompleteLoopCore.issuance_at_book_value
#print axioms CompleteLoopCore.loop_closes_quantities
#print axioms CompleteLoopCore.compPath_price
#print axioms CompleteLoopCore.loop_closes_complete
#print axioms CompleteLoopCore.complete_conclusion
#print axioms CompleteLoopCore.compPath_fixed
#print axioms CompleteLoopCore.joint_fixed_point
#print axioms CompleteLoopCore.pathFrom_fixed
#print axioms CompleteLoopCore.free_map_not_unique_NEGATIVE
#print axioms CompleteLoopCore.dividend_levy_capital_law_NEGATIVE
#print axioms CompleteLoopCore.compK_le_geometric
#print axioms CompleteLoopCore.shrink_levy
#print axioms CompleteLoopCore.shrink_patience_lt_one
#print axioms CompleteLoopCore.complete_witness
#print axioms CompleteLoopCore.complete_fails_without_levy_bound
#print axioms CompleteLoopCore.halfCapPar_regular
#print axioms CompleteLoopCore.complete_fails_without_capacity
