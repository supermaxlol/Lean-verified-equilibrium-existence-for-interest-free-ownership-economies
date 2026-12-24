/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopChain
import CompleteLoopCRRAInfinite

/-!
# The milestone chain with CRRA owners

**Status: PROVED.**

`CompleteLoopChain` puts every milestone link on one path with log owners.
This file puts them on one path with CRRA owners facing the changing
return of the production core, forever (`CompleteLoopCRRAInfinite`). The
institution, its evidence, recognition and financing run on the same
dates, under any disturbances that respect the levy bound; the levy is
escrowed in each owner's name by share.

- `crra_chain_closes` (**PROVED**): one path with, at every date:
  Events (the disturbance and the maintenance response), Evidence
  (`KEvidence`, renewal), Recognition (the gate specification, its
  interoperability with financing), Contracts (escrow by share summing to
  the levy), Financing (levy = share `u` of output times the funding),
  Production (factor payments as marginal products, compute clearing at
  unit cost), Household income (wages less the levy, nonnegative;
  owners' wealth), Saving (every owner's saving fraction is the
  infinite-horizon CRRA optimum), Ownership (shares move by saving
  fractions, positive, summing to one), Governance (the institution in
  K_I and in the OWRV kernel), Settlement (new capital equals the
  owners' saving; goods balance).
- `crra_chain_witness`: the capacity-64 production witness with
  curvature 2, under every disturbance path without cost surges.
- `crra_chain_cost_surge_NEGATIVE`: with a cost surge every date the levy
  bound fails for every levy rate `u > 0` (the funding doubles every
  date), so workers' net wage turns negative at some date.

**Limit.** Part of the levy goes to nobody. The maintenance action raises four times the administration cost, and one times that cost is used. The whole levy is counted as used up. The rest stays in the institution's budget until a budget cut removes it.

The later tree files close this leak: `CompleteLoopVoteTight` and `CompleteLoopVoteTreeJoin` name every
use of the levy. `CompleteLoopTreeRange` pays the compute rent to the owners of capital.
-/

namespace CompleteLoopChainCRRA

open Finset Set
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  EndogenousLoopKappa CompleteLoopCore CompleteLoopProduction CompleteLoopChain
  CompleteLoopCRRADated CRRAValueIteration CompleteLoopJoins CompleteLoopCRRAProduction
  CompleteLoopCRRAInfinite

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I]

/-- Owner `i`'s wealth at date `t`. -/
noncomputable def wealth (P : CanonicalPrimitives I κ J) (σ : I → ℝ) (L : ℕ → ℝ) (t : ℕ) (i : I) :
    ℝ := xL P σ L t i * res P (L t)

/-- The levy at date `t`. -/
noncomputable def levy (P : CanonicalPrimitives I κ J) (u : ℝ) (L : ℕ → ℝ)
    (x0 : InstitutionalState) (d : ℕ → Disturbance) (t : ℕ) : ℝ :=
  u * outY P (L t) * ((maintenanceAction (instPath x0 d t)).funding : ℝ)

/-- The milestone chain with CRRA owners at date `t` on the capital path `L`. -/
def CRRAChainAt (P : CanonicalPrimitives I κ J) (σ : I → ℝ) (u : ℝ) (x0 : InstitutionalState)
    (d : ℕ → Disturbance) (L : ℕ → ℝ) (t : ℕ) : Prop :=
      -- Events
      instPath x0 d (t + 1) = successorState (instPath x0 d t)
        (maintenanceAction (instPath x0 d t)) (d t) ∧
      -- Evidence
      (KEvidence (instPath x0 d t) ∧ (maintenanceAction (instPath x0 d t)).renewEvidence = true) ∧
      -- Recognition
      ((instPath x0 d t).spec = x0.spec ∧
        InteroperableUnder (instPath x0 d t).standard (instPath x0 d t).spec
          (instPath x0 d t).financingSpec) ∧
      -- Contracts: escrow by share, summing to the levy
      (∑ i, xL P σ L t i * levy P u L x0 d t = levy P u L x0 d t) ∧
      -- Financing
      (levy P u L x0 d t
        = u * outY P (L t) * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧
      -- Production: factor payments and compute at unit cost
      (ComputeAugmentedProduction.rentC P.A P.α P.γ (L t) P.Lbar (computeAt P (L t)) * L t
          = P.α * outY P (L t) ∧
        uc P * computeAt P (L t) = P.γ * outY P (L t) ∧
        (clearPC P (L t)).1 = uc P ∧ (clearPC P (L t)).2 = computeAt P (L t)) ∧
      -- Household income: wages less the levy
      (0 ≤ (1 - P.α - P.γ) * outY P (L t) - levy P u L x0 d t) ∧
      -- Saving: every owner's fraction is the infinite-horizon CRRA optimum
      (∀ i W, 0 < W →
        IsGreatest (obj (σ i) (P.β i) (RL P L (t + 1)) one1 one1
            (hom (σ i) (Acoef (σ i) (P.β i) (RL P L) (t + 1))) W '' Ioo 0 1)
          (hom (σ i) (Acoef (σ i) (P.β i) (RL P L) t) W) ∧
        obj (σ i) (P.β i) (RL P L (t + 1)) one1 one1
            (hom (σ i) (Acoef (σ i) (P.β i) (RL P L) (t + 1))) W (sL P σ L i t)
          = hom (σ i) (Acoef (σ i) (P.β i) (RL P L) t) W) ∧
      -- Ownership
      ((∀ i, 0 < xL P σ L t i) ∧ ∑ i, xL P σ L t i = 1) ∧
      -- Governance
      (InstitutionalViability (instPath x0 d t) ∧
        instPath x0 d t ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
      -- Settlement: new capital is the owners' saving; goods balance
      (L (t + 1) = ∑ i, sL P σ L i t * wealth P σ L t i ∧
        (∑ i, (1 - sL P σ L i t) * wealth P σ L t i) + L (t + 1)
          + ((1 - P.α - P.γ) * outY P (L t) - levy P u L x0 d t) + levy P u L x0 d t
          + uc P * computeAt P (L t) = (1 - P.δ) * L t + outY P (L t))

/-- **The milestone chain with CRRA owners (PROVED).** -/
theorem crra_chain_closes {P : CanonicalPrimitives I κ J} {σ : I → ℝ} {m M ρlo k : ℝ}
    (H : IHyp P σ m M ρlo k) (hD : DemandAtBand P M) (u : ℝ) (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (d : ℕ → Disturbance)
    (hLevy : ∀ t, u * ((maintenanceAction (instPath x0 d t)).funding : ℝ) ≤ 1 - P.α - P.γ) :
    ∃ L : ℕ → ℝ, IsInfEq P σ m M L ∧ ∀ t,
      CRRAChainAt P σ u x0 d L t := by
  obtain ⟨L, hL, hx, hopt, -⟩ := crra_infinite_equilibrium H
  refine ⟨L, hL, fun t => ?_⟩
  unfold CRRAChainAt
  have hpos : 0 < L t := lt_of_lt_of_le H.base.m_pos (hL.2.1 t).1
  have hfp := factor_payments H.base.reg hpos
  have hslack := crra_slack H hD hL t
  have hY := outY_pos H.base.reg hpos
  have hviab := instPath_viable x0 hx0 d t
  have hlaw : L (t + 1) = ∑ i, sL P σ L i t * wealth P σ L t i := by
    rw [hL.2.2 t]; rfl
  refine ⟨rfl, ⟨hviab.1, rfl⟩, ⟨spec_instPath x0 d t, hviab.2.1.2.2.2.2.1⟩, ?_, rfl,
    ⟨hfp.1, hfp.2.2, hslack⟩, ?_, fun i W hW => hopt i t W hW, hx t,
    ⟨hviab, viable_subset_kernel hviab⟩, hlaw, ?_⟩
  · rw [← sum_mul, (hx t).2, one_mul]
  · unfold levy
    have := hLevy t
    nlinarith
  · have hsplit : (∑ i, (1 - sL P σ L i t) * wealth P σ L t i)
        + ∑ i, sL P σ L i t * wealth P σ L t i = res P (L t) := by
      rw [← sum_add_distrib]
      have e : ∀ i, (1 - sL P σ L i t) * wealth P σ L t i + sL P σ L i t * wealth P σ L t i
          = xL P σ L t i * res P (L t) := fun i => by unfold wealth; ring
      rw [sum_congr rfl fun i _ => e i, ← sum_mul, (hx t).2, one_mul]
    rw [hlaw, hfp.2.2]
    unfold res at hsplit
    linarith

/-- **Witness.** The capacity-64 production witness with curvature 2,
levy rate `1/2000`, the canonical institution and any disturbance path
without cost surges. -/
theorem crra_chain_witness {d : ℕ → Disturbance} (hd : ∀ t, d t ≠ Disturbance.costSurge) :
    ∃ L : ℕ → ℝ, IsInfEq witY64 (fun _ => 2) (1 / 64) 512 L ∧
      ∀ t, CRRAChainAt witY64 (fun _ => 2) (1 / 2000) canonicalInstitutionalState d L t := by
  obtain ⟨H, hD, -⟩ := crra_slack_witness
  obtain ⟨L, hL, hc⟩ := crra_chain_closes H hD (1 / 2000) canonicalInstitutionalState
    canonical_institutional_viability d fun t => by
      have h : ((maintenanceAction (instPath canonicalInstitutionalState d t)).funding : ℝ)
          = 400 := by
        show ((4 * adminCost (instPath canonicalInstitutionalState d t) : ℕ) : ℝ) = 400
        rw [adminCost_instPath_of_no_surge _ hd]
        norm_num [adminCost, canonicalInstitutionalState]
      rw [h]; norm_num [witY64, witY]
  exact ⟨L, hL, hc⟩

/-- **NEGATIVE (a cost surge every date).** For every levy rate `u > 0`
the levy bound of `crra_chain_closes` fails at some date on the
capacity-64 witness, and there workers' net wage is negative at every
positive capital. -/
theorem crra_chain_cost_surge_NEGATIVE {u : ℝ} (hu : 0 < u) :
    ∃ t, 1 - witY64.α - witY64.γ < u * ((maintenanceAction
        (instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ) ∧
      ∀ K, 0 < K → (1 - witY64.α - witY64.γ) * outY witY64 K
        - u * outY witY64 K * ((maintenanceAction
          (instPath canonicalInstitutionalState (fun _ => Disturbance.costSurge) t)).funding : ℝ)
        < 0 := by
  obtain ⟨t, ht⟩ := (cost_surge_NEGATIVE hu).1
  refine ⟨t, ht, fun K hK => ?_⟩
  have hY : 0 < outY witY64 K := outY_pos witY64_regular hK
  have : (1 - witY64.α - witY64.γ) = 1 - witY.α - witY.γ := rfl
  rw [this]
  nlinarith

end CompleteLoopChainCRRA

#print axioms CompleteLoopChainCRRA.crra_chain_closes
#print axioms CompleteLoopChainCRRA.crra_chain_witness
#print axioms CompleteLoopChainCRRA.crra_chain_cost_surge_NEGATIVE
