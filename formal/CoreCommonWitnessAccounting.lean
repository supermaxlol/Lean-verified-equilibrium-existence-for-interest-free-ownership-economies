/-
Copyright (c) 2027 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreUnifiedFlagship
import CoreSelfGoverningLoop
import CompleteLoopVoteTreeJoin
import CoreGrowth
import CoreOneEconomy

/-!
# Common-witness accounting obstruction

The original complete-loop equilibrium clears physical capital against household
claims. The secondary-claims equilibrium clears market value against those same
claims. If both structures use the same allocation and household-claim plans,
their clearing equations force the secondary-market price to equal one.

This file isolates that implication as a Lean theorem. The stronger parameter
restriction excluding a unit price is already proved in
CoreUnifiedFlagship.flagship_price_one_impossible_NEGATIVE.
-/

open CompleteLoopVoteTreeJoin CoreClaimsPrice CoreClaimsBand CoreUnifiedFlagship
open CoreGrowth CoreOneEconomy
open CoreSectors (Net NetReg lam sα sω)
open CompleteLoopVoteTree (VData Plan)
open CompleteLoopVoteTreeRange (VoteBase)
open CompleteLoopTreeInf
open CompleteLoopVoteTreeCut
open CompleteLoopRepairRisk
open CompleteLoopTree
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction

namespace CoreCommonWitnessAccounting

universe u

variable {S : Type u} [Fintype S] [DecidableEq S]
variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- If the same plans satisfy the original complete-loop clearing equation and
the secondary-claims clearing equation, the secondary-market claim price is
one at every node. -/
theorem complete_stands_force_unit_price
    {E : Grow I κ J} (hok : GrowOK E) {W : VInf S I κ J}
    {e : S → Disturbance} {x0 : InstitutionalAccessControl.InstitutionalState} {f : LevyRule S}
    {P : List S → S → ℝ} {u c lbar : ℝ} {k : ℕ}
    {m0 M v0 vt ch : ℝ}
    {z : Plan (IHist S)} {v : IHist S → ℝ} {a : I → IHist S → ℝ}
    (hComplete : Complete e x0 f P E.det u c z a)
    (hStands : Stands W lbar k m0 M v0 vt c ch z v a) :
    ∀ n, claimPriceL E z v n = 1 := by
  intro n
  rw [claimPriceL_eq hok z v n]
  unfold CoreClaimsBand.price
  have hEq : v n = z n 0 := by
    rw [hStands.eq.clear n, hComplete.votes.clear n]
  have hz : z n 0 ≠ 0 :=
    (hStands.m0_pos.trans_le (hStands.band n).1).ne'
  rw [hEq]
  exact div_self hz


/-- In the parameter region covered by the flagship unit-price negative theorem,
a complete-loop equilibrium and a secondary-claims standing equilibrium cannot
share the same physical-capital and household-claim plans. -/
theorem complete_stands_incompatible_NEGATIVE {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G] [Nonempty S]
    [DecidableEq J]
    {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (hc : D.thi * lbar < sα N) (hw : (1 - D.tlo) * lbar < sω N)
    {Γ H : ℝ} {w : I → ℝ} (hok : GrowOK (CoreOneEconomy.grown N D Γ H w))
    {j0 : I} (hx0 : 0 < D.x0 j0)
    (hbs : D.P.β j0 * (1 - D.P.δ) ^ (1 - D.σ j0) *
      (w j0 * H ^ (D.σ j0 - 1)) < 1) :
    ∃ Kbar : ℝ, ∀ (W : VInf S I κ J) (e : S → Disturbance)
      (x0 : InstitutionalState) (f : LevyRule S) (P : List S → S → ℝ)
      (u c : ℝ) (m0 M v0 vt ch : ℝ) (k : ℕ)
      (z : Plan (IHist S)) (v : IHist S → ℝ) (a : I → IHist S → ℝ),
      W.prod = (CoreOneEconomy.grown N D Γ H w).det.prod →
      W.P.δ = (CoreOneEconomy.grown N D Γ H w).det.P.δ →
      W.P.β j0 = (CoreOneEconomy.grown N D Γ H w).det.P.β j0 →
      W.σ j0 = (CoreOneEconomy.grown N D Γ H w).det.σ j0 →
      D.x0 j0 ≤ W.x0 j0 →
      Complete e x0 f P (CoreOneEconomy.grown N D Γ H w).det u c z a →
      Stands W lbar k m0 M v0 vt c ch z v a →
      Kbar ≤ W.P.K0 →
      False := by
  obtain ⟨Kbar, hNoUnit⟩ :=
    CoreUnifiedFlagship.flagship_price_one_impossible_NEGATIVE
      (G := G) (S := S) (I := I) (κ := κ) (J := J) (N := N)
      r hl b hc hw hok hx0 hbs
  refine ⟨Kbar, ?_⟩
  intro W e x0 f P u c m0 M v0 vt ch k z v a
    hprod hδ hβ hσ hx hComplete hStands hK
  have hunit := complete_stands_force_unit_price
    (E := CoreOneEconomy.grown N D Γ H w) hok hComplete hStands
  exact hNoUnit W m0 M v0 vt c ch k z v a
    hprod hδ hβ hσ hx hK hStands hunit


/-! ## Two-witness coexistence under one growth and institutional environment

The common-witness no-go does not imply that the two equilibrium systems
cannot both exist for the same primitives. The following result makes that
distinction explicit: one tuple satisfies the self-governing physical-capital
system, while a possibly different tuple satisfies the growing secondary-claims
flagship, under the same shock process, institutional rule, and growth data.
-/

theorem self_governing_and_flagship_two_witnesses
    {G : Finset I} {gsec : Type*} [Fintype gsec] [DecidableEq gsec] [Nonempty gsec]
    [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty I] [DecidableEq J]
    {N : Net gsec} (r : NetReg N) (hNet : ∀ g, 0 < lam N g)
    {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (hc : D.thi * lbar < sα N) (hw : (1 - D.tlo) * lbar < sω N)
    {Γ H : ℝ} {w : I → ℝ} (hok : GrowOK (CoreOneEconomy.grown N D Γ H w))
    (hj : ∀ j, 0 < D.ℓ j ∨
      D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) * (w j * H ^ (D.σ j - 1)) < 1)
    {e : S → Disturbance} {x0 : InstitutionalState} {P : List S → S → ℝ}
    (hClasses : Classes (CoreOneEconomy.grown N D Γ H w).det G)
    (hmajority : (CoreOneEconomy.grown N D Γ H w).det.rule = majorityRule)
    (hshare : 1 / 2 ≤ ∑ i ∈ G, (CoreOneEconomy.grown N D Γ H w).det.ℓ i)
    (hx0 : InstitutionalViability x0) (hbud : x0.budget ≤ adminCost x0)
    (hs : ∀ s, e s ≠ Disturbance.costSurge)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    {u : ℝ} (hu : 0 < u)
    (hl : ((2 * adminCost x0 : ℕ) : ℝ) * u ≤ lbar) :
    let E := CoreOneEconomy.grown N D Γ H w
    let W := onTree e x0 (tightRule x0) P E.det u
    (∃ (mS MS cS chS : ℝ) (zS : Plan (IHist S))
        (aS : I → IHist S → ℝ),
      0 < mS ∧ 0 < cS ∧
      Complete e x0 (tightRule x0) P E.det u cS zS aS ∧
      ∀ n : IHist S,
        (0 < W.lam n → zS n 2 = E.det.tlo) ∧
        1 / 2 < ∑ i ∈ G, CompleteLoopVoteTree.xN (W.full cS) plain zS aS n i ∧
        (∀ i ∈ G, E.det.ℓ i < xN (W.full cS) plain zS aS n i) ∧
        (∀ j ∉ G, CompleteLoopVoteTree.xN (W.full cS) plain zS aS n j < E.det.ℓ j) ∧
        ∀ H : Finset I, Disjoint H G →
          ¬ VotingPower.Decisive
            ((VotingRulesOnMenu.majorityRule (I := I)).weights (xN (W.full cS) plain zS aS n))
            (majorityRule (I := I)).quota H) ∧
    (∃ (mF MF v0F vtF cF chF : ℝ) (zF : Plan (IHist S))
        (vF : IHist S → ℝ) (aF : I → IHist S → ℝ),
      0 < mF ∧ 0 < v0F ∧ 0 < cF ∧
      CoreClaimsForever.VoteEqF W cF zF vF aF ∧
      ∀ (L : Type) (Q : People S I L), PeopleOK Q → ∀ n,
        CoreUnifiedFlagship.FlagshipNode N Q E W cF zF vF aF n) := by
  let E := CoreOneEconomy.grown N D Γ H w
  let W := onTree e x0 (tightRule x0) P E.det u
  have bN : VoteBase E.D lbar := CoreSectors.net_base r hNet b hc hw
  have bDet : VoteBase E.det lbar := det_base hok bN
  have hf : tightRule x0 ∈ Keeps (St := S) (adminCost x0) (2 * adminCost x0) := fun _ x => by
    unfold tightRule raiseRule
    split_ifs with hx
    · exact ⟨le_rfl, fun _ => le_rfl⟩
    · exact ⟨by omega, fun h' => absurd h' hx⟩
  have hok_inst : InfOK (instV E.det e x0 (tightRule x0) P u) lbar 1 :=
    inst_ok (D := E.det) hx0 hs hP hP1 hu.le hl hf
  have hsame : instV E.det e x0 (tightRule x0) P u = W := rfl
  have hok_tree : InfOK W lbar 1 := hsame ▸ hok_inst
  have hlev : ∀ n : IHist S,
      (levyAt e x0 (tightRule x0) (ihl n) : ℝ) * u ≤ lbar :=
    hok_tree.lam_le
  have hrow : ∀ n, row (itree S)
      (fun n => switchAt e x0 (tightRule x0) (ihl n)) n ≤ 1 :=
    hok_tree.rows
  have hSelf := CoreSelfGoverningLoop.stochastic_self_governing_loop
    bDet hClasses hshare hmajority hx0 hbud hs hP hP1 hu hl
  have hFlag := CoreUnifiedFlagship.unified_flagship_economy
    r hNet b hc hw hok hj hu.le hx0 hP hP1 hlev hrow
  obtain ⟨mS, MS, cS, chS, zS, aS, hmS, hcS, hComplete, _, _, _, hGov⟩ := hSelf
  obtain ⟨mF, MF, v0F, vtF, cF, chF, zF, vF, aF,
    hmF, hv0F, hcF, hEqF, _, _, _, _, _, hFull⟩ := hFlag
  exact ⟨⟨mS, MS, cS, chS, zS, aS, hmS, hcS, hComplete,
      hGov⟩,
    ⟨mF, MF, v0F, vtF, cF, chF, zF, vF, aF,
      hmF, hv0F, hcF, hEqF, hFull⟩⟩

end CoreCommonWitnessAccounting

#print axioms CoreCommonWitnessAccounting.complete_stands_force_unit_price
#print axioms CoreCommonWitnessAccounting.complete_stands_incompatible_NEGATIVE
