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
omit [DecidableEq S] in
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


end CoreCommonWitnessAccounting

#print axioms CoreCommonWitnessAccounting.complete_stands_force_unit_price
#print axioms CoreCommonWitnessAccounting.complete_stands_incompatible_NEGATIVE
