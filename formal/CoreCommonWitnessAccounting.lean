/-
Copyright (c) 2027 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreUnifiedFlagship
import CoreSelfGoverningLoop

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
open CoreGrowth CoreSectors CompleteLoopVoteTree CompleteLoopVoteTreeRange
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
open CompleteLoopProduction CompleteLoopRationed CompleteLoopTree
  CompleteLoopRepairRisk CompleteLoopRepairTree CompleteLoopRepairLedger
  CompleteLoopRepairInfinite CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTight
  CompleteLoopVoteNode CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CrraGeneralSigma

namespace CoreCommonWitnessAccounting

universe u

variable {S : Type u} [Fintype S] [DecidableEq S]
variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- If the same plans satisfy the original complete-loop clearing equation and
the secondary-claims clearing equation, the secondary-market claim price is
one at every node. -/
theorem complete_stands_force_unit_price
    {E : Grow I κ J} (hok : GrowOK E)
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S}
    {P : List S → S → ℝ} {u c lbar : ℝ} {k : ℕ}
    {m0 M v0 vt ch : ℝ}
    {z : Plan (IHist S)} {v : IHist S → ℝ} {a : I → IHist S → ℝ}
    (hComplete : Complete e x0 f P E.det u c z a)
    (hStands : Stands (onTree e x0 f P E.det u) lbar k m0 M v0 vt c ch z v a) :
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
the original complete-loop equilibrium and the secondary-claims equilibrium
cannot share the same plans on the same shock tree. -/
theorem complete_stands_incompatible_NEGATIVE [Nonempty G] [Fintype S] [Nonempty S]
    [DecidableEq J]
    {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (hc : D.thi * lbar < sα N) (hw : (1 - D.tlo) * lbar < sω N)
    {Γ H : ℝ} {w : I → ℝ} (hok : GrowOK (grown N D Γ H w))
    {j0 : I} (hx0 : 0 < D.x0 j0)
    (hbs : D.P.β j0 * (1 - D.P.δ) ^ (1 - D.σ j0) *
      (w j0 * H ^ (D.σ j0 - 1)) < 1) :
    ∃ Kbar : ℝ, ∀ (e : S → Disturbance) (x0 : InstitutionalState)
      (f : LevyRule S) (P : List S → S → ℝ) (u c : ℝ)
      (m0 M v0 vt ch : ℝ) (k : ℕ)
      (z : Plan (IHist S)) (v : IHist S → ℝ) (a : I → IHist S → ℝ),
      Complete e x0 f P (grown N D Γ H w).det u c z a →
      Stands (onTree e x0 f P (grown N D Γ H w).det u)
        lbar k m0 M v0 vt c ch z v a →
      Kbar ≤ (onTree e x0 f P (grown N D Γ H w).det u).P.K0 →
      False := by
  obtain ⟨Kbar, hNoUnit⟩ :=
    flagship_price_one_impossible_NEGATIVE
      r hl b hc hw hok hx0 hbs
  refine ⟨Kbar, ?_⟩
  intro e x0 f P u c m0 M v0 vt ch k z v a hComplete hStands hK
  let W := onTree e x0 f P (grown N D Γ H w).det u
  have hunit := complete_stands_force_unit_price
    (E := grown N D Γ H w) hok hComplete hStands
  have hprod : W.prod = (grown N D Γ H w).det.prod := rfl
  have hδ : W.P.δ = (grown N D Γ H w).det.P.δ := rfl
  have hβ : W.P.β j0 = (grown N D Γ H w).det.P.β j0 := rfl
  have hσ : W.σ j0 = (grown N D Γ H w).det.σ j0 := rfl
  have hx : D.x0 j0 ≤ W.x0 j0 := le_rfl
  exact hNoUnit W m0 M v0 vt c ch k z v a
    hprod hδ hβ hσ hx hK hStands hunit

end CoreCommonWitnessAccounting

#print axioms CoreCommonWitnessAccounting.complete_stands_force_unit_price
#print axioms CoreCommonWitnessAccounting.complete_stands_incompatible_NEGATIVE
