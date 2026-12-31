import CoreUnifiedFlagship
import CompleteLoopVoteTreeJoin

/-!
# Compatibility of physical-capital and secondary-claims equilibria

The original complete-loop economy clears physical claims against outgoing
capital. The secondary-claims economy clears market-valued claims. This file
records the exact consequence when both structures are required of the same
allocation.
-/

namespace CoreFlagshipGovernanceBridge

open CoreUnifiedFlagship
open CoreClaimsBand
open CoreClaimsPrice
open CompleteLoopVoteTreeJoin

universe u

section SameTuple

variable {S : Type u} {G I κ J : Type*}
  [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype κ] [Fintype J]

/-- **Same-tuple clearing forces unit claim prices (PROVED).**
If the same capital path and household holdings satisfy both the physical
clearing equation in `Complete` and the market-value clearing equation in
`Stands`, then every secondary claim price equals one. -/
theorem same_tuple_forces_unit_claim_price
    [Fintype S] [Nonempty S]
    {E : Grow I κ J} (hok : GrowOK E)
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S}
    {P : List S → S → ℝ} {D : VData I κ J} {u c : ℝ}
    {W : VInf S I κ J}
    {lbar : ℝ} {k : ℕ} {m0 M v0 vt ch : ℝ}
    {z : Plan (IHist S)} {v : IHist S → ℝ} {a : I → IHist S → ℝ}
    (hW : W = onTree e x0 f P D u)
    (hC : Complete e x0 f P D u c z a)
    (hS : Stands W lbar k m0 M v0 vt c ch z v a) :
    ∀ n, claimPriceL E z v n = 1 := by
  subst W
  have hclear : ∀ n, v n = z n 0 := by
    intro n
    calc
      v n = ∑ j, a j n := hS.eq.clear n
      _ = z n 0 := (hC.votes.clear n).symm
  intro n
  rw [claimPriceL_eq hok z v n]
  unfold CoreClaimsBand.price
  rw [hclear n]
  exact div_self (ne_of_gt ((hS.m0_pos).trans_le (hS.band n).1))

end SameTuple

section HighCapitalNoGo

variable {S : Type u} {G I κ J : Type*}
  [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype κ] [Fintype J]

/-- **No common complete and secondary-claims witness above the unit-price
threshold (NEGATIVE).**
For the parameter region in which the flagship theorem excludes unit claim
prices at every node, no single tuple can be both an original complete-loop
equilibrium and a secondary-claims equilibrium. The obstruction follows from
their distinct clearing equations, not from a failure to identify two
independently constructed witnesses. -/
theorem complete_stands_same_tuple_no_go
    [Nonempty G] [Fintype S] [Nonempty S] [DecidableEq J]
    {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g)
    {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (hc : D.thi * lbar < sα N) (hw : (1 - D.tlo) * lbar < sω N)
    {Γ H : ℝ} {w : I → ℝ} (hok : GrowOK (grown N D Γ H w))
    {j0 : I} (hx0 : 0 < D.x0 j0)
    (hbs : D.P.β j0 * (1 - D.P.δ) ^ (1 - D.σ j0)
      * (w j0 * H ^ (D.σ j0 - 1)) < 1)
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S}
    {P : List S → S → ℝ} {u : ℝ} {W : VInf S I κ J}
    (hW : W = onTree e x0 f P (grown N D Γ H w).det u)
    {m0 M v0 vt cT ch : ℝ} {k : ℕ}
    {z : Plan (IHist S)} {v : IHist S → ℝ} {a : I → IHist S → ℝ}
    (hprod : W.prod = (grown N D Γ H w).det.prod)
    (hδ : W.P.δ = (grown N D Γ H w).det.P.δ)
    (hβ : W.P.β j0 = (grown N D Γ H w).det.P.β j0)
    (hσ : W.σ j0 = (grown N D Γ H w).det.σ j0)
    (hxj : D.x0 j0 ≤ W.x0 j0)
    (hC : Complete e x0 f P (grown N D Γ H w).det u cT z a)
    (hS : Stands W lbar k m0 M v0 vt cT ch z v a) :
    ∃ Kbar : ℝ, Kbar ≤ W.P.K0 → False := by
  let E := grown N D Γ H w
  obtain ⟨Kbar, hNoUnit⟩ :=
    CoreUnifiedFlagship.flagship_price_one_impossible_NEGATIVE
      r hl b hc hw hok hx0 hbs
  refine ⟨Kbar, fun hK => ?_⟩
  have hUnit : ∀ n, claimPriceL E z v n = 1 :=
    same_tuple_forces_unit_claim_price (E := E) hok hW hC hS
  exact hNoUnit W m0 M v0 vt cT ch k z v a hprod hδ hβ hσ hxj hK hS hUnit

end HighCapitalNoGo

end CoreFlagshipGovernanceBridge

#print axioms CoreFlagshipGovernanceBridge.same_tuple_forces_unit_claim_price
#print axioms CoreFlagshipGovernanceBridge.complete_stands_same_tuple_no_go
