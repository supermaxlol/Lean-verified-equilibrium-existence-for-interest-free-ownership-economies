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
open InstitutionalAccessControl
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction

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


/-- A core equilibrium lifts to the claims-market representation when
financing remains open, carried capital survives, and the uniform certificates
required by Stands are available. The allocation and household plans are
unchanged, and the constructed claims value is the carried-capital coordinate. -/
theorem lift_core_to_stands [Nonempty S]
    {W : VInf S I κ J}
    {lbar c : ℝ} {k : ℕ} {m0 M ch : ℝ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hopen : ∀ n, W.kap n = 1)
    (hcore : W.VoteEq c z a)
    (hcapital : ∀ n,
      (1 - W.P.δ) * kN (W.full c) plain z n ≤ z n 0)
    (hok : InfOK W lbar k)
    (hm0 : 0 < m0)
    (hc : 0 < c)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    (hhyp : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hbox : z ∈ ZBox (W.full c) M ch) :
    Stands W lbar k m0 M m0 M c ch z (fun n => z n 0) a := by
  refine
    { ok := hok
      eq := (core_is_one (W := W) (c := c) (z := z) (a := a) hopen).2
        ⟨hcore, hcapital⟩
      m0_pos := hm0
      v0_pos := hm0
      c_pos := hc
      band := hband
      bandV := hband
      hyp := hhyp
      box := hbox }


/-- The lifted witness has unit secondary-market price at every history.
This is the constructive side of the boundary: whenever the core allocation
meets the claims-market certificate interface, the common representation is
realised rather than merely shown compatible at the level of equations. -/
theorem lift_core_price_one [Nonempty S]
    {E : Grow I κ J} (hok : GrowOK E)
    {W : VInf S I κ J}
    {lbar c : ℝ} {k : ℕ} {m0 M ch : ℝ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hopen : ∀ n, W.kap n = 1)
    (hcore : W.VoteEq c z a)
    (hcapital : ∀ n,
      (1 - W.P.δ) * kN (W.full c) plain z n ≤ z n 0)
    (hokW : InfOK W lbar k)
    (hm0 : 0 < m0)
    (hc : 0 < c)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    (hhyp : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hbox : z ∈ ZBox (W.full c) M ch) :
    ∀ n, claimPriceL E z (fun n => z n 0) n = 1 := by
  have hstands := lift_core_to_stands (W := W) hopen hcore hcapital
    hokW hm0 hc hband hhyp hbox
  intro n
  rw [claimPriceL_eq hok z (fun n => z n 0) n]
  unfold CoreClaimsBand.price
  exact div_self ((hstands.m0_pos.trans_le (hstands.band n).1).ne')


/-- A complete-loop equilibrium can be represented as a claims-market
equilibrium on the same tree when its capital-survival and uniform
claims-market certificates hold. No allocation, household plan, or ballot is
changed by the lift. -/
theorem complete_to_stands [Nonempty S]
    {D : VData I κ J}
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S}
    {P : List S → S → ℝ} {u c lbar : ℝ} {k : ℕ}
    {m0 M ch : ℝ}
    {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hComplete : Complete e x0 f P D u c z a)
    (hopen : ∀ n, (onTree e x0 f P D u).kap n = 1)
    (hcapital : ∀ n,
      (1 - (onTree e x0 f P D u).P.δ) *
        kN ((onTree e x0 f P D u).full c) plain z n ≤ z n 0)
    (hok : InfOK (onTree e x0 f P D u) lbar k)
    (hm0 : 0 < m0)
    (hc : 0 < c)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    (hhyp : VHypT ((onTree e x0 f P D u).full c) lbar M ch (fun _ => m0))
    (hbox : z ∈ ZBox ((onTree e x0 f P D u).full c) M ch) :
    Stands (onTree e x0 f P D u) lbar k m0 M m0 M c ch z (fun n => z n 0) a := by
  exact lift_core_to_stands (W := onTree e x0 f P D u)
    hopen hComplete.votes hcapital hok hm0 hc hband hhyp hbox


/-- Capital survival is not a dispensable technical side condition. With
financing always open and the claims value fixed to carried capital, any
claims-market equilibrium forces the carried-capital lower bound at every
history. -/
theorem core_lift_requires_capital_survival [Nonempty S]
    {W : VInf S I κ J}
    {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hopen : ∀ n, W.kap n = 1)
    (hmarket : VoteEqF W c z (fun n => z n 0) a) :
    ∀ n, (1 - W.P.δ) * kN (W.full c) plain z n ≤ z n 0 := by
  exact ((core_is_one (W := W) (c := c) (z := z) (a := a) hopen).1
    hmarket).2

/-- If carried capital falls below the survival threshold at even one
history, the same-plan, unit-value lift is impossible. -/
theorem core_lift_impossible_below_survival [Nonempty S]
    {W : VInf S I κ J}
    {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
    (hopen : ∀ n, W.kap n = 1)
    (n₀ : IHist S)
    (hfail : z n₀ 0 < (1 - W.P.δ) * kN (W.full c) plain z n₀) :
    ¬ VoteEqF W c z (fun n => z n 0) a := by
  intro hmarket
  have hsurvive := core_lift_requires_capital_survival hopen hmarket
  exact (not_le_of_gt hfail) (hsurvive n₀)


/-- A unit-price flagship witness yields the original complete-loop
representation on the same shock tree. The proof uses the common allocation
witness to recover the original vote equilibrium, then derives the node chain
and settlement from the existing account-link theorem. This is conditional on
unit claim value: without it, the two voting systems need not coincide. -/
theorem unit_price_flagship_to_complete
    {D : VData I κ J}
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S}
    {P : List S → S → ℝ} {u c lbar : ℝ} {k : ℕ}
    (b : VoteBase D lbar)
    (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    {z : Plan (IHist S)} {v : IHist S → ℝ}
    {a : I → IHist S → ℝ}
    (hEq : VoteEqF (onTree e x0 f P D u) c z v a)
    (hopen : ∀ n, (onTree e x0 f P D u).kap n = 1)
    (hprice : ∀ n, v n = z n 0)
    {m0 M ch : ℝ}
    (hm0 : 0 < m0)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    (hhyp : VHypT ((onTree e x0 f P D u).full c) lbar M ch (fun _ => m0)) :
    Complete e x0 f P D u c z a := by
  let W := onTree e x0 f P D u
  have hWO : InfOK W lbar k := onTree_ok hu hP hP1 hlev hrow
  have hEqUnit : VoteEqF W c z (fun n => z n 0) a := by
    simpa [W, hprice] using hEq
  have hcore := (core_is_one (W := W) (c := c) (z := z) (a := a) hopen).1 hEqUnit
  have hkeep : CompleteLoopVoteNode.Kept (W.full c) z a :=
    ⟨hEqUnit.toAllocF.limits, hEqUnit.toAllocF.pos, hEqUnit.toAllocF.clear,
      hEqUnit.toAllocF.build, hEqUnit.toAllocF.split_mem, hEqUnit.toAllocF.share_mem⟩
  obtain ⟨hK, hC, hf⟩ :=
    CompleteLoopVoteNode.band_links hhyp hkeep
      (fun n _ => hband n) (fun n => (hband n).2)
  have hlinks : ∀ n, CompleteLoopVoteNode.NodeLinks (W.full c) z a n :=
    fun n => CompleteLoopVoteNode.node_links b hWO.lam_nonneg hWO.lam_le
      hkeep hK hC hf n
  obtain ⟨hchain, hsplit⟩ :=
    CompleteLoopVoteNode.node_chain (infinite_follows hP) hx0 hkeep hlinks
  exact ⟨hcore.1, hchain, hsplit⟩


/-- **Existence of a complete-loop witness with a conditional common lift.**
The infinite-horizon construction supplies the feasibility and plan-band
certificates. If financing remains open and carried capital satisfies the
survival inequality along that witness, the very same plans admit the Stands
representation. No allocation or household ballot is changed. -/
theorem complete_no_last_date_conditional_stands [Nonempty S] [Nonempty I]
    (b : VoteBase D lbar)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    (hopen : ∀ n, (onTree e x0 f P D u).kap n = 1) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ),
      0 < m0 ∧ 0 < cT ∧
      Complete e x0 f P D u cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (∀ n, (1 - (onTree e x0 f P D u).P.δ) *
        kN ((onTree e x0 f P D u).full cT) plain z n ≤ z n 0) ∧
      ((∀ n, (1 - (onTree e x0 f P D u).P.δ) *
        kN ((onTree e x0 f P D u).full cT) plain z n ≤ z n 0) →
        Stands (onTree e x0 f P D u) lbar k m0 M m0 M cT ch z
          (fun n => z n 0) a) := by
  obtain ⟨m0, M, cT, ch, z, a, hm0, hc, hcomplete, hband, hcap, hhyp, hbox⟩ :=
    CompleteLoopVoteTreeJoin.complete_no_last_date_with_certificates
      (e := e) (x0 := x0) (f := f) (P := P) (D := D) (u := u)
      (lbar := lbar) (k := k) b hj hu hx0 hP hP1 hlev hrow
  have hok : InfOK (onTree e x0 f P D u) lbar k :=
    CompleteLoopVoteTreeJoin.onTree_ok hu hP hP1 hlev hrow
  refine ⟨m0, M, cT, ch, z, a, hm0, hc, hcomplete, hband, hcap, ?_, ?_⟩
  · intro n
    exact (le_of_lt (hcomplete.votes.pos.1 n)).trans (le_of_lt (hcomplete.votes.pos.2 n))
  · intro hcapital
    exact complete_to_stands hcomplete hopen hcapital hok hm0 hc hband hhyp hbox


end CoreCommonWitnessAccounting

#print axioms CoreCommonWitnessAccounting.complete_stands_force_unit_price
#print axioms CoreCommonWitnessAccounting.complete_stands_incompatible_NEGATIVE

#print axioms CoreCommonWitnessAccounting.lift_core_to_stands
#print axioms CoreCommonWitnessAccounting.lift_core_price_one
#print axioms CoreCommonWitnessAccounting.complete_to_stands
#print axioms CoreCommonWitnessAccounting.core_lift_requires_capital_survival
#print axioms CoreCommonWitnessAccounting.core_lift_impossible_below_survival
#print axioms CoreCommonWitnessAccounting.unit_price_flagship_to_complete
