/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreMargins

/-!
# One joint equilibrium with its parts derived

Stages 1656, 1665, 1716, 1758 and 1781 look for one equilibrium in which nothing
is supplied that the economy should produce. Each names what it had to supply:
the start inside a viable set, the price of compute at unit cost, the share that
is saved, each household's saving fraction, incomes that are not wages, marginal
values, the rule for retained rent, and risk in a separate model. The complete
core was built later and beside them. This file reads one equilibrium of the core
as that joint tuple.

## Result

`joint_tuple_from_core` (**PROVED**): for any levy rule within its two limits, with
risk and no last date, one set of plans has all of this at every node.
- The complete loop: best plans, ballots that nobody can beat, accounts in which
  every use of output is named, and an institution that is paid for (`Complete`).
- The saving fraction of each household. Its level is fixed, not only its ratio
  to others (`Derived.level`). The share saved by all, and next shares of claims,
  follow from it.
- Income from claims, and its sum over households.
- The price of compute: unit cost where capacity is enough, and above it exactly
  where capacity is short. What compute earns is its part of output.
- Marginal values at every node, corners included, and claims that fade
  (`CoreMargins.Margins`).
- Capital and capacity in a band above zero from every start allowed. No viable
  set is asked for.

## Witness and NEGATIVE

- `joint_tuple_witness`: a yearly economy with chosen hours and a cut with chance
  `1/4` a year.
- `unit_cost_pin_NEGATIVE`: the leg `price = unit cost` of Stage 1656 fails in the
  core. In a yearly economy with no levy the first node's price is above unit cost
  in every vote equilibrium. So that tuple can't be the core's equilibrium there,
  and its price leg has to be replaced, not proved.

## What this closes, and what it does not

- It settles these named gaps of the older theorems: the supplied price, saving
  share, saving fractions, income from claims, ballot weights, and risk with
  partial wear.
- It settles these in part. The start: any first capital is allowed, but the
  institution has to be in order. Retained rent: its use is voted, within given
  ranges. One equilibrium of all of them: the levy rule and the voting rule stay
  given. Marginal values: one side only at closed nodes.
- It is a different model from Stage 1656, with a price of compute that can move.
  It does not make the old statement true, and the old label stays.
- A claim is one unit of capital, bought at the price of goods. Capital gains on
  claims are not modelled.
- The levy rule, patience, curvature, technology and the voting rule are given.
- Free entry, several sectors and a floor under contestability are elsewhere.
-/

namespace CoreJointTuple

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse
  CompleteLoopVoteMarket CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange
  CompleteLoopVoteTight CompleteLoopVoteNode CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin
  CompleteLoopVoteTreeBounds CompleteLoopRationed CompleteLoopNodeRange CompleteLoopWitness
  CompleteLoopVoteEconomy CrraGeneralSigma CoreMargins
open CompleteLoopTreeRangeInfinite (ich ipar_ich)

universe u

/-! ## The coordinates, read from the plans -/

section Read

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)

/-- Household `j`'s income from claims at a node, worn capital returned included. -/
noncomputable def paid (n : Nd) (j : I) : ℝ := xN V plain z a n j * capI V plain z n

/-- All that household `j` can use at a node: income from claims and net wages. -/
noncomputable def cash (n : Nd) (j : I) : ℝ := paid V z a n j + V.lab j n * wgN V plain z n

/-- The fraction of it that the household saves. -/
noncomputable def frac (n : Nd) (j : I) : ℝ := a j n / cash V z a n j

/-- The part of all households' cash that is saved. -/
noncomputable def saveShare (n : Nd) : ℝ := z n 0 / ∑ j, cash V z a n j

/-- Compute in use. -/
noncomputable def used (n : Nd) : ℝ := min (V.prod.D (kN V plain z n)) (cap V z n)

/-- The price of compute: unit cost and the rent on a unit in use. -/
noncomputable def priceC (n : Nd) : ℝ := V.prod.uc + rnN V plain z n / used V z n

/-- **The coordinates that older theorems supplied, derived at a node.** -/
structure Derived (n : Nd) : Prop where
  /-- Cash is what the household's claims return and its net wages, and is positive. -/
  cash_eq : ∀ j, (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
    + (nums V plain z).2 j n = cash V z a n j ∧ 0 < cash V z a n j
  /-- Income from claims adds up to capital income. -/
  paid_sum : ∑ j, paid V z a n j = capI V plain z n
  /-- The household saves this fraction and consumes the rest. -/
  fraction : ∀ j, 0 ≤ frac V z a n j ∧ frac V z a n j < 1 ∧
    a j n = frac V z a n j * cash V z a n j ∧
    cons V z a j n = (1 - frac V z a n j) * cash V z a n j
  /-- The level of the fractions is fixed, not only their ratios. -/
  level : ∀ φ : I → ℝ, (∀ j, a j n = φ j * cash V z a n j) → φ = frac V z a n
  /-- What is saved builds next capital. -/
  saved : z n 0 = saveShare V z a n * ∑ j, cash V z a n j ∧ 0 ≤ saveShare V z a n ∧
    saveShare V z a n < 1
  /-- Next shares of claims come from the fractions and the cash. -/
  shares : ∀ k, V.tr.par k = some n → ∀ j,
    xN V plain z a k j = frac V z a n j * cash V z a n j / ∑ i, frac V z a n i * cash V z a n i
  /-- Compute's price: unit cost exactly where capacity is enough. What compute earns
  is its part of output. -/
  price : V.prod.uc ≤ priceC V z n ∧
    (priceC V z n = V.prod.uc ↔ V.prod.D (kN V plain z n) ≤ cap V z n) ∧
    priceC V z n * used V z n = V.prod.γ * yN V plain z n

variable {V z a}

/-- **The accounts of a node give the coordinates (PROVED).** -/
theorem derived_at [Nonempty I] {lbar : ℝ} (b : VoteBase V.toVData lbar) {n : Nd}
    (h : NodeLinks V z a n) : Derived V z a n := by
  have hK := h.owned.1
  have hu : 0 < used V z n := lt_min (b.mreg.D_pos hK) h.room
  have hcash : ∀ j, (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      + (nums V plain z).2 j n = cash V z a n j := fun j => by
    show capI V plain z n / kN V plain z n * _ + V.lab j n * wgN V plain z n
      = ain (frame V fun j => crraUtility (V.σ j)) j (a j) n / kN V plain z n * capI V plain z n
        + V.lab j n * wgN V plain z n
    ring
  have hcons : ∀ j, cons V z a j n = cash V z a n j - a j n := fun j => by
    rw [← hcash j]; rfl
  have hpos : ∀ j, 0 < cash V z a n j := fun j => by
    have h1 := (h.saving j).2
    have h2 := (h.saving j).1
    rw [hcons] at h1; linarith
  have hsum : 0 < ∑ j, cash V z a n j := sum_pos (fun j _ => hpos j) univ_nonempty
  have hsav : ∀ j, a j n = frac V z a n j * cash V z a n j := fun j =>
    (div_mul_cancel₀ _ (hpos j).ne').symm
  have hlt : z n 0 < ∑ j, cash V z a n j := by
    rw [h.carried]
    refine sum_lt_sum_of_nonempty univ_nonempty fun j _ => ?_
    have h1 := (h.saving j).2
    rw [hcons] at h1; linarith
  refine ⟨fun j => ⟨hcash j, hpos j⟩, ?_, fun j => ⟨div_nonneg (h.saving j).1 (hpos j).le, ?_,
    hsav j, ?_⟩, fun φ hφ => ?_, ⟨(div_mul_cancel₀ _ hsum.ne').symm, ?_, ?_⟩, fun k hk j => ?_, ?_⟩
  · unfold paid xN
    rw [← sum_mul, ← sum_div, h.owned.2, div_self hK.ne', one_mul]
  · rw [frac, div_lt_one (hpos j)]
    have h1 := (h.saving j).2
    rw [hcons] at h1; linarith
  · rw [hcons, sub_mul, one_mul, ← hsav]
  · funext j
    have := hφ j
    exact (eq_div_iff (hpos j).ne').2 this.symm
  · refine div_nonneg ?_ hsum.le
    rw [h.carried]; exact sum_nonneg fun j _ => (h.saving j).1
  · rw [saveShare, div_lt_one hsum]; exact hlt
  · have e1 : ain (frame V fun j => crraUtility (V.σ j)) j (a j) k = a j n := by
      unfold ain; rw [show (frame V fun j => crraUtility (V.σ j)).tr.par k = some n from hk]
    have e2 : kN V plain z k = z n 0 := by unfold kN; rw [hk]; rfl
    show ain (frame V fun j => crraUtility (V.σ j)) j (a j) k / kN V plain z k = _
    rw [e1, e2, h.carried, ← hsav j]
    congr 1
    exact sum_congr rfl fun i _ => hsav i
  · have hr0 := h.compute.1
    have hr := h.compute.2
    refine ⟨le_add_of_nonneg_right (div_nonneg hr0 hu.le), ⟨fun e => ?_, fun e => ?_⟩, ?_⟩
    · by_contra hc
      have := div_pos (hr.2 (not_le.1 hc)) hu
      unfold priceC at e; linarith
    · have : rnN V plain z n = 0 := le_antisymm (not_lt.1 fun hp => absurd (hr.1 hp) (not_lt.2 e)) hr0
      unfold priceC; rw [this, zero_div, add_zero]
    · have e : rnN V plain z n = V.prod.γ * yN V plain z n - V.prod.uc * used V z n :=
        b.mreg.rn_eq h.room hK
      unfold priceC
      rw [add_mul, div_mul_cancel₀ _ hu.ne', e]; ring

end Read

/-! ## One equilibrium with all of it -/

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St}
  {P : List St → St → ℝ} {D : VData I κ J} {u lbar : ℝ} {k : ℕ}

/-- **One joint equilibrium with its parts derived (PROVED).** The conditions are those
of `CompleteLoopVoteTreeJoin.complete_no_last_date`, all on givens. -/
theorem joint_tuple_from_core [Fintype St] [DecidableEq St] [Nonempty St] [Nonempty I]
    (b : VoteBase D lbar) (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist St, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (m0 M cT ch : ℝ) (z : Plan (IHist St)) (a : I → IHist St → ℝ), 0 < m0 ∧ 0 < cT ∧
      Complete e x0 f P D u cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (∀ n, Derived (voteOn (itree St) ihl e x0 f P D u fun _ => cT) z a n) ∧
      ∀ j, Margins (onTree e x0 f P D u) cT z a j := by
  have ho : InfOK (onTree e x0 f P D u) lbar k := onTree_ok hu hP hP1 hlev hrow
  obtain ⟨m0, M, c, cT, ch, B⟩ := votes_consumption_floor.{u} b k
  have h2 : 0 < cT := B.2.2.2.1.trans_le B.2.2.2.2.1
  obtain ⟨z, a, hv, hband, hcap, hfull, hzB⟩ := vote_equilibrium_in_band
    (W := onTree e x0 f P D u) b ho hj B
  have hl := fun n => (links_of_vote (W := onTree e x0 f P D u) b ho.lam_nonneg ho.lam_le hv B.1 h2
    hband (fun n => (hcap n).1) hfull hzB n).1
  have hkept : Kept (voteOn (itree St) ihl e x0 f P D u fun _ => cT) z a :=
    ⟨hv.limits, hv.pos, hv.clear, hv.build, hv.split_mem, hv.share_mem⟩
  obtain ⟨hch, hsp⟩ := node_chain (infinite_follows hP) hx0 hkept hl
  exact ⟨m0, M, cT, ch, z, a, B.1, h2, ⟨hv, hch, hsp⟩, hband, hcap,
    fun n => derived_at (V := voteOn (itree St) ihl e x0 f P D u fun _ => cT) b (hl n),
    fun j => core_margins (W := onTree e x0 f P D u) b ho hj B.1 B.2.1 h2 hv
      (fun n => (hband n).1) (fun n => (hcap n).1) hl j⟩

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeHours

/-- **Witness (PROVED).** The yearly economy with chosen hours, votes by claims, the
tight rule, and a cut with chance `1/4` after every history. -/
theorem joint_tuple_witness : ∃ (m0 M cT ch : ℝ) (z : Plan (IHist Bool))
    (a : Fin 2 → IHist Bool → ℝ), 0 < m0 ∧ 0 < cT ∧
    Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000) cT z a ∧
    (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
    (∀ n, Derived (voteOn (itree Bool) ihl shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000)
      fun _ => cT) z a n) ∧
    ∀ j, Margins (onTree shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP
      (hoursD yearG ![1, 0] (1 / 5) 100 0 1 VotingRulesOnMenu.majorityRule) (1 / 10000)) cT z a j := by
  have hb := hours_base yearG_base
  have hv := canonical_institutional_viability
  have hP : ∀ h s, 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  refine joint_tuple_from_core (k := 1) hb (fun j => Or.inl ?_) (by norm_num) hv hP
    (fun _ => by norm_num [cutP]) (fun n => ?_)
    (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
      (fun s => by cases s <;> decide) h).2.2.2 s).2 hc)
  · exact div_pos (CompleteLoopHours.eff_pos yearG_base.hreg (by fin_cases j <;> norm_num [yearG]))
      (CompleteLoopHours.Th_pos yearG_base.hreg)
  · have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) (ihl n)
        ≤ 2 * adminCost canonicalInstitutionalState := by
      unfold levyAt tightRule raiseRule
      split_ifs <;> omega
    have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
        (ihl n) : ℝ) ≤ 2 * adminCost canonicalInstitutionalState := by exact_mod_cast h1
    refine (mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 1 / 10000)).trans ?_
    rw [canonical_tight.2]; norm_num

end Witness

/-! ## NEGATIVE -/

section Neg

open CompleteLoopVoteTreeWitness CompleteLoopTreeRangeWitness

/-- **NEGATIVE: the price of compute is not always its unit cost (PROVED).** Stage 1656
has `price = unit cost` at every date. In this yearly economy, with two households,
no levy and financing always open, compute is short at the first node. So in every
vote equilibrium its price there is above unit cost, whatever is planned later. -/
theorem unit_cost_pin_NEGATIVE :
    (∃ c z a, wW.VoteEq c z a) ∧
      ∀ c z, wW.prod.uc < priceC (wW.full c) z (⟨0, Fin.elim0⟩ : IHist Unit) := by
  refine ⟨?_, fun c z => ?_⟩
  · obtain ⟨m0, M, cT, ch, z, a, -, -, hv, -⟩ := no_last_date_witness
    exact ⟨cT, z, a, hv⟩
  · set r0 : IHist Unit := ⟨0, Fin.elim0⟩
    have hp : (wW.full c).tr.par r0 = none := rfl
    have hK : kN (wW.full c) plain z r0 = 64 := by
      unfold kN; rw [hp]; norm_num [wW, yearD, scarceP, CompleteLoopCapitalRange.ordP,
        CompleteLoopProduction.witY, VInf.full]
    have hC : cap (wW.full c) z r0 = capTot scarceP := by unfold cap; rw [hp]; rfl
    have hP := scarceP_regular
    have hag : scarceP.α + scarceP.γ < 1 := by norm_num [scarceP, CompleteLoopCapitalRange.ordP,
        CompleteLoopProduction.witY]
    have hr : 0 < rnN (wW.full c) plain z r0 := by
      unfold rnN; rw [hK, hC]
      show 0 < rentC scarceP (capTot scarceP) 64
      rw [rentC_eq hP hag (capTot_pos hP) (by norm_num)]
      have e : atCap scarceP (capTot scarceP) = scarceP := by
        unfold CompleteLoopVoteEconomy.atCap
        simp [div_self (capTot_pos hP).ne']
      rw [e]
      have h64 : yearE.P.K0 = 64 := by norm_num [yearE, scarceP, CompleteLoopCapitalRange.ordP,
        CompleteLoopProduction.witY]
      have := yearE_rent
      rw [h64] at this
      exact this
    have hu : 0 < used (wW.full c) z r0 := by
      unfold used; rw [hK, hC]
      exact lt_min (yearD_base.mreg.D_pos (by norm_num)) (capTot_pos hP)
    exact lt_add_of_pos_right _ (div_pos hr hu)

end Neg

end CoreJointTuple

#print axioms CoreJointTuple.derived_at
#print axioms CoreJointTuple.joint_tuple_from_core
#print axioms CoreJointTuple.joint_tuple_witness
#print axioms CoreJointTuple.unit_cost_pin_NEGATIVE
