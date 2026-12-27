/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreForgetsStart

/-!
# One outcome when compute is short and financing is shut

`CoreForgetsStart.one_outcome_with_closures` proves one outcome when financing may shut, and it does not ask for plenty of compute: compute only stays
above some number above zero. This file shows that its conditions are met by an economy in which compute **is** short where financing **is** shut.

## PROVED

- `one_outcome_short_shut`: the theorem for one economy, without the second start it was written for. Two outcomes in one band with the same split and
  the same path of compute are the same.
- `short_and_shut_witness`: yearly numbers, two households of unlike size, a levy of 1% or 2% by the toss of a coin. At the first node compute earns a rent
  and financing is shut. There is an outcome, and every other one in its band with the same path of compute is the same.

## Limits

- Short and shut meet at the **first node only** in the witness. A later shut node with short compute is covered by the theorem, and not shown here.
- The path of compute is the same by hypothesis. The vote on new compute need not settle it: it can end in two ways, on two dates
  (`CoreTwoAnswers`) and with no last date (`CoreTwoAnswersForever`).
- People are in proportion: one patience, one curvature, first claims in proportion to labour. `CoreOneWhenUnlike` has two cases in which they differ.
-/

namespace CoreShortAndShut

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopLongShare CompleteLoopWitness CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteMarket CompleteLoopOneOutcome CompleteLoopOutcomes CrraGeneralSigma CorePriceWhenShut
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par)
open CorePartPrices (eatN)
open CoreForgetsStart (kN_ich Two one_outcome_with_closures)

/-- **One outcome, short compute and closures included (PROVED).** Two outcomes of one economy in one band, with the same split and the same path of
compute, are the same. Compute may be short at any node, and financing may shut, at most `k` times in a row. -/
theorem one_outcome_short_shut {S : Type*} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    {W : VInf S I κ J} [W.Plain] [Nonempty S] [Nonempty I] {lbar c m0 M cT e : ℝ} {k : ℕ} {z z' : Plan (IHist S)} {a a' : I → IHist S → ℝ}
    (h : Setting W lbar k c z a m0 M cT) (h' : Setting W lbar k c z' a' m0 M cT) (hK : m0 ≤ W.P.K0 ∧ W.P.K0 ≤ M)
    (hC : cT ≤ capTot W.P) (he0 : 0 ≤ e) (he : Falls W.prod e)
    (hbig : W.prod.γ < (W.prod.α + W.prod.γ - W.thi * lbar) * e) (hs : ∀ n, z n 2 = z' n 2) (hp : ∀ n, z n 1 = z' n 1) :
    a = a' ∧ (∀ n, z n 0 = z' n 0) ∧ ∀ j n, eatN W c z a j n = eatN W c z' a' j n :=
  one_outcome_with_closures ⟨h, h', hK.1, hK.2, hK.1, hK.2, hC, hs, hp⟩ he0 he hbig

section Example

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopRepairInfinite

/-- The two households of `CompleteLoopOutcomes.sizesW`, with financing shut at the first date and open after it. -/
noncomputable def shutW : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { sizesD with
    lam := sizesW.lam
    kap := fun n => if n.1 = 0 then 0 else 1
    pr := sizesW.pr }

instance : shutW.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem shutW_ok : InfOK shutW (1 / 50) 1 where
  lam_nonneg := sizesW_ok.lam_nonneg
  lam_le := sizesW_ok.lam_le
  open_or := fun n => by
    show (if n.1 = 0 then (0 : ℝ) else 1) = 0 ∨ (if n.1 = 0 then (0 : ℝ) else 1) = 1
    split_ifs <;> simp
  rows := fun n => by
    by_cases h : n.1 = 0
    · obtain ⟨t, v⟩ := n
      obtain rfl : t = 0 := h
      rw [row_eq]
      unfold rowBefore
      rw [show (itree Bool).par ⟨0, v⟩ = none from rfl]
      split_ifs <;> simp
    · rw [row_eq, ite_eq_left (show shutW.kap n = 1 from ite_eq_right h)]; exact zero_le_one
  pr_pos := sizesW_ok.pr_pos
  pr_root := sizesW_ok.pr_root
  pr_sum := sizesW_ok.pr_sum

/-- **Witness: short compute and shut financing at one node (PROVED, non-vacuity).** Yearly numbers, real shocks, two households of unlike size. Short and
shut meet at the **first node only**: financing is shut there, compute earns a rent there, and financing is open after it. There is an outcome in a band.
Every other outcome in that band with the same path of compute has the same claims, capital and consumption at every node. -/
theorem short_and_shut_witness : ∃ (c m0 M cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    0 < c ∧ Setting shutW (1 / 50) 1 c z a m0 M cT ∧
      shutW.kap ⟨0, Fin.elim0⟩ = 0 ∧ 0 < rnN (shutW.full c) plain z ⟨0, Fin.elim0⟩ ∧
      shutW.lam (ich ⟨0, Fin.elim0⟩ true) ≠ shutW.lam (ich ⟨0, Fin.elim0⟩ false) ∧
      ∀ z' a', Setting shutW (1 / 50) 1 c z' a' m0 M cT → (∀ n, z n 1 = z' n 1) →
        a = a' ∧ (∀ n, z n 0 = z' n 0) ∧ ∀ j n, eatN shutW c z a j n = eatN shutW c z' a' j n := by
  have b : VoteBase shutW.toVData (1 / 50) := sizesD_base
  have ho := shutW_ok
  have hℓ : ∀ j, 0 < shutW.ℓ j := fun j => by
    show 0 < (![3 / 4, 1 / 4] : Fin 2 → ℝ) j
    fin_cases j <;> norm_num
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ :=
    vote_equilibrium_no_last_date (W := shutW) b ho fun j => Or.inl (hℓ j)
  have hl := fun n => links_of_vote b ho.lam_nonneg ho.lam_le hv h1 h2 h3 (fun n => (h4 n).1) hfull hzB n
  have hA : InProportion shutW.toVData := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have hS : Setting shutW (1 / 50) 1 c z a (min m0 shutW.P.K0) M (min c (capTot shutW.P)) :=
    { base := b, ok := ho, alike := hA, votes := hv, links := fun n => (hl n).1
      m0_pos := lt_min h1 b.reg.K0_pos, cT_pos := lt_min h2 (capTot_pos b.reg)
      band := fun n => ⟨(min_le_left _ _).trans (h3 n).1, by
        have h5 := (hl (ich n true)).2
        rwa [kN_ich] at h5⟩
      cap := fun n => (min_le_left _ _).trans (h4 n).1, rent_only := rfl }
  have hreg : Regular (twinP (1 / 4)) := twinP_regular (by norm_num)
  have eα : (twinP (1 / 4)).α = 33 / 100 := by norm_num [twinP, scarceP, ordP]
  have eγ : (twinP (1 / 4)).γ = 1 / 20 := by norm_num [twinP, scarceP, ordP]
  refine ⟨c, _, M, _, z, a, h2, hS, rfl, ?_, ?_, fun z' a' h' hz => ?_⟩
  · have h5 := CompleteLoopVoteTreeWitness.year_start
    show 0 < CompleteLoopVoteEconomy.rentC (twinP (1 / 4)) (capTot (twinP (1 / 4))) (twinP (1 / 4)).K0
    have e1 : capTot (twinP (1 / 4)) = 1 / 4 := by simp [capTot, twinP]
    have e2 : (twinP (1 / 4)).K0 = 64 := by norm_num [twinP, scarceP, ordP, witY]
    rw [e1, e2]
    have h6 := h5.2.1
    rw [h5.1] at h6
    exact h6
  · have e : ∀ m, shutW.lam m = if (ihl m).head? = some true then (1 / 50 : ℝ) else 1 / 100 := fun _ => rfl
    rw [e, e, ihl_ich, ihl_ich]
    norm_num
  · refine one_outcome_short_shut hS h' ⟨min_le_right _ _, (hl ⟨0, Fin.elim0⟩).2⟩ (min_le_right _ _)
      (e := 1 - CompleteLoopJoins.theta (twinP (1 / 4))) ?_ (fixedL_falls hreg (by rw [eα, eγ]; norm_num)) ?_ (fun n => ?_) hz
    · unfold CompleteLoopJoins.theta; rw [eα, eγ]; norm_num
    · show (twinP (1 / 4)).γ < ((twinP (1 / 4)).α + (twinP (1 / 4)).γ - 1 / 2 * (1 / 50)) * _
      unfold CompleteLoopJoins.theta; rw [eα, eγ]; norm_num
    · have e : ∀ {z : Plan (IHist Bool)} {a}, shutW.VoteEq c z a → z n 2 = 1 / 2 := fun h =>
        le_antisymm (h.split_mem n).2 (h.split_mem n).1
      rw [e hv, e h'.votes]

end Example

end CoreShortAndShut

#print axioms CoreShortAndShut.one_outcome_short_shut
#print axioms CoreShortAndShut.shutW_ok
#print axioms CoreShortAndShut.short_and_shut_witness
