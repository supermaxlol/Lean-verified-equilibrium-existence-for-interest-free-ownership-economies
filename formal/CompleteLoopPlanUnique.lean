/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeCut

/-!
# A best plan with no last date is unique

- PROVED `plan_unique`: at given returns, incomes, closures and positive chances, two plans
  that keep the limits, consume a positive amount everywhere and catch up with
  every plan that does are the same plan. Utility is CRRA and strictly concave, so
  at a node where they consume different amounts half of each would be better, by
  an amount that later dates never take back.
- PROVED `vote_plans_unique`: two vote equilibria with the same votes, capital and
  capacity at every node have the same claims for every household.

This is about one household at given numbers. It does not say that the numbers
themselves are the only ones possible.
-/

namespace CompleteLoopPlanUnique

open Finset Filter
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTreeCut CrraGeneralSigma
open CompleteLoopTreeRangeInfinite (crraE crraE_eq)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Fintype S]

omit [Fintype I] [DecidableEq I] in
/-- **Two best plans are the same plan (PROVED).** Both keep the limits, consume a
positive amount, and catch up with every plan that does. Then they agree at
every node: at the first node where they differ, half of each would be
better. -/
theorem plan_unique {E : TreeEcon (IHist S) I} {σ : ℝ} (hσ : 0 < σ)
    (hσ1 : σ ≠ 1) {r : IHist S → ℝ} {y : I → IHist S → ℝ} {j : I} (hu : E.u j = crraE σ)
    (hπ : ∀ n, 0 < E.π j n) {p q : IHist S → ℝ} (hp : Limits E j p) (hq : Limits E j q)
    (hpc : ∀ n, 0 < cN E r y j p n) (hqc : ∀ n, 0 < cN E r y j q n)
    (hpb : ∀ b, Limits E j b → (∀ n, 0 < cN E r y j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
      valN (atNum E r y) 0 j b N ≤ valN (atNum E r y) 0 j p N + ε)
    (hqb : ∀ b, Limits E j b → (∀ n, 0 < cN E r y j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
      valN (atNum E r y) 0 j b N ≤ valN (atNum E r y) 0 j q N + ε) : p = q := by
  have hval : ∀ b, (∀ n, 0 < cN E r y j b n) → ∀ N, valN (atNum E r y) 0 j b N
      = dsum N fun n => E.π j n * crraUtility σ (cN E r y j b n) := fun b hb N =>
    dsum_congr fun n _ => by
      show E.π j n * E.u j (cN E r y j b n) = _
      rw [hu, crraE_eq (hb n)]
  -- consumption is the same at every node
  have hcc : ∀ n, cN E r y j p n = cN E r y j q n := by
    intro n
    by_contra hne
    set b : IHist S → ℝ := fun m => p m + 1 / 2 * (q m - p m) with hb
    have hcb : ∀ m, cN E r y j b m = 1 / 2 * cN E r y j p m + 1 / 2 * cN E r y j q m := fun m => by
      rw [hb, cN_mix]; unfold dir cN; ring
    have hbc : ∀ m, 0 < cN E r y j b m := fun m => by
      rw [hcb]; linarith [hpc m, hqc m]
    have hbl : Limits E j b := limits_mix hp hq (by norm_num) (by norm_num)
    have hsc := CompleteLoopTreeRange.crra_sconc hσ hσ1
    have hle : ∀ m, 1 / 2 * crraUtility σ (cN E r y j p m) + 1 / 2 * crraUtility σ (cN E r y j q m)
        ≤ crraUtility σ (cN E r y j b m) := fun m => by
      have := hsc.concaveOn.2 (hpc m) (hqc m) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      rw [hcb]; exact this
    have hlt : 1 / 2 * crraUtility σ (cN E r y j p n) + 1 / 2 * crraUtility σ (cN E r y j q n)
        < crraUtility σ (cN E r y j b n) := by
      have := hsc.2 (hpc n) (hqc n) hne (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      rw [hcb]; exact this
    set η := E.π j n * (crraUtility σ (cN E r y j b n)
      - (1 / 2 * crraUtility σ (cN E r y j p n) + 1 / 2 * crraUtility σ (cN E r y j q n))) with hη
    have hη0 : 0 < η := mul_pos (hπ n) (by linarith)
    obtain ⟨N, h1, h2, h3⟩ := ((hpb b hbl hbc (η / 3) (by linarith)).and
      ((hqb p hp hpc (η / 3) (by linarith)).and (eventually_gt_atTop n.1))).exists
    rw [hval _ hbc, hval _ hpc] at h1
    rw [hval _ hpc, hval _ hqc] at h2
    -- the gain at `n` is kept in the sum
    have h4 : η ≤ dsum N fun m => E.π j m * crraUtility σ (cN E r y j b m)
        - (1 / 2 * (E.π j m * crraUtility σ (cN E r y j p m))
          + 1 / 2 * (E.π j m * crraUtility σ (cN E r y j q m))) := by
      have hnn : ∀ m, 0 ≤ E.π j m * crraUtility σ (cN E r y j b m)
        - (1 / 2 * (E.π j m * crraUtility σ (cN E r y j p m))
          + 1 / 2 * (E.π j m * crraUtility σ (cN E r y j q m))) := fun m => by
        have := mul_le_mul_of_nonneg_left (hle m) (hπ m).le
        linarith
      unfold dsum
      refine le_trans ?_ (single_le_sum (fun t _ => sum_nonneg fun h _ => hnn ⟨t, h⟩)
        (mem_range.2 h3))
      refine le_trans (le_of_eq ?_) (single_le_sum (fun h _ => hnn ⟨n.1, h⟩) (mem_univ n.2))
      rw [hη]; ring
    have h5 : (dsum N fun m => E.π j m * crraUtility σ (cN E r y j b m)
        - (1 / 2 * (E.π j m * crraUtility σ (cN E r y j p m))
          + 1 / 2 * (E.π j m * crraUtility σ (cN E r y j q m))))
        = (dsum N fun m => E.π j m * crraUtility σ (cN E r y j b m))
          - (1 / 2 * (dsum N fun m => E.π j m * crraUtility σ (cN E r y j p m))
            + 1 / 2 * dsum N fun m => E.π j m * crraUtility σ (cN E r y j q m)) := by
      unfold dsum
      simp only [sum_sub_distrib, sum_add_distrib, mul_sum]
    rw [h5] at h4
    linarith
  funext n
  refine E.tr.induction (fun n => p n = q n) (fun n hn => ?_) (fun n m hn hm => ?_) n
  · have h1 := hcc n
    have h2 : ain E j p n = ain E j q n := by unfold ain; rw [hn]
    unfold cN at h1; rw [h2] at h1; linarith
  · have h1 := hcc n
    have h2 : ain E j p n = ain E j q n := by unfold ain; rw [hn]; exact hm
    unfold cN at h1; rw [h2] at h1; linarith

/-- **The votes and the stocks fix every household's claims (PROVED).** -/
theorem vote_plans_unique {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) {z : Plan (IHist S)} {a a' : I → IHist S → ℝ} (h : W.VoteEq c z a)
    (h' : W.VoteEq c z a') : a = a' := by
  funext j
  have h1 := b.σ_gt_one j
  exact plan_unique (E := W.house c) (σ := W.σ j) (by linarith) (by linarith) (j := j)
    (r := W.r c z) (y := W.y c z) rfl
    (fun n => mul_pos (pow_pos (b.reg.β_pos j) _) (ho.pr_pos n)) (h.limits j) (h'.limits j)
    (h.pos j) (h'.pos j) (h.best j) (h'.best j)

end CompleteLoopPlanUnique

#print axioms CompleteLoopPlanUnique.plan_unique
#print axioms CompleteLoopPlanUnique.vote_plans_unique
