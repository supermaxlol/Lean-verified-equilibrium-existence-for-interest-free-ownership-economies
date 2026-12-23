/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeJoin
import CompleteLoopVoteTreeOwners

/-!
# Owners who never work, towards no last date (PARTIAL)

The no-last-date theorem asks every household to have some labour (`hℓ` in
`CompleteLoopVoteTreeJoin.complete_no_last_date`). Owners who never work are
covered on finite trees (`CompleteLoopVoteTreeOwners.owners_witness`), with a
consumption floor that ignores the length of the tree under the patience
condition `β (1 - δ) ^ (1 - σ) < 1`
(`CompleteLoopVoteTreeOwners.owners_floor`). Workers have the length-free
floor `CompleteLoopVoteTreeBounds.cLow` from income from work.

This file fits those two floors together.

- `unified_floor` (**PROVED**, subject to CI): if every household either has
  some labour, or starts with some claims and meets the owner's patience
  condition, then one consumption floor per household, depending only on the
  date and the chance of the node and not on the length of the tree, bounds
  consumption in every vote equilibrium in the band on every finite tree.
  Existence and node bounds on every finite tree come with it, from
  `votes_consumption_floor`.
- `yLow_zero_of_no_labour` (**PROVED**): the income floor the present limit
  route feeds to the family theorem is exactly zero for a household with no
  labour, so that route cannot be applied by weakening `hℓ` alone. The
  remaining step is a family/limit theorem whose lower bound is a reference
  consumption floor with summable weighted utility, in place of a positive
  income floor. That step is **OPEN**; no-last-date existence with
  never-working owners is not claimed here.
- `owners_inf_witness` (**PROVED**): the yearly owner economy meets the
  unified condition, its owner has no labour, and the unified floor applies.
- `no_means_inf_NEGATIVE` is reused from the join file: dropping means
  altogether leaves no equilibrium with no last date.

## Limits

- The owner's patience condition is the strong one of `owners_floor`, read at
  the worst return `1 - δ`. At patience `0.96`, depreciation `0.08` and
  curvature two it fails; whether a length-free floor holds there is OPEN.
- The tree in `unified_floor` is finite. The limit step named above is the
  exact remaining gap.
-/

namespace CompleteLoopVoteTreeOwnersInf

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeRange CompleteLoopVoteTreeBounds CompleteLoopVoteTreeOwners
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma

universe w

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- A household is covered by one of the two length-free floors: some labour,
or some starting claims and patience low enough that consuming a fixed part
of the claims at each date is worth a finite amount. -/
def Covered {D : VData I κ J} (j : I) : Prop :=
  0 < D.ℓ j ∨ (0 < D.x0 j ∧ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)

/-- **The two floors fit together (PROVED).** One set of levels and one
consumption floor per household serve every finite tree, for workers and for
owners who never work alike. The floor depends on the date and the chance of
the node only, never on the length of the tree. -/
theorem unified_floor [Nonempty I] {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (k : ℕ) (hcov : ∀ j, Covered (D := D) j) :
    ∃ m0 M c cT ch, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ c ≤ cT ∧
      ∃ f : I → ℕ → ℝ → ℝ, (∀ j t p, 0 < p → 0 < f j t p) ∧
        ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J),
          V.toVData = D → V.cl = (fun _ => cT) → TreeOK V.tr V.lam V.kap V.pr lbar k →
          ∑ n ∈ univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1 →
          VHypT V lbar M ch (fun _ => m0) ∧
          (∃ z a, VoteEq V plain z a ∧ Slopes V plain z a ∧
            ∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
          ∀ z a, VoteEq V plain z a →
            (∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
            ∀ j n, f j (V.tr.rank n) (V.pr n) ≤ CompleteLoopVoteTreeChain.cons V z a j n ∧
              NodeBounds V lbar m0 M c ch z a n := by
  obtain ⟨m0, M, c, cT, ch, h1, h2, h3, h4, h5, h6, hV⟩ := votes_consumption_floor.{w} b k
  -- one floor per household, from labour or from claims
  have hf : ∀ j, ∃ f : ℕ → ℝ → ℝ, (∀ t p, 0 < p → 0 < f t p) ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J),
        V.toVData = D → V.cl = (fun _ => cT) → TreeOK V.tr V.lam V.kap V.pr lbar k →
        ∑ n ∈ univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1 →
        ∀ z a, VoteEq V plain z a →
          (∀ n, CompleteLoopVoteTree.Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) →
          ∀ n, f (V.tr.rank n) (V.pr n) ≤ CompleteLoopVoteTreeChain.cons V z a j n := by
    intro j
    rcases hcov j with hℓ | ⟨hx, hβ⟩
    · refine ⟨fun t p => cLow (D.σ j) (D.P.β j) (yLow D lbar m0 c j) t p,
        fun t p hp => cLow_pos (b.reg.β_pos j) (b.β_lt_one j) (h6 j hℓ) hp t, ?_⟩
      intro Nd _ _ V hVD hcl hok hroot z a hv hr n
      have hnb := (hV Nd V hVD hcl hok hroot).2.2 z a hv hr n
      have hcons := (hnb.consumption j).1
      subst hVD
      exact hcons
    · obtain ⟨f, hf0, hf⟩ := owners_floor.{w} b hx hβ
      refine ⟨f, hf0, fun Nd _ _ V hVD hcl hok hroot z a hv hr n => ?_⟩
      exact hf Nd V M ch (fun _ => m0) hVD (hV Nd V hVD hcl hok hroot).1
        hok.pr_sum hroot z a hv hr n
  choose f hf0 hfb using hf
  refine ⟨m0, M, c, cT, ch, h1, h2, h3, h4, h5, f, hf0, fun Nd _ _ V hVD hcl hok hroot => ?_⟩
  obtain ⟨hyp, hex, hnb⟩ := hV Nd V hVD hcl hok hroot
  exact ⟨hyp, hex, fun z a hv hr j n =>
    ⟨hfb j Nd V hVD hcl hok hroot z a hv hr n, hnb z a hv hr n⟩⟩

/-- **The present limit route cannot take an owner (PROVED).** The income
floor `yLow` that `cuts_finEq` and `fam_hyp` need above zero is exactly zero
when labour is zero. Weakening `hℓ` in the no-last-date theorem therefore
needs the family theorem to accept a consumption floor from claims, with
summable weighted utility, instead of a positive income floor. -/
theorem yLow_zero_of_no_labour {D : VData I κ J} {lbar m0 c : ℝ} {j : I}
    (hℓ : D.ℓ j = 0) : yLow D lbar m0 c j = 0 := by
  unfold yLow; rw [hℓ, zero_mul]

theorem no_income_floor_NEGATIVE {D : VData I κ J} {lbar m0 c : ℝ} {j : I}
    (hℓ : D.ℓ j = 0) : ¬ 0 < yLow D lbar m0 c j := by
  rw [yLow_zero_of_no_labour hℓ]; exact lt_irrefl 0

/-- **Witness (PROVED).** In the yearly owner economy the second household
owns all claims, has no labour, meets the owner's patience condition, and
the unified length-free floor applies to both households. -/
theorem owners_inf_witness :
    ∃ m0 M c cT ch : ℝ, 0 < m0 ∧ 0 < c ∧
      ∃ f : Fin 2 → ℕ → ℝ → ℝ, (∀ j t p, 0 < p → 0 < f j t p) ∧
        ∀ (Nd : Type) [Fintype Nd] [DecidableEq Nd]
          (V : VTree Nd (Fin 2) (Fin 1) (Fin 1)),
          V.toVData = CompleteLoopVoteTreeHours.hoursD ownG ![0, 1] (1 / 5) 100 0 1
              VotingRulesOnMenu.majorityRule →
          V.cl = (fun _ => cT) → TreeOK V.tr V.lam V.kap V.pr (1 / 50) 1 →
          ∑ n ∈ univ.filter (fun n => V.tr.par n = none), V.pr n ≤ 1 →
          ∃ z a, VoteEq V plain z a ∧
            ∀ j n, f j (V.tr.rank n) (V.pr n)
              ≤ CompleteLoopVoteTreeChain.cons V z a j n := by
  have b := CompleteLoopVoteTreeHours.hours_base ownG_base
  have hδ : CompleteLoopTreeRangeWitness.scarceP.δ = 2 / 25 := by
    norm_num [CompleteLoopTreeRangeWitness.scarceP, CompleteLoopCapitalRange.ordP]
  have hc : (47 / 50 : ℝ)
      * (1 - CompleteLoopTreeRangeWitness.scarceP.δ) ^ (1 - 3 / 2 : ℝ) < 1 := by
    rw [hδ, show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hcov : ∀ j, Covered (D := CompleteLoopVoteTreeHours.hoursD ownG ![0, 1] (1 / 5)
      100 0 1 VotingRulesOnMenu.majorityRule) j := by
    intro j
    fin_cases j
    · left
      show 0 < CompleteLoopHours.ell ownG 0
      unfold CompleteLoopHours.ell
      exact div_pos (CompleteLoopHours.eff_pos ownG_base.hreg (by norm_num [ownG]))
        (CompleteLoopHours.Th_pos ownG_base.hreg)
    · right
      refine ⟨by show (0 : ℝ) < ![0, 1] 1; norm_num, ?_⟩
      have hβ : CompleteLoopTreeRangeWitness.scarceP.β 1 = 47 / 50 := by
        norm_num [CompleteLoopTreeRangeWitness.scarceP, CompleteLoopCapitalRange.ordP]
      show CompleteLoopTreeRangeWitness.scarceP.β 1
        * (1 - CompleteLoopTreeRangeWitness.scarceP.δ) ^ (1 - 3 / 2 : ℝ) < 1
      rw [hβ]; exact hc
  obtain ⟨m0, M, c, cT, ch, h1, -, -, h4, -, f, hf0, h⟩ := unified_floor b 1 hcov
  refine ⟨m0, M, c, cT, ch, h1, h4, f, hf0, fun Nd _ _ V hVD hcl hok hroot => ?_⟩
  obtain ⟨-, ⟨z, a, hv, -, hr⟩, hfb⟩ := h Nd V hVD hcl hok hroot
  exact ⟨z, a, hv, fun j n => (hfb z a hv hr j n).1⟩

end CompleteLoopVoteTreeOwnersInf

#print axioms CompleteLoopVoteTreeOwnersInf.unified_floor
#print axioms CompleteLoopVoteTreeOwnersInf.yLow_zero_of_no_labour
#print axioms CompleteLoopVoteTreeOwnersInf.owners_inf_witness
