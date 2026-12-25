/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOutcomes

/-!
# A lot on the split, drawn once before the first date

The split of the levy between claims and wages is settled by a finite lot.
The lot is a finite set of splits, each on the ballot, fixed before any plan
is chosen. Read the draw as made once, before the first date. After the draw
is known, the economy runs with that split at every node.

- PROVED `lot_split`: under the conditions of
  `CompleteLoopOutcomes.unanimity_many`, namely `VoteBase`, `InfOK`, the
  condition `hj` on households that never work, and no group short of
  everybody decisive at any weights, there are bounds `m0`, `M`, `c` and
  `ch`, with `0 < m0` and `0 < c`, chosen before the draw is named in the
  statement, such that after every draw from the lot there is a vote
  equilibrium with that split at every node, capital carried out in
  `[m0, M]` at every node, and compute carried out in `[c, ch]` at every
  node. The same four bounds serve every draw. The plans may depend on the
  draw, because the plan existentials sit inside the statement for each
  draw.
- PROVED `lot_endpoints_witness`: the same for the lot made of the two ends
  of the ballot. This lot is not empty. It is a witness under the same
  conditions, not a new concrete economy.
- PROVED `lot_outside_NEGATIVE`: a split off the ballot is not the split of
  any vote equilibrium at every node. So the condition that every member of
  the lot lies in `[W.tlo, W.thi]` cannot simply be dropped.

## Limits

- The lot is drawn once, before the first date, and before the plans in the
  statement are chosen. Nothing here covers a lot drawn again at a later
  date, or a split redrawn after some histories and not others. That is
  **OPEN**.
- Nobody insures the draw. There is no plan chosen before the draw, no
  payment across draws, and no claim that consumption, claims or welfare
  are the same, close, or ordered across draws. Only the split, the vote
  equilibrium property, and the four bounds are claimed for each draw.
- No chance is put on the draws. The lot is a finite set, with no weights,
  no expectation, and no claim about which draw is likely.
- The voting condition is the unanimity condition of `unanimity_many`: no
  group short of everybody is decisive, at any weights. A rule under which
  not even everybody can carry a change meets that condition too.
- Households may differ in labour, claims, patience and curvature, within
  `VoteBase`, `InfOK` and `hj`. Those conditions are carried in full in
  `lot_split`. No label from `CompleteLoopOutcomes` is raised here.
-/

namespace CompleteLoopLot

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopLongShare CompleteLoopRationed
  CompleteLoopWitness CompleteLoopOneOutcome CompleteLoopAmendForever CrraGeneralSigma
  CompleteLoopOutcomes
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq dat dat_succ dsum_eq)

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] {W : VInf S I κ J} {lbar : ℝ} {k : ℕ}

/-- **A finite lot on the split, drawn once (PROVED).** Let the lot be a
finite set of splits, each in `[W.tlo, W.thi]`, fixed before the plans are
chosen. Under `VoteBase`, `InfOK`, `hj`, and the condition that no group
short of everybody is decisive at any weights, there are bounds `m0`, `M`,
`c` and `ch`, with `0 < m0` and `0 < c`, such that after every draw `τ`
from the lot there is a vote equilibrium with split `τ` at every node,
capital carried out in `[m0, M]` at every node, and compute carried out in
`[c, ch]` at every node. The bounds come before the draw in the statement,
so the same bounds serve every draw. The plans may depend on the draw. -/
theorem lot_split [W.Plain] [DecidableEq S] [Nonempty S] [Nonempty I] (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hU : ∀ x (L : Finset I), L ≠ univ → ¬ VotingPower.Decisive (W.rule.weights x) W.rule.quota L)
    (lot : Finset ℝ) (hlot : ∀ τ ∈ lot, τ ∈ Set.Icc W.tlo W.thi) :
    ∃ m0 M c ch : ℝ, 0 < m0 ∧ 0 < c ∧ ∀ τ ∈ lot,
      ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ), W.VoteEq c z a ∧ (∀ n, z n 2 = τ) ∧
        (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch := by
  obtain ⟨m0, M, c, ch, hm0, hc, hall⟩ := unanimity_many b ho hj hU
  exact ⟨m0, M, c, ch, hm0, hc, fun τ hτ => hall τ (hlot τ hτ)⟩

/-- **Witness: the lot of the two ends of the ballot (PROVED).** Under the
same conditions as `lot_split`, the lot `{W.tlo, W.thi}` has the same
property, with one set of bounds for both ends. This lot is not empty, so
the statement is not vacuous in the draw. It is not a concrete economy. -/
theorem lot_endpoints_witness [W.Plain] [DecidableEq S] [Nonempty S] [Nonempty I]
    (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1)
    (hU : ∀ x (L : Finset I), L ≠ univ → ¬ VotingPower.Decisive (W.rule.weights x) W.rule.quota L) :
    ∃ m0 M c ch : ℝ, 0 < m0 ∧ 0 < c ∧ ∀ τ ∈ ({W.tlo, W.thi} : Finset ℝ),
      ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ), W.VoteEq c z a ∧ (∀ n, z n 2 = τ) ∧
        (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ ∀ n, c ≤ z n 1 ∧ z n 1 ≤ ch := by
  refine lot_split b ho hj hU {W.tlo, W.thi} fun τ hτ => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl
  · exact ⟨le_rfl, b.tlo_le⟩
  · exact ⟨b.tlo_le, le_rfl⟩

/-- **NEGATIVE: a split off the ballot is no outcome (PROVED).** If `τ` is
not in `[W.tlo, W.thi]`, there are no plans that are a vote equilibrium
with split `τ` at every node, at any floor on compute. So a lot with a
member off the ballot cannot have the property in `lot_split` for that
member. -/
theorem lot_outside_NEGATIVE [W.Plain] {c τ : ℝ} (hτ : τ ∉ Set.Icc W.tlo W.thi) :
    ¬ ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ), W.VoteEq c z a ∧ ∀ n, z n 2 = τ := by
  rintro ⟨z, a, hv, hs⟩
  have hmem := hv.split_mem (⟨0, Fin.elim0⟩ : IHist S)
  rw [hs ⟨0, Fin.elim0⟩] at hmem
  rw [VInf.Plain.lo (W := W), VInf.Plain.hi (W := W)] at hmem
  exact hτ hmem

end CompleteLoopLot

#print axioms CompleteLoopLot.lot_split
#print axioms CompleteLoopLot.lot_endpoints_witness
#print axioms CompleteLoopLot.lot_outside_NEGATIVE
