/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOutcomes

/-!
# One outcome or many: the exact edges of the three open cases

`CompleteLoopOutcomes` leaves three things open: one outcome when people
differ with the split fixed, one outcome when compute is short and
financing closes, and two answers in the vote on new compute. This file
does not close any of them. It proves, for each, the exact point where the
existing proof stops, so the open part is named and not hidden.

## PROVED

- `root_share_differs` (people differ): the proof of
  `CompleteLoopOneOutcome.one_outcome` reads every household's claims as
  its part of labour times capital (`alike_share`). At the first node that
  reading is `x0 j = ℓ j`. A household that starts with a part of claims
  unlike its part of labour does not satisfy it there, so that proof does
  not extend by the same step. Whether another proof gives one outcome
  when people differ, the split is fixed and nobody can move it, is
  **OPEN**, as `CompleteLoopOutcomes` states.
- `closed_node_one_sided` (compute short, financing closes): the proof of
  `CompleteLoopOutcomes.same_compute_same_outcome` uses saving right at
  the margin (`euler_tree`), which needs financing open. At a closed node
  where a household already carries out all the undepreciated claims it
  brought in, every plan that keeps the limits and changes nothing before
  that node carries out no more there. Saving can only move one way, so
  the margin gives an inequality, not the equality `never_apart` uses.
  One outcome with compute short and financing closing is **OPEN**.
- `invest_share_irrelevant` and `no_gain_from_share` (two answers in the
  vote on new compute): when the most useful investment is already the
  first call on the rent (`topN = baseN`), there is nothing to choose.
  Every voted share invests the same, incomes under every share are the
  incomes in force, and no household gains from another share. So two
  answers that differ in what is built need a node with `baseN < topN`,
  where the voter counts the next dates' incomes and not the compute left
  after them. Whether the vote can then end in two ways is **OPEN**.

## NEGATIVE

- Each theorem above is the NEGATIVE for its case, dropping one named
  condition: proportion at the root, financing open at the node, and
  something to choose between (`baseN < topN`). No witness economy for the
  three open cases is claimed.
-/

namespace CompleteLoopUniqueEdges

open Finset Filter
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopLongShare CompleteLoopRationed
  CompleteLoopWitness CompleteLoopOneOutcome CompleteLoopOutcomes CrraGeneralSigma

universe u

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **A household out of proportion at the first node (PROVED).** Its claims
brought into a first node are not its part of labour times first capital.
This is the step `alike_share` needs and people who differ do not give. -/
theorem root_share_differs {V : VTree Nd I κ J} {n : Nd} (hn : V.tr.par n = none)
    {j : I} (h : V.x0 j ≠ V.ℓ j) (hK : 0 < V.P.K0) (a : Nd → ℝ) :
    ain (frame V fun j => crraUtility (V.σ j)) j a n ≠ V.ℓ j * V.P.K0 := by
  have e : ain (frame V fun j => crraUtility (V.σ j)) j a n = V.x0 j * V.P.K0 := by
    unfold ain
    rw [show (frame V fun j => crraUtility (V.σ j)).tr.par n = none from hn]
    rfl
  rw [e]
  exact fun h1 => h (mul_right_cancel₀ hK.ne' h1)

/-- **At a closed node saving moves one way only (PROVED).** A household
that already carries out all the undepreciated claims it brought in cannot
carry out more under any plan that keeps the limits and agrees with its
plan before that node. The margin condition there is an inequality. -/
theorem closed_node_one_sided {E : TreeEcon Nd I} {j : I} {a p : Nd → ℝ} {n : Nd}
    (hp : Limits E j p) (hκ : E.κ n = 0)
    (ha : a n = (1 - E.dep) * ain E j a n)
    (hout : ∀ m, m ≠ n → p m = a m) (hn : ∀ m, E.tr.par n = some m → m ≠ n) :
    p n ≤ a n := by
  have e : ain E j p n = ain E j a n := by
    unfold ain
    rcases hm : E.tr.par n with _ | m
    · rfl
    · exact hout m (hn m hm)
  have h1 := (hp n).2 hκ
  rw [e, ← ha] at h1
  exact h1

variable [Fintype Nd] {V : VTree Nd I κ J} {ρ : Nd → ℝ → ℝ} {z : Plan Nd}
  {a : I → Nd → ℝ} {n : Nd}

/-- **When there is nothing to choose, the voted share invests the same
(PROVED).** If the most useful investment is the first call on the rent,
every share of the useful investment builds the same compute. -/
theorem invest_share_irrelevant (h : topN V ρ z n = baseN V z n) (θ θ' : ℝ) :
    spN V ρ z n θ = spN V ρ z n θ' := by
  unfold spN
  split_ifs with hin
  · rw [h]; ring
  · rfl

/-- **Incomes under another share are the incomes in force (PROVED)**, when
there is nothing to choose at that node. -/
theorem yInv_eq_nums (h : topN V ρ z n = baseN V z n) (θ : ℝ) (j : I) (k : Nd) :
    yInv V ρ z a n θ j k = (nums V ρ z).2 j k := by
  have h1 : spN V ρ z n θ = iN V ρ z n :=
    invest_share_irrelevant h θ (z n 3)
  have h2 : capTh V ρ z n θ = capTh V ρ z n (z n 3) := by
    unfold capTh
    rw [invest_share_irrelevant h θ (z n 3)]
  unfold yInv
  rw [h1, h2]
  simp

/-- **No household gains from another investment share (PROVED)**, in a vote
equilibrium at a node where there is nothing to choose. Two answers in the
vote on new compute that differ in what is built need `baseN < topN`
somewhere; that case stays open. -/
theorem no_gain_from_share (hv : VoteEq V ρ z a) (h : topN V ρ z n = baseN V z n)
    (θ : ℝ) (i : I) :
    ¬ Gains V a i n (nums V ρ z).1 (nums V ρ z).2 (yInv V ρ z a n θ) := by
  rintro ⟨b, hb, -, hpos, hgain⟩
  have e : yInv V ρ z a n θ = (nums V ρ z).2 :=
    funext fun j => funext fun k => yInv_eq_nums h θ j k
  rw [e] at hgain hpos
  exact absurd hgain (not_lt.2 ((hv.best i).2.2 b hb hpos))

end CompleteLoopUniqueEdges

#print axioms CompleteLoopUniqueEdges.root_share_differs
#print axioms CompleteLoopUniqueEdges.closed_node_one_sided
#print axioms CompleteLoopUniqueEdges.invest_share_irrelevant
#print axioms CompleteLoopUniqueEdges.yInv_eq_nums
#print axioms CompleteLoopUniqueEdges.no_gain_from_share
