/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOutcomes

/-!
# Groups planning together, and stability of a gap

Two questions beside the core. Can a group do better by planning together
than each household does alone? And when does a gap between two paths die
away, so the outcome is stable?

## PROVED

- `group_no_joint_gain`: in a vote equilibrium, at the returns and incomes
  in force, no nonempty group has every member gaining from a joint
  replan. Each plan is already best for its household at those numbers,
  so planning together at the same numbers gains nobody. A group that
  also moves the split or investment is the vote itself
  (`split_unbeaten`, `invest_unbeaten` in `VoteEq`), and a group that
  leaves together is `CompleteLoopGroupExit.group_exit`. A group that
  moves prices by its size, outside the vote, is **OPEN**.
- `group_transfer_sum`: transfers inside a group do not change what the
  group consumes in total at a node, when the group's claims brought in
  and carried out are unchanged in total. Planning together can move
  consumption between members; at given returns and incomes it cannot
  raise the total.
- `gap_dies`: stability criterion. If a nonnegative gap between two paths
  shrinks by a fixed part `q < 1` at every date, the gap goes to zero.
  The core does not yet give such a `q` for the capital gap between two
  equilibria: `CompleteLoopOutcomes.never_apart` gives the opposite
  movement for a consumption ratio, and long-run shares are in
  `CompleteLoopLongShare` and `CompleteLoopWhoKeeps`. Stability of the
  core equilibrium under a disturbed start is therefore **PARTIAL**:
  the criterion is proved, its hypothesis for the core is **OPEN**.

## NEGATIVE

- `gap_stays_NEGATIVE`: with `q = 1` a gap of one at every date meets the
  shrinking condition and does not die. The strict part `q < 1` cannot be
  dropped.
-/

namespace CompleteLoopGroupPlan

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopLongShare CompleteLoopRationed
  CompleteLoopWitness CompleteLoopOneOutcome CompleteLoopOutcomes CrraGeneralSigma

universe u

variable {Nd I κ J : Type*} [Fintype Nd] [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {V : VTree Nd I κ J} {ρ : Nd → ℝ → ℝ} {z : Plan Nd} {a : I → Nd → ℝ} {n : Nd}

/-- **No group gains by planning together at the numbers in force
(PROVED).** Every member of a nonempty group cannot gain at once from a
joint replan that leaves returns and incomes as they are. -/
theorem group_no_joint_gain (hv : VoteEq V ρ z a) {G : Finset I} (hG : G.Nonempty) :
    ¬ ∀ i ∈ G, Gains V a i n (nums V ρ z).1 (nums V ρ z).2 (nums V ρ z).2 := by
  intro h
  obtain ⟨i, hi⟩ := hG
  obtain ⟨b, hb, -, hpos, hgain⟩ := h i hi
  exact absurd hgain (not_lt.2 ((hv.best i).2.2 b hb hpos))

/-- **Transfers inside a group do not raise its total consumption
(PROVED)**, at given returns and incomes, when the group's claims brought
in and carried out are unchanged in total. -/
theorem group_transfer_sum {E : TreeEcon Nd I} {r : Nd → ℝ} {y : I → Nd → ℝ}
    {G : Finset I} {b : I → Nd → ℝ}
    (hin : ∑ i ∈ G, ain E i (b i) n = ∑ i ∈ G, ain E i (a i) n)
    (hout : ∑ i ∈ G, b i n = ∑ i ∈ G, a i n) :
    ∑ i ∈ G, cN E r y i (b i) n = ∑ i ∈ G, cN E r y i (a i) n := by
  unfold cN
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, hin, hout]

/-- **A gap that shrinks by a fixed part at every date dies (PROVED).**
This is the stability criterion; giving the part `q` for the core's
capital gap is open. -/
theorem gap_dies {d : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hd : ∀ t, 0 ≤ d t) (hstep : ∀ t, d (t + 1) ≤ q * d t) :
    Tendsto d atTop (𝓝 0) := by
  have hle : ∀ t, d t ≤ q ^ t * d 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc d (t + 1) ≤ q * d t := hstep t
        _ ≤ q * (q ^ t * d 0) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (t + 1) * d 0 := by rw [pow_succ]; ring
  refine squeeze_zero hd hle ?_
  have h1 : Tendsto (fun t : ℕ => q ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  simpa using h1.mul_const (d 0)

/-- **NEGATIVE: a gap that need not shrink need not die (PROVED).** With
`q = 1` the constant gap of one meets the condition and stays. -/
theorem gap_stays_NEGATIVE :
    (∀ t : ℕ, (1 : ℝ) ≤ 1 * 1) ∧ ¬ Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
  refine ⟨fun t => by norm_num, ?_⟩
  rw [tendsto_const_nhds_iff]
  norm_num

end CompleteLoopGroupPlan

#print axioms CompleteLoopGroupPlan.group_no_joint_gain
#print axioms CompleteLoopGroupPlan.group_transfer_sum
#print axioms CompleteLoopGroupPlan.gap_dies
#print axioms CompleteLoopGroupPlan.gap_stays_NEGATIVE
