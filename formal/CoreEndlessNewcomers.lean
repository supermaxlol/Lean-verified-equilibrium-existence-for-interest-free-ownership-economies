/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreNewcomers

/-!
# Newcomers without end: what labour adding up allows and forbids

`CoreNewcomers.births_loop` (**PROVED**, on main) lets finitely many people join
with work and no claims. Its stated limit is that endlessly many newcomers stay
**OPEN**: the list of people is finite, and `CoreNewcomers.Joins.able` gives each
joiner a fixed positive amount of labour for ever, while labour adds up to one
(`CoreNewcomers.Joins.sum`).

This file settles the labour side of that limit, and no more.

## Results

- `present_bound` (**PROVED**): at any node, the number of people who are there
  with labour at least `l` each, times `l`, is at most one. It rests on
  `CoreNewcomers.Joins.sum` and `CoreNewcomers.Joins.nonneg` by name.
- `uniform_floor_NEGATIVE` (**PROVED**): so entry without end at one fixed
  positive labour floor is impossible. However many dates there are, some date
  would need more labour than there is. The floor must shrink from cohort to
  cohort (`floors_must_shrink`).
- `shrinking_shares` (**PROVED**, witness): shrinking floors are not ruled out
  by labour adding up. Shares `1/2, 1/4, 1/8, ...` are each positive and any
  finite number of them add up to at most one, so infinitely many newcomers
  can each hold a positive part of the work.
- `present_witness` (**PROVED**): `present_bound` applied to the yearly
  economy of `CoreNewcomers.joins_present`.

## Limits

- **PARTIAL / OPEN**: an equilibrium with endlessly many newcomers is not
  built here. The finite list of people, the capital band and the voters'
  weights in `CoreNewcomers` still stand in the way. What is proved is the
  exact labour boundary any such equilibrium must meet: floors shrink, and
  shrinking floors are consistent with labour adding up to one.
- Nothing here joins endless arrivals to steady growth (`CoreGrowth`), to
  families (`CoreFamilies`, where births without end are already proved
  inside a fixed family labour share), or to named sector stocks
  (`CoreSectors`).
-/

namespace CoreEndlessNewcomers

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopTreeCatch
  CrraGeneralSigma
open DatedJointExistence CompleteLoopProduction CompleteLoopRationed CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTreeBounds CompleteLoopVoteTreeCut CompleteLoopVoteMarket
open CoreNewcomers (Joins)

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable {W : VInf S I κ J} {A : I → IHist S → Prop} {lab : I → IHist S → ℝ}

/-- **How many people with a labour floor can be there (PROVED).** If `G` is a
set of people each working at least `l` at node `n`, then `|G| * l ≤ 1`,
because labour adds up to one (`Joins.sum`) and nobody's labour is negative
(`Joins.nonneg`). -/
theorem present_bound (P : Joins W A lab) (n : IHist S) (G : Finset I) {l : ℝ}
    (hl : ∀ j ∈ G, l ≤ lab j n) : (G.card : ℝ) * l ≤ 1 := by
  have h1 : (G.card : ℝ) * l = ∑ _j ∈ G, l := by
    rw [sum_const, nsmul_eq_mul]
  have h2 : ∑ _j ∈ G, l ≤ ∑ j ∈ G, lab j n := sum_le_sum hl
  have h3 : ∑ j ∈ G, lab j n ≤ ∑ j, lab j n :=
    sum_le_sum_of_subset_of_nonneg (subset_univ G) fun j _ _ => P.nonneg j n
  rw [P.sum n] at h3
  linarith

/-- **NEGATIVE: entry without end at a fixed labour floor (PROVED).** For any
floor `l > 0` there is a number of newcomers that cannot all be there at one
node working at least `l` each. So newcomers arriving at every date for ever,
each keeping at least one fixed positive amount of labour as
`CoreNewcomers.Joins.able` asks of each joiner, cannot fit in an economy whose
labour adds up to one. -/
theorem uniform_floor_NEGATIVE (P : Joins W A lab) (n : IHist S) {l : ℝ}
    (hl : 0 < l) :
    ¬ ∀ m : ℕ, ∃ G : Finset I, G.card = m ∧ ∀ j ∈ G, l ≤ lab j n := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / l)
  intro h
  obtain ⟨G, hcard, hlab⟩ := h m
  have hb := present_bound P n G hlab
  rw [hcard] at hb
  have hgt : (1 : ℝ) < (m : ℝ) * l := (div_lt_iff₀ hl).mp hm
  linarith

/-- **The floor must shrink (PROVED).** For any `l > 0`, past some number of
people who are there, at least one of them works less than `l`. Endless entry
is possible only with cohort floors tending to zero. -/
theorem floors_must_shrink (P : Joins W A lab) (n : IHist S) {l : ℝ}
    (hl : 0 < l) :
    ∃ m : ℕ, ∀ G : Finset I, G.card = m → ∃ j ∈ G, lab j n < l := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / l)
  refine ⟨m, fun G hcard => ?_⟩
  by_contra hcon
  push Not at hcon
  have hb := present_bound P n G hcon
  rw [hcard] at hb
  have hgt : (1 : ℝ) < (m : ℝ) * l := (div_lt_iff₀ hl).mp hm
  linarith

/-- **Witness: shrinking shares fit (PROVED).** The shares
`1/2, 1/4, 1/8, ...` are each positive, and the first `m` of them add up to
`1 - (1/2)^m`, so never more than all the labour there is. Labour adding up
does not by itself forbid newcomers without end; it forbids a fixed floor. -/
theorem shrinking_shares (m : ℕ) :
    (∀ j : ℕ, 0 < (1 / 2 : ℝ) ^ (j + 1)) ∧
      ∑ j ∈ range m, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ m ∧
      ∑ j ∈ range m, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
  have hsum : ∑ j ∈ range m, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  refine ⟨fun j => by positivity, hsum, ?_⟩
  rw [hsum]
  have : (0 : ℝ) ≤ (1 / 2) ^ m := by positivity
  linarith

/-- **Witness (PROVED).** `present_bound` at the yearly economy of
`CoreNewcomers.joins_present`: person `0`, who is there from the start and
always works at least half, fits in labour adding up to one. -/
theorem present_witness (n : IHist Bool) :
    (({0} : Finset (Fin 2)).card : ℝ) * (1 / 2) ≤ 1 := by
  refine present_bound CoreNewcomers.joins_present n {0} ?_
  intro j hj
  rw [mem_singleton] at hj
  subst hj
  unfold CoreNewcomers.labN
  split_ifs <;> norm_num [Matrix.cons_val_zero]

end CoreEndlessNewcomers

#print axioms CoreEndlessNewcomers.present_bound
#print axioms CoreEndlessNewcomers.uniform_floor_NEGATIVE
#print axioms CoreEndlessNewcomers.floors_must_shrink
#print axioms CoreEndlessNewcomers.shrinking_shares
#print axioms CoreEndlessNewcomers.present_witness
