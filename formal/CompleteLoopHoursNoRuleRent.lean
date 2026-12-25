/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursNoRule

/-!
# The compute cap when investment is more than the rent

`CompleteLoopHoursNoRule.no_rule_NEGATIVE` rules out, in its economy and
without a rule on the use of compute, a vote equilibrium with no last date
in which investment is paid from the rent and compute keeps its floor
(`Paid`). It leaves open an equilibrium with a floor in which more is
invested than compute earns. This file says exactly what such an equilibrium
would have to look like, and where the excess can come from.

## PROVED

- `invest_above_rent_necessary`: in that economy, every vote equilibrium
  whose compute keeps the floor `c` at every node invests more than the
  rent at some node. Investment above the rent is not merely not ruled out;
  with the floor kept, it is necessary.
- `above_rent_needs_floor_cost`: investment above the rent at a node needs
  the floor investment `baseN` itself to be above the rent there, and the
  voted share below one. The cap `topT` is at most the rent, so the excess
  never comes from the voted part above the floor.
- `spT_zero`, `spT_one`: at share zero investment is the floor investment;
  at share one it is the cap, which is at most the rent.
- `paid_of_floor_cost_le_rent`: if the floor investment is at most the rent
  at every node and the floor is kept, the equilibrium is `Paid`, so in the
  economy of `no_rule_NEGATIVE` there is none.

## Limits

- Whether an equilibrium with investment above the rent and a positive
  floor exists in that economy is still OPEN. This file proves it is the
  only shape left, not that it occurs.
- Who pays the excess over the rent, and whether households would vote for
  the share that leaves it in place, is not settled here.
- One economy, as in `CompleteLoopHoursNoRule`. Yearly numbers are OPEN.
-/

namespace CompleteLoopHoursNoRuleRent

open CompleteLoopVoteTree CompleteLoopHoursVoteTree CompleteLoopHoursNoRule
  CompleteLoopHoursVoteCut

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {T : Tech} {V : VTree Nd I κ J} {ρ : Nd → ℝ → ℝ} {z : Plan Nd}

/-- **The cap is at most the rent (PROVED).** -/
theorem topT_le_rent (n : Nd) : topT T V ρ z n ≤ rT T V ρ z n :=
  min_le_left _ _

/-- **At share zero, investment is the floor investment (PROVED).** -/
theorem spT_zero {n : Nd} (hi : Inner V n) : spT T V ρ z n 0 = baseN V z n := by
  unfold spT
  rw [ite_eq_left hi]
  ring

/-- **At share one, investment is the cap (PROVED).** -/
theorem spT_one {n : Nd} (hi : Inner V n) : spT T V ρ z n 1 = topT T V ρ z n := by
  unfold spT
  rw [ite_eq_left hi]
  ring

/-- **Investment above the rent needs the floor to cost more than the rent
(PROVED).** If the floor investment is at most the rent and the voted share
is in `[0, 1]`, investment is at most the rent. So investment above the
rent needs `baseN` above the rent and a share below one. -/
theorem above_rent_needs_floor_cost {n : Nd} (hi : Inner V n)
    (hθ : z n 3 ∈ Set.Icc (0 : ℝ) 1) (h : rT T V ρ z n < iT T V ρ z n) :
    rT T V ρ z n < baseN V z n ∧ z n 3 < 1 := by
  have htop := topT_le_rent (T := T) (V := V) (ρ := ρ) (z := z) n
  have hsp : iT T V ρ z n
      = baseN V z n + z n 3 * (topT T V ρ z n - baseN V z n) := by
    unfold iT spT
    exact ite_eq_left hi
  constructor
  · by_contra hb
    push Not at hb
    rw [hsp] at h
    nlinarith [hθ.1, hθ.2, htop, hb]
  · by_contra h1
    push Not at h1
    have : z n 3 = 1 := le_antisymm hθ.2 h1
    rw [hsp, this] at h
    simp at h
    linarith

/-- **Investment above the rent is necessary with the floor kept (PROVED).**
In the economy of `CompleteLoopHoursNoRule`, at its own labour market with
no rule on the use of compute, a vote equilibrium with no last date whose
compute keeps the floor `c` at every node invests more than the rent at
some node. This is `no_rule_NEGATIVE` read the other way: `Paid` fails, and
the floor half of `Paid` holds, so the rent half fails somewhere. -/
theorem invest_above_rent_necessary (c : ℝ) {z : Plan (CompleteLoopTreeInf.IHist Unit)}
    {a : Fin 2 → CompleteLoopTreeInf.IHist Unit → ℝ}
    (hv : VoteEqI (market noE) (omE noE) noW c z a)
    (hfloor : ∀ n, c ≤ z n 1) :
    ∃ n, rT (market noE) (noW.full c) plain z n
      < iT (market noE) (noW.full c) plain z n := by
  by_contra h
  push Not at h
  exact no_rule_NEGATIVE c ⟨z, a, hv, ⟨h, hfloor⟩⟩

/-- **If the floor never costs more than the rent, there is no such
equilibrium (PROVED).** Under that condition every equilibrium keeping the
floor is `Paid`, which `no_rule_NEGATIVE` rules out. So the excess over the
rent, where it occurs, is the floor's cost and nothing else. -/
theorem paid_of_floor_cost_le_rent (c : ℝ) {z : Plan (CompleteLoopTreeInf.IHist Unit)}
    {a : Fin 2 → CompleteLoopTreeInf.IHist Unit → ℝ}
    (hv : VoteEqI (market noE) (omE noE) noW c z a)
    (hfloor : ∀ n, c ≤ z n 1)
    (hbase : ∀ n, baseN (noW.full c) z n
      ≤ rT (market noE) (noW.full c) plain z n) : False := by
  obtain ⟨n, hn⟩ := invest_above_rent_necessary c hv hfloor
  by_cases hi : Inner (noW.full c) n
  · have hθ : z n 3 ∈ Set.Icc (0 : ℝ) 1 := hv.toAllocI.share_mem n
    exact absurd (above_rent_needs_floor_cost hi hθ hn).1 (not_lt.mpr (hbase n))
  · have h0 : iT (market noE) (noW.full c) plain z n = 0 := by
      unfold iT spT
      exact ite_eq_right hi
    rw [h0] at hn
    have hbase0 : baseN (noW.full c) z n ≤ 0 := (hbase n).trans hn.le
    unfold baseN at hbase0
    have hbc : (0:ℝ) < (noW.full c).bc := by
      show (0:ℝ) < 1 / 1000000
      norm_num
    have := mul_nonneg hbc.le (le_max_left (0:ℝ)
      ((noW.full c).cl n - (1 - (noW.full c).dc) * cap (noW.full c) z n))
    linarith [hn, hbase n]

end CompleteLoopHoursNoRuleRent

#print axioms CompleteLoopHoursNoRuleRent.topT_le_rent
#print axioms CompleteLoopHoursNoRuleRent.spT_zero
#print axioms CompleteLoopHoursNoRuleRent.spT_one
#print axioms CompleteLoopHoursNoRuleRent.above_rent_needs_floor_cost
#print axioms CompleteLoopHoursNoRuleRent.invest_above_rent_necessary
#print axioms CompleteLoopHoursNoRuleRent.paid_of_floor_cost_le_rent
