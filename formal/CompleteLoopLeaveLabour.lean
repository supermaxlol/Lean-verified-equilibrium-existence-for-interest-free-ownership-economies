/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopGroupExit

/-!
# People who leave take their labour with them

`CompleteLoopGroupExit.group_exit` lets a group take out all its claims,
but those who leave go on working in the economy: `goesOn` restarts from
`startV`, which changes first capital, capacity and claim shares and keeps
every labour part `ℓ j` as it was. This file is the remainder: the group
leaves with its labour too.

## PROVED

- `labour_left_add_taken`: labour left behind plus labour taken is all the
  labour there was. With `VoteBase.ℓ_sum` that is one.
- `stay_labour_sum`: if some labour stays, the stayers' labour parts,
  scaled up to add to one and zero for the group, do add to one and are
  nonnegative. This is the `ℓ` a restarted economy would need.
- `base_after_labour`: with some labour staying, replacing `ℓ` by those
  scaled parts keeps every `Base` condition. Only the two labour fields
  change; the rest is `Base` itself, reused field by field.
- `leave_labour_witness`: two households with labour `3 / 4` and `1 / 4`;
  the first leaves with its labour, the second's scaled part is one.

## NEGATIVE

- `all_labour_leaves_NEGATIVE`: if the group takes all the labour, labour
  left is zero and no scaling of what stays adds to one. There is no
  restarted `Base` with the leavers' labour gone and nobody working.
- `leaver_not_able_NEGATIVE`: a leaver who took claims and labour has
  scaled labour zero and new claim share zero (`newShare`), so the
  `VoteBase.able` condition fails for that household in the same household
  set. This is why `group_exit` keeps `ℓ`: restarting with leavers
  removed means removing them from the household type, not only
  rescaling. Compare `idle_leave_NEGATIVE`.

## Limits

- PARTIAL: the labour accounting and the `Base` conditions are proved.
  A vote equilibrium of the restarted economy on the smaller household
  set, with technology answering the smaller labour force, is OPEN.
  `less_after_exit` prices less capital; less labour is not yet priced.
-/

namespace CompleteLoopLeaveLabour

open Finset
open CompleteLoopGroupExit CompleteLoopVoteTree CompleteLoopVoteTreeRange

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {ℓ : I → ℝ} {G : Finset I}

/-- Labour that stays when the group `G` leaves with its labour. -/
def labourLeft (ℓ : I → ℝ) (G : Finset I) : ℝ := ∑ j ∈ univ \ G, ℓ j

/-- Labour the group takes with it. -/
def labourTaken (ℓ : I → ℝ) (G : Finset I) : ℝ := ∑ j ∈ G, ℓ j

/-- Labour parts after the group leaves with its labour: zero for the
group, and each stayer's part scaled up so the parts add to one. -/
noncomputable def stayLabour (ℓ : I → ℝ) (G : Finset I) (j : I) : ℝ :=
  if j ∈ G then 0 else ℓ j / labourLeft ℓ G

/-- **Labour left plus labour taken is all the labour (PROVED).** -/
theorem labour_left_add_taken :
    labourLeft ℓ G + labourTaken ℓ G = ∑ j, ℓ j := by
  unfold labourLeft labourTaken
  rw [add_comm]
  exact sum_sdiff (subset_univ G)

/-- Labour left is at most all the labour, when parts are nonnegative. -/
theorem labour_left_le (hℓ : ∀ j, 0 ≤ ℓ j) : labourLeft ℓ G ≤ ∑ j, ℓ j := by
  unfold labourLeft
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hℓ j

/-- **The stayers' scaled parts add to one (PROVED)**, when some labour
stays. The group gets zero. -/
theorem stay_labour_sum (h : 0 < labourLeft ℓ G) :
    ∑ j, stayLabour ℓ G j = 1 ∧ ∀ j ∈ G, stayLabour ℓ G j = 0 := by
  constructor
  · have e : ∀ j, stayLabour ℓ G j
        = if j ∈ univ \ G then ℓ j / labourLeft ℓ G else 0 := fun j => by
      by_cases hj : j ∈ G <;> simp [stayLabour, hj]
    simp only [e]
    rw [sum_ite_mem, univ_inter, ← sum_div]
    exact div_self h.ne'
  · intro j hj
    unfold stayLabour
    rw [ite_eq_left hj]

/-- Scaled parts are nonnegative when labour parts are and some labour
stays. -/
theorem stay_labour_nonneg (hℓ : ∀ j, 0 ≤ ℓ j) (h : 0 < labourLeft ℓ G) (j : I) :
    0 ≤ stayLabour ℓ G j := by
  unfold stayLabour
  split_ifs
  · exact le_rfl
  · exact div_nonneg (hℓ j) h.le

/-- The data of the restarted economy when the group leaves with its
labour: only the labour parts change. -/
noncomputable def dataAfterLabour (D : VData I κ J) (G : Finset I) : VData I κ J :=
  { D with ℓ := stayLabour D.ℓ G }

/-- **The restarted data meets every `Base` condition (PROVED)**, when
some labour stays. Every field except the two labour fields is the old
`Base` field, unchanged. -/
theorem base_after_labour {D : VData I κ J} {lbar : ℝ} (b : Base D lbar)
    (h : 0 < labourLeft D.ℓ G) : Base (dataAfterLabour D G) lbar where
  reg := b.reg
  mreg := b.mreg
  top := b.top
  β_lt_one := b.β_lt_one
  σ_gt_one := b.σ_gt_one
  ℓ_nonneg := stay_labour_nonneg b.ℓ_nonneg h
  ℓ_sum := (stay_labour_sum h).1
  δ_pos := b.δ_pos
  δ_lt_one := b.δ_lt_one
  lbar_nonneg := b.lbar_nonneg
  tlo_nonneg := b.tlo_nonneg
  tlo_le := b.tlo_le
  thi_le_one := b.thi_le_one
  cap_ok := b.cap_ok
  wage_ok := b.wage_ok

/-- **Witness (PROVED).** Labour parts `3 / 4` and `1 / 4`; the first
household leaves with its labour. Labour left is `1 / 4`, taken is `3 / 4`,
and the stayer's scaled part is one. -/
theorem leave_labour_witness :
    labourLeft ![3 / 4, 1 / 4] {0} = 1 / 4 ∧
    labourTaken ![3 / 4, 1 / 4] {0} = 3 / 4 ∧
    stayLabour ![3 / 4, 1 / 4] {0} 1 = 1 ∧
    stayLabour ![3 / 4, 1 / 4] {0} 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [labourLeft, labourTaken, stayLabour] <;> norm_num

/-- **NEGATIVE: all the labour leaves (PROVED).** Then labour left is
zero, every scaled part is zero, and the parts cannot add to one: no
restarted economy with nobody working meets `Base.ℓ_sum`. -/
theorem all_labour_leaves_NEGATIVE (h : labourLeft ℓ G = 0) :
    (∀ j, stayLabour ℓ G j = 0) ∧ ∑ j, stayLabour ℓ G j ≠ 1 := by
  have hz : ∀ j, stayLabour ℓ G j = 0 := fun j => by
    unfold stayLabour
    split_ifs with hj
    · rfl
    · rw [h, div_zero]
  refine ⟨hz, ?_⟩
  rw [sum_congr rfl (fun j _ => hz j), sum_const_zero]
  norm_num

/-- **NEGATIVE: a leaver is not able in the same household set
(PROVED).** Whoever leaves with claims and labour has scaled labour zero
and new claim share zero, so `0 < ℓ j ∨ 0 < x j` fails for them. Removing
leavers from the household type is the missing step, and it is OPEN. -/
theorem leaver_not_able_NEGATIVE {S : Type*} [Fintype S]
    {a : I → CompleteLoopTreeInf.IHist S → ℝ} {m : CompleteLoopTreeInf.IHist S}
    {j : I} (hj : j ∈ G) :
    ¬ (0 < stayLabour ℓ G j ∨ 0 < newShare a G m j) := by
  unfold stayLabour newShare
  rw [ite_eq_left hj, ite_eq_left hj]
  simp

end CompleteLoopLeaveLabour

#print axioms CompleteLoopLeaveLabour.labour_left_add_taken
#print axioms CompleteLoopLeaveLabour.stay_labour_sum
#print axioms CompleteLoopLeaveLabour.base_after_labour
#print axioms CompleteLoopLeaveLabour.leave_labour_witness
#print axioms CompleteLoopLeaveLabour.all_labour_leaves_NEGATIVE
#print axioms CompleteLoopLeaveLabour.leaver_not_able_NEGATIVE
