/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import BoundedPenalty

/-!
# Checks, evasion, and moving to another channel

Stage 1870 caps one way of turning wealth into rules, and names evasion and other
channels as open. Stage 1871 gives checkers a weight and does not say when a check
deters. This file answers both with the test of `BoundedPenalty`: a channel tempts when
the gain from using it, if not caught, beats the fine, if caught.

## Results

- `all_or_nothing` (**PROVED**): someone who may pick any channel is kept out of all of
  them exactly when each one is checked at least as often as its own need. One channel
  below its need is enough to keep evasion alive.
- `least_checks` (**PROVED**): the least total cost of checking that keeps people out of
  every channel is the sum of each channel's cost times its need, and it is reached.
- `fine_within_wealth` (**PROVED**): when a fine cannot pass what a person owns, the need
  goes to one as wealth goes to nothing. A budget that checks less than always leaves
  some person who is not deterred.

## Witness and NEGATIVE

- `two_channel_witness`: two channels with the checks that close both.
- `one_cap_NEGATIVE`: the checks that closed the first channel are doubled, and the
  second is left as it was. Evasion goes on through the second.

## Limits

- One person who weighs gain against fine. Mistaken charges are not in it.
- Who pays for the checks is the levy of the core, `CompleteLoopRepairLedger`.
-/

namespace CheckingAndMoving

open Finset BoundedPenalty

variable {J : Type*} [Fintype J]

/-- Channel `j` tempts under checks at rate `a j`: gain `D j` if not caught, a fine `F`
if caught. -/
def Tempts (D : J → ℝ) (F : ℝ) (a : J → ℝ) (j : J) : Prop := a j * F < (1 - a j) * D j

omit [Fintype J] in
/-- **Every channel or none (PROVED).** -/
theorem all_or_nothing {D : J → ℝ} {F : ℝ} (hD : ∀ j, 0 ≤ D j) (hF : 0 < F) (a : J → ℝ) :
    (¬ ∃ j, Tempts D F a j) ↔ ∀ j, need (D j) F ≤ a j := by
  unfold Tempts
  push Not
  exact forall_congr' fun j =>
    ⟨need_le_of_ic _ _ _ (hD j) hF, ic_of_need _ _ _ (hD j) hF⟩

/-- **What closing every channel costs (PROVED).** A check of channel `j` costs `k j`. No
rates that close every channel cost less in total than the needs, and the needs close
every channel. -/
theorem least_checks {D k : J → ℝ} {F : ℝ} (hD : ∀ j, 0 ≤ D j) (hF : 0 < F) (hk : ∀ j, 0 ≤ k j) :
    (¬ ∃ j, Tempts D F (fun j => need (D j) F) j) ∧
      ∀ a : J → ℝ, (¬ ∃ j, Tempts D F a j) → ∑ j, k j * need (D j) F ≤ ∑ j, k j * a j :=
  ⟨(all_or_nothing hD hF _).2 fun _ => le_rfl, fun a ha =>
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((all_or_nothing hD hF a).1 ha j) (hk j)⟩

/-- **Fines within wealth (PROVED).** The gain is `D` and the fine is at most what the
person owns. For every rate of checks below one there is a person with some wealth who
is not deterred. -/
theorem fine_within_wealth {D a : ℝ} (hD : 0 < D) (ha0 : 0 < a) (ha : a < 1) :
    ∃ W, 0 < W ∧ ∀ F, F ≤ W → a * F < (1 - a) * D := by
  refine ⟨(1 - a) * D / (2 * a), by have := sub_pos.2 ha; positivity, fun F hF => ?_⟩
  have h1 : 0 < (1 - a) * D := mul_pos (sub_pos.2 ha) hD
  calc a * F ≤ a * ((1 - a) * D / (2 * a)) := mul_le_mul_of_nonneg_left hF ha0.le
    _ = (1 - a) * D / 2 := by field_simp
    _ < _ := by linarith

/-- **Witness (PROVED).** Gains of 10 and 30 and a fine of 30. Checks at one in four on the
first channel and one in two on the second close both. -/
theorem two_channel_witness : ¬ ∃ j, Tempts ![10, 30] 30 ![1 / 4, 1 / 2] j := by
  rintro ⟨j, hj⟩
  fin_cases j <;> norm_num [Tempts] at hj

/-- **NEGATIVE: one channel capped (PROVED).** Checks on the first channel go to one in
two, twice its need. The second stays at one in four. Evasion goes on through the
second, and doubling the first did nothing to it. -/
theorem one_cap_NEGATIVE : ¬ Tempts ![10, 30] 30 ![1 / 2, 1 / 4] 0 ∧
    Tempts ![10, 30] 30 ![1 / 2, 1 / 4] 1 := by
  constructor <;> norm_num [Tempts]

end CheckingAndMoving

#print axioms CheckingAndMoving.all_or_nothing
#print axioms CheckingAndMoving.least_checks
#print axioms CheckingAndMoving.fine_within_wealth
#print axioms CheckingAndMoving.two_channel_witness
#print axioms CheckingAndMoving.one_cap_NEGATIVE
