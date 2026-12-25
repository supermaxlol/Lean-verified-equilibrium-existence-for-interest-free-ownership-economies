/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRulePath

/-!
# Voting on the rules at each date

`CompleteLoopRulePath` lets people choose the whole path of voting rules
once, before the first date: a plan stands when no other plan beats it
(`plan_stands`, `all_plans_stand`). Its NEGATIVE, `date_by_date_NEGATIVE`,
shows that voting at each of two dates on the terms there, with the other
date given, can cycle: every pair of choices is changed at one of the
dates. This file takes that to a path with no last date, and names the one
quota at which the cycle cannot happen.

## NEGATIVE

- `date_by_date_infinite_NEGATIVE`: there are worths for plans
  `c : ℕ → Bool` (two sets of terms at each date) such that, for every
  plan, at date 0 or date 1 the other terms there beat the terms in force,
  with every later date given, by everybody and under every quota below
  one. So no plan is stable date by date. The worths depend only on the
  first two dates, which is the point: later dates cannot rescue it.
- `no_date_by_date_stable`: the same said as stability: there is no plan
  that no single-date change beats, under any such rule.

## PROVED

- `quota_one_no_decisive`: at a quota of one or more, with nonnegative
  weights and nonnegative shares, no group is decisive. Unanimity is the
  escape from the cycle, and it decides nothing.
- `two_dates_witness`: the worths at the two dates that matter, in numbers.

## Limits

- The worths are given numbers, as in `date_by_date_NEGATIVE`. Whether the
  core itself brings such worths is OPEN. What is proved is that date-by-
  date stability cannot be had from the voting rule alone, at any quota
  below one, however many dates there are.
- A draw between rules is not covered. `MarkovGovernance` has it for
  finitely many rules and given payoffs; in the core it is OPEN.
- The plan vote of `CompleteLoopRulePath` is the positive route: chosen
  once, with the promise kept. That people would still want the plan when
  a later date comes is not claimed there or here.
-/

namespace CompleteLoopRuleEachDate

open Finset
open CompleteLoopConstitution CompleteLoopRulePath
open VotingRulesOnMenu (VotingRule)

/-- The worths: everybody is worth one when the first two dates agree
exactly when the date being voted on is date 0. -/
def worths (n : ℕ) (c : ℕ → Bool) : ℝ :=
  if (c 0 = c 1) = (n = 0) then 1 else 0

/-- **The worths in numbers (PROVED).** Agreeing at the first two dates is
worth one at date 0 and nothing at date 1; disagreeing is the reverse. -/
theorem two_dates_witness :
    worths 0 (fun _ => true) = 1 ∧ worths 1 (fun _ => true) = 0 ∧
      worths 0 (fun n => n = 0) = 0 ∧ worths 1 (fun n => n = 0) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [worths]

/-- **NEGATIVE: voting on the rules at each date cycles, with no last
date.** For every plan there is a date, 0 or 1, at which changing only that
date's terms beats the plan, by everybody, under every voting rule with
quota below one and positive total weight. -/
theorem date_by_date_infinite_NEGATIVE :
    ∀ c : ℕ → Bool, ∃ n : ℕ,
      ∀ {I : Type} [Fintype I] [DecidableEq I] (R : VotingRule I)
        (x : I → ℝ), R.quota < 1 → 0 < ∑ i, R.weights x i →
        BeatsBy R x (fun m (_ : I) => worths n (Function.update c n m))
          (!(c n)) (c n) := by
  intro c
  have key : ∃ n : ℕ, n ≤ 1 ∧
      worths n (Function.update c n (c n)) < worths n (Function.update c n (!(c n))) := by
    cases h0 : c 0 <;> cases h1 : c 1
    · exact ⟨1, le_rfl, by simp [worths, Function.update, h0, h1]⟩
    · exact ⟨0, Nat.zero_le 1, by simp [worths, Function.update, h0, h1]⟩
    · exact ⟨0, Nat.zero_le 1, by simp [worths, Function.update, h0, h1]⟩
    · exact ⟨1, le_rfl, by simp [worths, Function.update, h0, h1]⟩
  obtain ⟨n, -, hn⟩ := key
  refine ⟨n, fun {I} _ _ R x hq hw => ⟨univ, ?_, fun _ _ => hn⟩⟩
  show R.quota * ∑ i, R.weights x i < ∑ i ∈ univ, R.weights x i
  nlinarith

/-- **No plan is stable date by date (NEGATIVE).** With the worths above,
under any rule with quota below one, every plan is beaten by changing one
date's terms and keeping the rest. -/
theorem no_date_by_date_stable {I : Type} [Fintype I] [DecidableEq I]
    (R : VotingRule I) (x : I → ℝ) (hq : R.quota < 1)
    (hw : 0 < ∑ i, R.weights x i) :
    ¬ ∃ c : ℕ → Bool, ∀ n : ℕ, ∀ m : Bool,
      ¬ BeatsBy R x (fun c' (_ : I) => worths n c')
        (Function.update c n m) c := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hn⟩ := date_by_date_infinite_NEGATIVE c
  have hbeat := hn R x hq hw
  obtain ⟨G, hG, hlt⟩ := hbeat
  exact hc n (!(c n)) ⟨G, hG, fun i hi => by
    simpa only [Function.update_eq_self] using hlt i hi⟩

/-- **Unanimity decides nothing (PROVED).** At a quota of one or more, with
nonnegative shares, no group is decisive: its weight is at most the whole
weight, and decisiveness asks for strictly more than the quota's part of
it. This is the only quota the cycle above does not reach. -/
theorem quota_one_no_decisive {I : Type} [Fintype I] [DecidableEq I]
    (R : VotingRule I) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hq : 1 ≤ R.quota)
    (G : Finset I) :
    ¬ VotingPower.Decisive (R.weights x) R.quota G := by
  intro hG
  have hnonneg : ∀ i, 0 ≤ R.weights x i := fun i => R.weights_nonneg x hx i
  have hle : VotingPower.weight (R.weights x) G
      ≤ VotingPower.weight (R.weights x) univ := by
    unfold VotingPower.weight
    exact sum_le_sum_of_subset_of_nonneg (subset_univ G)
      (fun i _ _ => hnonneg i)
  have htotal : 0 ≤ VotingPower.weight (R.weights x) univ := by
    unfold VotingPower.weight
    exact sum_nonneg fun i _ => hnonneg i
  unfold VotingPower.Decisive at hG
  nlinarith

end CompleteLoopRuleEachDate

#print axioms CompleteLoopRuleEachDate.worths
#print axioms CompleteLoopRuleEachDate.two_dates_witness
#print axioms CompleteLoopRuleEachDate.date_by_date_infinite_NEGATIVE
#print axioms CompleteLoopRuleEachDate.no_date_by_date_stable
#print axioms CompleteLoopRuleEachDate.quota_one_no_decisive
