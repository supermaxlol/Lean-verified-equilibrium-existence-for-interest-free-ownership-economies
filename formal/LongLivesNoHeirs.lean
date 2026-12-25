/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreShortLives

/-!
# Long lives without heirs

Reconciliation against main `49bf9c62`. Already on main:
`CoreShortLives.nobody_holds` (after `L` closures in a row, people
who live `L + 1` dates and leave nothing to anybody hold no claim),
`short_lives_NEGATIVE` (capital above any floor is refuted there),
and `three_dates_witness` (the count is exact at three dates and
one closure). Named OPEN there: lives longer than the closures,
and a floor on the claims of those who live on.

This module is only that remainder. The exact count is proved for
every length: one date of life more than the closures is enough
for a claim to be carried through them, and no length of life by
itself gives a floor. Exact reuse, applied in proofs:
`CoreShortLives.nobody_holds` and `short_lives_NEGATIVE`.

**Status: PARTIAL.** Plans here meet the `CoreShortLives.Lives`
conditions only. That an equilibrium with long lives and no heirs
exists, with best plans and a floor on the claims of those who
live on, is not claimed and remains OPEN.
-/

namespace LongLivesNoHeirs

open CoreShortLives CompleteLoopTreeInf

/-- Financing open at the first date and closed at every later
date. -/
def shutAfterStart (n : IHist Unit) : ℝ :=
  if n.1 = 0 then 1 else 0

/-- The person born at the first date carries one claim through
date `L`; nobody else carries anything. -/
def carry (L : ℕ) (i : ℕ) (n : IHist Unit) : ℝ :=
  if i = 0 ∧ n.1 ≤ L then 1 else 0

/-- A node at date `r` has financing closed at it and at the
`r - 1` nodes before it, under `shutAfterStart`, for the row that
starts after the first date. -/
theorem closedRow_shut : ∀ (r : ℕ) (n : IHist Unit), n.1 = r →
    ClosedRow shutAfterStart r n := by
  intro r
  induction r with
  | zero => intro n _; trivial
  | succ r ih =>
    intro n hn
    have hex : ∃ m, ipar n = some m := by
      unfold ipar
      rw [dif_neg (by omega)]
      exact ⟨_, rfl⟩
    obtain ⟨m, hm⟩ := hex
    have hmdepth : m.1 = r := by
      have h := (itree Unit).rank_par n m hm
      omega
    refine ⟨?_, m, hm, ih m hmdepth⟩
    unfold shutAfterStart
    rw [if_neg (by omega)]

/-- **The sharp side, reused.** People who live `L + 1` dates and
leave nothing hold no claim after `L` closures in a row
(`CoreShortLives.nobody_holds`, applied), so capital above any
positive floor is refuted there (`short_lives_NEGATIVE`). -/
theorem sharp_death {S H : Type*} {L : ℕ} {δ : ℝ}
    {kap : IHist S → ℝ} {born : H → ℕ} {x0 : H → ℝ}
    {b : H → IHist S → ℝ} (h : Lives (L + 1) δ kap born x0 b)
    {n : IHist S} (hr : ClosedRow kap L n) (i : H) :
    b i n = 0 :=
  nobody_holds h hr i

/-- **One date longer is enough.** For every `L`, people who live
`L + 2` dates and leave nothing can carry a claim through `L`
closures in a row: the person born at the first date is still
alive at the last closed date and carries one claim out of it.
Long lives are not killed by a row of closures shorter than the
life. -/
theorem long_life_survives (L : ℕ) :
    ∃ (kap : IHist Unit → ℝ) (b : ℕ → IHist Unit → ℝ),
      Lives (L + 2) 0 kap id (fun i => if i = 0 then 1 else 0) b ∧
      ∃ n, ClosedRow kap L n ∧ 0 < b 0 n := by
  refine ⟨shutAfterStart, carry L, ⟨?_, ?_, ?_, ?_⟩,
    ⟨L, fun _ => ()⟩, closedRow_shut L _ rfl, ?_⟩
  · intro i n
    unfold carry
    split_ifs <;> norm_num
  · intro i n hi
    unfold carry
    rw [if_neg]
    rintro ⟨rfl, -⟩
    simp only [id] at hi
    omega
  · intro i n hi
    unfold carry
    rw [if_neg]
    rintro ⟨rfl, hle⟩
    simp only [id] at hi
    omega
  · intro i n _
    by_cases hi : i = 0 ∧ n.1 ≤ L
    · have hcarry : carry L i n = 1 := if_pos hi
      rw [hcarry]
      unfold brought
      rcases hp : ipar n with _ | m
      · rw [if_pos hi.1]
        norm_num
      · have hdepth : n.1 = m.1 + 1 := (itree Unit).rank_par n m hp
        have hm : carry L i m = 1 :=
          if_pos ⟨hi.1, by omega⟩
        rw [hm]
        norm_num
    · have hcarry : carry L i n = 0 := if_neg hi
      rw [hcarry]
      unfold brought
      rcases hp : ipar n with _ | m
      · split_ifs <;> norm_num
      · have : 0 ≤ carry L i m := by
          unfold carry
          split_ifs <;> norm_num
        simp [this]
  · show 0 < carry L 0 ⟨L, fun _ => ()⟩
    unfold carry
    rw [if_pos ⟨rfl, le_rfl⟩]
    norm_num

/-- Witness on numbers: lives of seven dates, five closures in a
row, and a claim still carried; lives of six dates would not do,
by `sharp_death`. -/
theorem witness_seven_dates :
    ∃ (kap : IHist Unit → ℝ) (b : ℕ → IHist Unit → ℝ),
      Lives 7 0 kap id (fun i => if i = 0 then 1 else 0) b ∧
      ∃ n, ClosedRow kap 5 n ∧ 0 < b 0 n :=
  long_life_survives 5

/-- NEGATIVE: length of life alone gives no floor. For every `L`
there are plans of people who live `L + 2` dates, leave nothing,
meet every `Lives` condition, and carry no claim at any date. A
floor on the claims of those who live on needs more than long
lives: it needs the best-plan conditions, which are not here. -/
theorem no_floor_NEGATIVE (L : ℕ) :
    ∃ (kap : IHist Unit → ℝ) (b : ℕ → IHist Unit → ℝ),
      Lives (L + 2) 0 kap id (fun _ => 0) b ∧
      ∀ (n : IHist Unit) (i : ℕ), b i n = 0 := by
  refine ⟨shutAfterStart, fun _ _ => 0, ⟨?_, ?_, ?_, ?_⟩,
    fun _ _ => rfl⟩
  · intro i n; norm_num
  · intro i n _; rfl
  · intro i n _; rfl
  · intro i n _
    unfold brought
    rcases ipar n with _ | m <;> norm_num

end LongLivesNoHeirs

#print axioms LongLivesNoHeirs.closedRow_shut
#print axioms LongLivesNoHeirs.sharp_death
#print axioms LongLivesNoHeirs.long_life_survives
#print axioms LongLivesNoHeirs.witness_seven_dates
#print axioms LongLivesNoHeirs.no_floor_NEGATIVE
