/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StationaryHolder

/-!
# Only the most patient hold capital (Stage 924)

**Status: NEGATIVE.**

Stage 908 showed that the most patient household holding all capital is a stationary state.
Here the converse: in any stationary state where every plan passes Stage 907's test, a household
that is strictly less patient than `1 / R` holds no capital.

* `impatient_saves_nothing`: let a plan `b` pass the test (Euler inequality everywhere, equality
  where it saves). If consumption is the same at `t` and `t + 1` and `β R < 1`, then `b t = 0`.
* `holders_are_top`: in a stationary allocation where each household's plan passes the test with
  constant consumption, every household with positive holdings has `β_i R = 1`.
* `several_savers_tied`: two households holding capital in such a state have the same patience.

So several savers can coexist in a stationary state only when they tie at the top (Stage 919).

**Not claimed here.** States that are not stationary, and convergence to a stationary state.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace OnlyTopHolds
open ConstrainedEuler StationaryHolder

/-- **A strictly impatient household with flat consumption saves nothing.** -/
theorem impatient_saves_nothing (β R W0 : ℝ) (g b : ℕ → ℝ) (t : ℕ) (hb : 0 ≤ b t)
    (hc : 0 < cons R W0 g b t) (hflat : cons R W0 g b (t + 1) = cons R W0 g b t)
    (hslack : 0 < b t → β * R / cons R W0 g b (t + 1) = 1 / cons R W0 g b t)
    (hlt : β * R < 1) : b t = 0 := by
  rcases hb.lt_or_eq with h | h
  · have h1 := hslack h
    rw [hflat] at h1
    have := stationary_forces_rate β R _ hc h1
    linarith
  · exact h.symm

/-- **Holders of capital in a stationary state are exactly at `β R = 1`.** -/
theorem holders_are_top {I : Type*} (β : I → ℝ) (R : ℝ) (W0 : I → ℝ) (g b : I → ℕ → ℝ)
    (hle : ∀ i, β i * R ≤ 1) (hb : ∀ i t, 0 ≤ b i t)
    (hc : ∀ i t, 0 < cons R (W0 i) (g i) (b i) t)
    (hflat : ∀ i t, cons R (W0 i) (g i) (b i) (t + 1) = cons R (W0 i) (g i) (b i) t)
    (hslack : ∀ i t, 0 < b i t →
      β i * R / cons R (W0 i) (g i) (b i) (t + 1) = 1 / cons R (W0 i) (g i) (b i) t)
    (i : I) (t : ℕ) (hpos : 0 < b i t) : β i * R = 1 := by
  rcases (hle i).lt_or_eq with h | h
  · have := impatient_saves_nothing (β i) R (W0 i) (g i) (b i) t (hb i t) (hc i t) (hflat i t)
      (hslack i t) h
    linarith
  · exact h

/-- **Two holders of capital tie in patience.** -/
theorem several_savers_tied {I : Type*} (β : I → ℝ) (R : ℝ) (W0 : I → ℝ) (g b : I → ℕ → ℝ)
    (hle : ∀ i, β i * R ≤ 1) (hb : ∀ i t, 0 ≤ b i t)
    (hc : ∀ i t, 0 < cons R (W0 i) (g i) (b i) t)
    (hflat : ∀ i t, cons R (W0 i) (g i) (b i) (t + 1) = cons R (W0 i) (g i) (b i) t)
    (hslack : ∀ i t, 0 < b i t →
      β i * R / cons R (W0 i) (g i) (b i) (t + 1) = 1 / cons R (W0 i) (g i) (b i) t)
    (i j : I) (t s : ℕ) (hi : 0 < b i t) (hj : 0 < b j s) : β i = β j := by
  have h1 := holders_are_top β R W0 g b hle hb hc hflat hslack i t hi
  have h2 := holders_are_top β R W0 g b hle hb hc hflat hslack j s hj
  have hR : R ≠ 0 := by
    rintro rfl
    simp at h1
  have := h1.trans h2.symm
  exact mul_right_cancel₀ hR this


/-- Backfill witness (Stage 924): `holders_are_top` at one household with
`β = 1 / 2`, `R = 2`, `W0 = 3`, constant grant `1` and constant holdings `1`
(consumption is flat at `2`): the holder is exactly at `β R = 1`. -/
theorem witness_holders_are_top :
    (1 / 2 : ℝ) * 2 = 1 := by
  refine holders_are_top (fun _ : Fin 1 => (1 / 2 : ℝ)) 2 (fun _ : Fin 1 => (3 : ℝ))
    (fun _ : Fin 1 => fun _ : ℕ => (1 : ℝ)) (fun _ : Fin 1 => fun _ : ℕ => (1 : ℝ))
    ?_ ?_ ?_ ?_ ?_ 0 0 ?_
  · intro i
    show (1 / 2 : ℝ) * 2 ≤ 1
    norm_num
  · intro i t
    show (0 : ℝ) ≤ 1
    norm_num
  · intro i t
    rcases t with _ | t
    · show 0 < ConstrainedEuler.cons (2 : ℝ) (3 : ℝ) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) 0
      rw [ConstrainedEuler.cons_zero]
      norm_num
    · show 0 < ConstrainedEuler.cons (2 : ℝ) (3 : ℝ) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) (t + 1)
      rw [ConstrainedEuler.cons_succ]
      norm_num
  · intro i t
    rcases t with _ | t
    · show ConstrainedEuler.cons (2 : ℝ) (3 : ℝ) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) (0 + 1) =
        ConstrainedEuler.cons (2 : ℝ) (3 : ℝ) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) 0
      rw [ConstrainedEuler.cons_succ, ConstrainedEuler.cons_zero]
      norm_num
    · show ConstrainedEuler.cons (2 : ℝ) (3 : ℝ) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) (t + 1 + 1) =
        ConstrainedEuler.cons (2 : ℝ) (3 : ℝ) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) (t + 1)
      rw [ConstrainedEuler.cons_succ, ConstrainedEuler.cons_succ]
  · intro i t _ht
    rcases t with _ | t
    · show (1 / 2 : ℝ) * 2 / ConstrainedEuler.cons (2 : ℝ) (3 : ℝ) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) (0 + 1) =
        1 / ConstrainedEuler.cons (2 : ℝ) (3 : ℝ) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) 0
      rw [ConstrainedEuler.cons_succ, ConstrainedEuler.cons_zero]
      norm_num
    · show (1 / 2 : ℝ) * 2 /
          ConstrainedEuler.cons (2 : ℝ) (3 : ℝ) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) (t + 1 + 1) =
        1 / ConstrainedEuler.cons (2 : ℝ) (3 : ℝ) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) (t + 1)
      rw [ConstrainedEuler.cons_succ, ConstrainedEuler.cons_succ]
      norm_num
  · show (0 : ℝ) < 1
    norm_num

/-- Backfill NEGATIVE (Stage 924): dropping the named hypothesis `hlt`
(`β R < 1`) in the same model breaks `impatient_saves_nothing`: at
`β = 1 / 2`, `R = 2`, `W0 = 3`, grant and holdings both constant `1`, every
other hypothesis holds at `t = 0` (flat consumption `2`, Euler equality),
but holdings are `1`, not `0`. -/
theorem impatient_saves_nothing_NEGATIVE :
    (0 : ℝ) ≤ 1 ∧
      0 < cons 2 3 (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) 0 ∧
      cons 2 3 (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) (0 + 1) =
        cons 2 3 (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) 0 ∧
      ((0 : ℝ) < 1 → (1 / 2 : ℝ) * 2 /
          cons 2 3 (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) (0 + 1) =
        1 / cons 2 3 (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) 0) ∧
      ¬ ((1 / 2 : ℝ) * 2 < 1) ∧ ¬ ((1 : ℝ) = 0) := by
  refine ⟨by norm_num, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [cons_zero]
    norm_num
  · rw [cons_succ, cons_zero]
    norm_num
  · intro _h
    rw [cons_succ, cons_zero]
    norm_num

end OnlyTopHolds

#print axioms OnlyTopHolds.impatient_saves_nothing
#print axioms OnlyTopHolds.holders_are_top
#print axioms OnlyTopHolds.several_savers_tied
#print axioms OnlyTopHolds.witness_holders_are_top
#print axioms OnlyTopHolds.impatient_saves_nothing_NEGATIVE
