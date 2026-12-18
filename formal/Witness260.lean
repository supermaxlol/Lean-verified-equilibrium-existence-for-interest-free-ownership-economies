/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ArrowDebreuCapstone

/-! Stage 260 capstone witness + NEGATIVE (PARTIAL witness module; counts unchanged 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL; no label upgraded).

Headline: `ArrowDebreu.Economy.equilibrium_exists`, for a supplied
`ArrowDebreu.Economy` structure (continuous quasiconcave utilities, strictly
positive endowments, profit shares summing to one, compact convex production
set containing inaction, box bound `M`).

Witness: a concrete two-household, two-good economy — distinct linear tastes
`U i x = x 0 + (i+1) * x 1`, endowments `ω i s = i + s + 1`, equal profit
shares, production set the convex hull of inaction and `![1, -1]` (convert good 1 into
good 0), `M = 4` — satisfying every structure field, with the headline
applied.  Hypotheses and conclusion are stated together.

NEGATIVE: same primitives with `Y = Set.univ`, dropping the named field
`Y_compact` (convexity and inaction still hold).  The headline conclusion is
then false: at any simplex price some good has positive price, so profit is
unbounded above and no plan maximises it.  Hence compactness cannot be
dropped. -/

open Finset

namespace CapstoneWitness260

/-- The concrete two-household, two-good economy. -/
noncomputable def econ260 : ArrowDebreu.Economy (Fin 2) (Fin 2) where
  U := fun i x => x 0 + ((i.val : ℝ) + 1) * x 1
  U_cont := by intro i; continuity
  U_qc := by
    intro i c x hx y hy a b ha hb hab
    have hlin : (a • x + b • y) 0 + ((i.val : ℝ) + 1) * (a • x + b • y) 1
        = a * (x 0 + ((i.val : ℝ) + 1) * x 1)
          + b * (y 0 + ((i.val : ℝ) + 1) * y 1) := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨trivial, ?_⟩
    show c ≤ (a • x + b • y) 0 + ((i.val : ℝ) + 1) * (a • x + b • y) 1
    rw [hlin]
    have hx2 : c ≤ x 0 + ((i.val : ℝ) + 1) * x 1 := hx.2
    have hy2 : c ≤ y 0 + ((i.val : ℝ) + 1) * y 1 := hy.2
    have h1 := mul_le_mul_of_nonneg_left hx2 ha
    have h2 := mul_le_mul_of_nonneg_left hy2 hb
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    linarith
  ω := fun i s => (i.val : ℝ) + (s.val : ℝ) + 1
  ω_pos := by
    intro i s
    fin_cases i <;> fin_cases s <;> norm_num
  θ := ![1 / 2, 1 / 2]
  θ_nonneg := by intro i; fin_cases i <;> norm_num
  θ_sum := by norm_num [Fin.sum_univ_two]
  Y := convexHull ℝ ({0, ![1, -1]} : Set (Fin 2 → ℝ))
  Y_compact := (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  Y_convex := convex_convexHull ℝ _
  Y_zero := subset_convexHull ℝ _ (by simp)
  M := 4
  M_nonneg := by norm_num

/-- **Witness.** Non-degeneracy of the concrete economy (distinct tastes,
distinct endowments, a genuine production plan) together with the full
Arrow–Debreu conclusion, by applying `Economy.equilibrium_exists`. -/
theorem witness_equilibrium_exists :
    econ260.U 0 ![0, 1] = 1 ∧ econ260.U 1 ![0, 1] = 2 ∧
    econ260.ω 0 0 = 1 ∧ econ260.ω 1 1 = 3 ∧
    (![1, -1] : Fin 2 → ℝ) ∈ econ260.Y ∧
    ∃ p ∈ GEOverlap.priceSimplex (Fin 2), ∃ x : Fin 2 → Fin 2 → ℝ,
      ∃ y ∈ econ260.Y,
        (∀ y' ∈ econ260.Y, MaximumTheorem.val p y' ≤ MaximumTheorem.val p y) ∧
        (∀ i, x i ∈ ArrowDebreu.budgetW econ260.M p
            (MaximumTheorem.val p (econ260.ω i) + econ260.θ i * MaximumTheorem.val p y) ∧
          ∀ x' ∈ ArrowDebreu.budgetW econ260.M p
              (MaximumTheorem.val p (econ260.ω i) + econ260.θ i * MaximumTheorem.val p y),
            econ260.U i x' ≤ econ260.U i (x i)) ∧
        ∀ s, ∑ i, x i s ≤ ∑ i, econ260.ω i s + y s :=
  ⟨by norm_num [econ260], by norm_num [econ260], by norm_num [econ260],
    by norm_num [econ260], subset_convexHull ℝ _ (by simp),
    econ260.equilibrium_exists⟩

/-- **NEGATIVE (drops `Y_compact`).** Same tastes/endowments/shares/box, but
`Y = Set.univ` (still convex, still contains inaction): no simplex price and
plan can satisfy the profit-maximisation part of the conclusion. -/
theorem equilibrium_exists_NEGATIVE :
    Convex ℝ (Set.univ : Set (Fin 2 → ℝ)) ∧ (0 : Fin 2 → ℝ) ∈ Set.univ ∧
    ¬ ∃ p ∈ GEOverlap.priceSimplex (Fin 2), ∃ x : Fin 2 → Fin 2 → ℝ,
        ∃ y ∈ (Set.univ : Set (Fin 2 → ℝ)),
          (∀ y' ∈ (Set.univ : Set (Fin 2 → ℝ)),
            MaximumTheorem.val p y' ≤ MaximumTheorem.val p y) ∧
          (∀ i, x i ∈ ArrowDebreu.budgetW 4 p
              (MaximumTheorem.val p (econ260.ω i)
                + econ260.θ i * MaximumTheorem.val p y) ∧
            ∀ x' ∈ ArrowDebreu.budgetW 4 p
                (MaximumTheorem.val p (econ260.ω i)
                  + econ260.θ i * MaximumTheorem.val p y),
              econ260.U i x' ≤ econ260.U i (x i)) ∧
          ∀ s, ∑ i, x i s ≤ ∑ i, econ260.ω i s + y s := by
  refine ⟨convex_univ, trivial, ?_⟩
  rintro ⟨p, hp, _x, y, _hy, hmax, _hdem, _hclear⟩
  obtain ⟨hpnn, hpsum⟩ := hp
  have hex : ∃ s, 0 < p s := by
    by_contra h
    push Not at h
    have h0 : ∑ s, p s ≤ 0 := Finset.sum_nonpos (fun s _ => h s)
    rw [hpsum] at h0
    norm_num at h0
  obtain ⟨s, hs⟩ := hex
  set y' : Fin 2 → ℝ := fun t => y t + if t = s then 1 else 0 with hy'
  have hval : MaximumTheorem.val p y' = MaximumTheorem.val p y + p s := by
    simp [MaximumTheorem.val, hy', mul_add, Finset.sum_add_distrib]
  have hle := hmax y' trivial
  rw [hval] at hle
  linarith

#print axioms CapstoneWitness260.witness_equilibrium_exists
#print axioms CapstoneWitness260.equilibrium_exists_NEGATIVE

end CapstoneWitness260
