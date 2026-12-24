/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ProductiveNetwork
import BellmanContraction

/-!
# Certified equilibrium algorithms (Stage 1090)

**Status: PROVED.**

For the productive network of Stage 1070, a computed bundle can be checked rather than trusted.

* `lower_certificate`: if a bundle `lo` satisfies `lo ≤ A lo + c`, it lies below the true gross
  output.
* `upper_certificate`: if `up ≥ A up + c`, it lies above the true gross output.
* `certified_bounds`: a pair passing both checks brackets the equilibrium output in every good.
* `iterate_lower`: every step of the iteration `u (n+1) = A u n + c` from zero is a lower
  certificate, so it never overshoots.
* `bisection_width`: `n` halvings of an interval of width `w` leave width `w / 2 ^ n`.

**Built on earlier stages.** Stage 1070's fixed-point lemma (`fixed_nonpos`) and Stage 876's
iteration (`iter`). The Bellman operator has a unique fixed point by Blackwell's conditions
(Stage 258, `blackwell_258`, `mdp_bellman_258`).

**Not claimed here.** Floating-point arithmetic. The checks are exact inequalities.
-/

noncomputable section
open scoped BigOperators

namespace CertifiedAlgorithms

open SelfReproduction

variable {G : Type*} [Fintype G]

theorem lower_certificate {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {c x lo : G → ℝ} (hx : ∀ g, x g = mulVec A x g + c g) (hlo : ∀ g, lo g ≤ mulVec A lo g + c g)
    (g : G) : lo g ≤ x g := by
  have := ProductiveNetwork.fixed_nonpos hA hP (d := fun h => lo h - x h) (fun h => by
    rw [ProductiveNetwork.mulVec_sub]; linarith [hx h, hlo h]) g
  linarith

theorem upper_certificate {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {c x up : G → ℝ} (hx : ∀ g, x g = mulVec A x g + c g) (hup : ∀ g, mulVec A up g + c g ≤ up g)
    (g : G) : x g ≤ up g := by
  have := ProductiveNetwork.fixed_nonpos hA hP (d := fun h => x h - up h) (fun h => by
    rw [ProductiveNetwork.mulVec_sub]; linarith [hx h, hup h]) g
  linarith

theorem certified_bounds {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {c x lo up : G → ℝ} (hx : ∀ g, x g = mulVec A x g + c g)
    (hlo : ∀ g, lo g ≤ mulVec A lo g + c g) (hup : ∀ g, mulVec A up g + c g ≤ up g) (g : G) :
    lo g ≤ x g ∧ x g ≤ up g :=
  ⟨lower_certificate hA hP hx hlo g, upper_certificate hA hP hx hup g⟩

theorem iterate_lower {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) {c : G → ℝ} (hc : ∀ g, 0 ≤ c g)
    (n : ℕ) (g : G) : iter A c n g ≤ mulVec A (iter A c n) g + c g := by
  induction n generalizing g with
  | zero => simp only [iter]; simp [mulVec, hc g]
  | succ m ih =>
    show mulVec A (iter A c m) g + c g ≤ mulVec A (iter A c (m + 1)) g + c g
    have := mulVec_mono hA (y := iter A c (m + 1)) (fun h => ih h) g
    linarith

/-- Width after `n` bisection steps. -/
def width (w : ℝ) : ℕ → ℝ
  | 0 => w
  | n + 1 => width w n / 2

theorem bisection_width (w : ℝ) (n : ℕ) : width w n = w / 2 ^ n := by
  induction n with
  | zero => simp [width]
  | succ m ih => rw [width, ih, pow_succ, div_div]

alias blackwell_258 := BellmanContraction.blackwell_fixed_point
alias mdp_bellman_258 := BellmanContraction.mdp_bellman

/-- Witness (Stage 1090): `certified_bounds` applied by name in the one-good
model with input coefficient `1 / 2`, final demand `1`, true gross output `2`,
lower certificate `1` and upper certificate `3`; every hypothesis, including
productivity (the bundle `1` has input requirement `1 / 2`), is checked. -/
theorem witness_certified_bounds :
    (∀ g j : Fin 1, 0 ≤ (fun _ _ : Fin 1 => (1 / 2 : ℝ)) g j) ∧
    Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) ∧
    (∀ g : Fin 1, (fun _ : Fin 1 => (2 : ℝ)) g =
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) g +
        (fun _ : Fin 1 => (1 : ℝ)) g) ∧
    (∀ g : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) g ≤
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) g +
        (fun _ : Fin 1 => (1 : ℝ)) g) ∧
    (∀ g : Fin 1, mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (3 : ℝ)) g +
        (fun _ : Fin 1 => (1 : ℝ)) g ≤ (fun _ : Fin 1 => (3 : ℝ)) g) ∧
    (fun _ : Fin 1 => (1 : ℝ)) 0 ≤ (fun _ : Fin 1 => (2 : ℝ)) 0 ∧
    (fun _ : Fin 1 => (2 : ℝ)) 0 ≤ (fun _ : Fin 1 => (3 : ℝ)) 0 := by
  have hP : Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) :=
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp only [mulVec, Fin.sum_univ_one]
      norm_num⟩
  have hx : ∀ g : Fin 1, (fun _ : Fin 1 => (2 : ℝ)) g =
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) g +
        (fun _ : Fin 1 => (1 : ℝ)) g := fun g => by
    simp only [mulVec, Fin.sum_univ_one]
    norm_num
  have hlo : ∀ g : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) g ≤
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) g +
        (fun _ : Fin 1 => (1 : ℝ)) g := fun g => by
    simp only [mulVec, Fin.sum_univ_one]
    norm_num
  have hup : ∀ g : Fin 1,
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (3 : ℝ)) g +
        (fun _ : Fin 1 => (1 : ℝ)) g ≤ (fun _ : Fin 1 => (3 : ℝ)) g := fun g => by
    simp only [mulVec, Fin.sum_univ_one]
    norm_num
  exact ⟨fun _ _ => by norm_num, hP, hx, hlo, hup,
    certified_bounds (fun _ _ => by norm_num) hP hx hlo hup 0⟩

/-- NEGATIVE (Stage 1090): dropping the single named hypothesis `hP`
(`Productive A`) in the same one-good model breaks `certified_bounds`: with
input coefficient `1` and final demand `0`, the output `0` satisfies the
fixed-point equation and `1` passes both certificate checks, yet `1 ≤ 0`
fails, so the pair does not bracket the output. -/
theorem certified_bounds_NEGATIVE :
    (∀ g j : Fin 1, 0 ≤ (fun _ _ : Fin 1 => (1 : ℝ)) g j) ∧
    (∀ g : Fin 1, (fun _ : Fin 1 => (0 : ℝ)) g =
      mulVec (fun _ _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) g +
        (fun _ : Fin 1 => (0 : ℝ)) g) ∧
    (∀ g : Fin 1, (fun _ : Fin 1 => (1 : ℝ)) g ≤
      mulVec (fun _ _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) g +
        (fun _ : Fin 1 => (0 : ℝ)) g) ∧
    (∀ g : Fin 1, mulVec (fun _ _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) g +
        (fun _ : Fin 1 => (0 : ℝ)) g ≤ (fun _ : Fin 1 => (1 : ℝ)) g) ∧
    ¬ ((fun _ : Fin 1 => (1 : ℝ)) 0 ≤ (fun _ : Fin 1 => (0 : ℝ)) 0 ∧
      (fun _ : Fin 1 => (0 : ℝ)) 0 ≤ (fun _ : Fin 1 => (1 : ℝ)) 0) := by
  refine ⟨fun _ _ => by norm_num, fun g => ?_, fun g => ?_, fun g => ?_, by norm_num⟩
  · simp only [mulVec, Fin.sum_univ_one]
    norm_num
  · simp only [mulVec, Fin.sum_univ_one]
    norm_num
  · simp only [mulVec, Fin.sum_univ_one]
    norm_num

end CertifiedAlgorithms

#print axioms CertifiedAlgorithms.lower_certificate
#print axioms CertifiedAlgorithms.upper_certificate
#print axioms CertifiedAlgorithms.certified_bounds
#print axioms CertifiedAlgorithms.iterate_lower
#print axioms CertifiedAlgorithms.bisection_width
#print axioms CertifiedAlgorithms.witness_certified_bounds
#print axioms CertifiedAlgorithms.certified_bounds_NEGATIVE
