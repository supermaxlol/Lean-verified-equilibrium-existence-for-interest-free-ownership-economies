/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import CertifiedAlgorithms
import ShockSharing

/-!
# Robustness to parameter uncertainty (Stage 1093)

**Status: PROVED.**

In the productive network of Stage 1070, fix the productivity witness `xb > 0` with
`A xb < xb` and its slack `d = xb - A xb > 0`.

* `output_upper_robust`: if demand rises by at most `ε d`, gross output rises by at most `ε xb`.
* `output_lower_robust`: if demand falls by at most `ε d`, gross output falls by at most `ε xb`.
* `output_robust`: together, demand within `ε d` of `c` keeps output within `ε xb` of the
  equilibrium output, in every good. The bound is linear in `ε`.

**Built on earlier stages.** The certificates of Stage 1090. Under ownership a loss short of total
value leaves both sides with something (Stage 361, `equity_survives_361`), while under debt a loss
at least the equity wipes the entrepreneur out (`debt_wipeout_361`).

**Not claimed here.** Robustness to changes in the technology `A` itself beyond Stage 1078's
monotonicity.
-/

noncomputable section
open scoped BigOperators

namespace ParameterRobustness

open SelfReproduction

variable {G : Type*} [Fintype G]

theorem mulVec_add_smul (A : G → G → ℝ) (x y : G → ℝ) (e : ℝ) (g : G) :
    mulVec A (fun h => x h + e * y h) g = mulVec A x g + e * mulVec A y g := by
  unfold mulVec
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem output_upper_robust {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {xb : G → ℝ} {c c' x x' : G → ℝ} {e : ℝ}
    (hc : ∀ g, c' g ≤ c g + e * (xb g - mulVec A xb g))
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A x' g + c' g) (g : G) :
    x' g ≤ x g + e * xb g :=
  CertifiedAlgorithms.upper_certificate hA hP hx' (up := fun h => x h + e * xb h) (fun h => by
    rw [mulVec_add_smul]; have := hc h; have := hx h; nlinarith) g

theorem output_lower_robust {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {xb : G → ℝ} {c c' x x' : G → ℝ} {e : ℝ}
    (hc : ∀ g, c g - e * (xb g - mulVec A xb g) ≤ c' g)
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A x' g + c' g) (g : G) :
    x g - e * xb g ≤ x' g := by
  have := CertifiedAlgorithms.lower_certificate hA hP hx' (lo := fun h => x h + (-e) * xb h)
    (fun h => by rw [mulVec_add_smul]; have := hc h; have := hx h; nlinarith) g
  linarith

theorem output_robust {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {xb : G → ℝ} {c c' x x' : G → ℝ} {e : ℝ}
    (hc : ∀ g, |c' g - c g| ≤ e * (xb g - mulVec A xb g))
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A x' g + c' g) (g : G) :
    |x' g - x g| ≤ e * xb g := by
  rw [abs_le]
  have h1 := output_upper_robust hA hP (xb := xb) (e := e) (fun h => by linarith [(abs_le.mp (hc h)).2]) hx hx' g
  have h2 := output_lower_robust hA hP (xb := xb) (e := e) (fun h => by linarith [(abs_le.mp (hc h)).1]) hx hx' g
  constructor <;> linarith

alias equity_survives_361 := ShockSharing.equity_survives
alias debt_wipeout_361 := ShockSharing.debt_wipeout

/-- Witness (Stage 1093): `output_robust` applied by name in the one-good model
with input coefficient `1 / 2`, productivity bundle `xb = 2` (input requirement
`1`, slack `1`), demand rising from `1` to `3 / 2` with `e = 1 / 2`, and gross
output rising from `2` to `3`; every hypothesis, including productivity, is
checked. -/
theorem witness_output_robust :
    (∀ g j : Fin 1, 0 ≤ (fun _ _ : Fin 1 => (1 / 2 : ℝ)) g j) ∧
    Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) ∧
    (∀ g : Fin 1, |(fun _ : Fin 1 => (3 / 2 : ℝ)) g - (fun _ : Fin 1 => (1 : ℝ)) g| ≤
      (1 / 2) * ((fun _ : Fin 1 => (2 : ℝ)) g -
        mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) g)) ∧
    (∀ g : Fin 1, (fun _ : Fin 1 => (2 : ℝ)) g =
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) g +
        (fun _ : Fin 1 => (1 : ℝ)) g) ∧
    (∀ g : Fin 1, (fun _ : Fin 1 => (3 : ℝ)) g =
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (3 : ℝ)) g +
        (fun _ : Fin 1 => (3 / 2 : ℝ)) g) ∧
    |(fun _ : Fin 1 => (3 : ℝ)) 0 - (fun _ : Fin 1 => (2 : ℝ)) 0| ≤
      (1 / 2) * (fun _ : Fin 1 => (2 : ℝ)) 0 := by
  have hP : Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) :=
    ⟨fun _ : Fin 1 => (2 : ℝ), fun _ => by norm_num, fun g => by
      simp only [mulVec, Fin.sum_univ_one]
      norm_num⟩
  have hc : ∀ g : Fin 1, |(fun _ : Fin 1 => (3 / 2 : ℝ)) g -
        (fun _ : Fin 1 => (1 : ℝ)) g| ≤
      (1 / 2) * ((fun _ : Fin 1 => (2 : ℝ)) g -
        mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) g) :=
    fun g => by
      simp only [mulVec, Fin.sum_univ_one]
      norm_num
  have hx : ∀ g : Fin 1, (fun _ : Fin 1 => (2 : ℝ)) g =
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) g +
        (fun _ : Fin 1 => (1 : ℝ)) g := fun g => by
    simp only [mulVec, Fin.sum_univ_one]
    norm_num
  have hx' : ∀ g : Fin 1, (fun _ : Fin 1 => (3 : ℝ)) g =
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (3 : ℝ)) g +
        (fun _ : Fin 1 => (3 / 2 : ℝ)) g := fun g => by
    simp only [mulVec, Fin.sum_univ_one]
    norm_num
  exact ⟨fun _ _ => by norm_num, hP, hc, hx, hx',
    output_robust (fun _ _ => by norm_num) hP hc hx hx' 0⟩

/-- NEGATIVE (Stage 1093): dropping the single named hypothesis `hc` (demand
moves by at most `e` times the productivity slack) in the same one-good model
breaks `output_robust`: with the same coefficient `1 / 2`, bundle `xb = 2`,
`e = 1 / 2` and initial demand and output `1` and `2`, demand `3` gives output
`6`, a move of `4` against the bound `1`. -/
theorem output_robust_NEGATIVE :
    (∀ g j : Fin 1, 0 ≤ (fun _ _ : Fin 1 => (1 / 2 : ℝ)) g j) ∧
    Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) ∧
    ¬ (∀ g : Fin 1, |(fun _ : Fin 1 => (3 : ℝ)) g - (fun _ : Fin 1 => (1 : ℝ)) g| ≤
      (1 / 2) * ((fun _ : Fin 1 => (2 : ℝ)) g -
        mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) g)) ∧
    (∀ g : Fin 1, (fun _ : Fin 1 => (2 : ℝ)) g =
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) g +
        (fun _ : Fin 1 => (1 : ℝ)) g) ∧
    (∀ g : Fin 1, (fun _ : Fin 1 => (6 : ℝ)) g =
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (6 : ℝ)) g +
        (fun _ : Fin 1 => (3 : ℝ)) g) ∧
    ¬ |(fun _ : Fin 1 => (6 : ℝ)) 0 - (fun _ : Fin 1 => (2 : ℝ)) 0| ≤
      (1 / 2) * (fun _ : Fin 1 => (2 : ℝ)) 0 := by
  have hP : Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) :=
    ⟨fun _ : Fin 1 => (2 : ℝ), fun _ => by norm_num, fun g => by
      simp only [mulVec, Fin.sum_univ_one]
      norm_num⟩
  have hx : ∀ g : Fin 1, (fun _ : Fin 1 => (2 : ℝ)) g =
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) g +
        (fun _ : Fin 1 => (1 : ℝ)) g := fun g => by
    simp only [mulVec, Fin.sum_univ_one]
    norm_num
  have hx' : ∀ g : Fin 1, (fun _ : Fin 1 => (6 : ℝ)) g =
      mulVec (fun _ _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 1 => (6 : ℝ)) g +
        (fun _ : Fin 1 => (3 : ℝ)) g := fun g => by
    simp only [mulVec, Fin.sum_univ_one]
    norm_num
  exact ⟨fun _ _ => by norm_num, hP, fun hc => by
    have h0 := hc 0
    simp only [mulVec, Fin.sum_univ_one] at h0
    norm_num at h0, hx, hx', by norm_num⟩

end ParameterRobustness

#print axioms ParameterRobustness.mulVec_add_smul
#print axioms ParameterRobustness.output_upper_robust
#print axioms ParameterRobustness.output_lower_robust
#print axioms ParameterRobustness.output_robust
#print axioms ParameterRobustness.witness_output_robust
#print axioms ParameterRobustness.output_robust_NEGATIVE
