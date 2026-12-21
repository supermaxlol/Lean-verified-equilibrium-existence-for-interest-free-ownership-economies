/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StakeSlash
import ChallengeRound
import CoalitionChallenge

/-!
# Conditions for truthful reporting (Stage 1052)

* `quadratic_proper`: an attester who believes an event has probability `p` and is paid by the
  quadratic score maximises its expected payment by reporting `p`; the loss from reporting `q`
  is exactly `(q - p)^2`. Honest probability reports are optimal without any outside check.
* `slash_truthful`: with a challenge found with probability `c` and a stake `S` slashed, a
  bribe `b` for a false report is not worth taking when `b ≤ c S`.

Built on earlier stages: Stage 541's `truthful_equilibrium` (`truthful_541`), Stage 549's
`truth_dominant` (`challenge_549`) and Stage 553's `coalition_proof` (`coalition_553`).

**Not claimed here.** That attesters know the truth. Truthful means reporting what one believes.
-/

namespace TruthfulReporting

open scoped Classical

/-- Expected quadratic score of reporting `q` when the belief is `p`. -/
def score (p q : ℝ) : ℝ := -(p * (1 - q) ^ 2 + (1 - p) * q ^ 2)

theorem quadratic_proper (p q : ℝ) : score p p - score p q = (q - p) ^ 2 := by
  unfold score; ring

theorem quadratic_best (p q : ℝ) : score p q ≤ score p p := by
  nlinarith [quadratic_proper p q, sq_nonneg (q - p)]

theorem slash_truthful {b c S : ℝ} (h : b ≤ c * S) : b - c * S ≤ 0 := by linarith

/-- Stage 541: truthful reporting is an equilibrium under stake slashing. -/
alias truthful_541 := StakeSlash.truthful_equilibrium
/-- Stage 549: with a challenge round, the truth is dominant. -/
alias challenge_549 := ChallengeRound.truth_dominant
/-- Stage 553: the challenge round is coalition proof. -/
alias coalition_553 := CoalitionChallenge.coalition_proof

/-- Composition (fix-brief alias round): `quadratic_best` composed with Stage 541's
`truthful_equilibrium` (`truthful_541`), applied in the proof: the quadratic score is
proper and unanimous truthful reporting is a one-shot equilibrium. -/
theorem quadratic_truthful_composition {A : Type*} [Fintype A] {p q R S g : ℝ} {k : ℕ}
    (hRS : -S ≤ R) (hk2 : 2 ≤ k) (hkn : k + 1 ≤ Fintype.card A) (θ : Bool) :
    score p q ≤ score p p ∧ ∀ (a : A) b,
      StakeSlash.pay R S g k (Function.update (fun _ : A => θ) a b) a
        ≤ StakeSlash.pay R S g k (fun _ : A => θ) a :=
  ⟨quadratic_best p q, truthful_541 (A := A) hRS hk2 hkn θ⟩

/-- Witness for `quadratic_truthful_composition`: three attesters, `k = 2`, `R = S = 1`,
`g = 0`, `θ = true`, `p = 1/2`, `q = 1/4`; hypotheses checked and the composition applied. -/
theorem quadratic_truthful_composition_witness :
    (-(1 : ℝ) ≤ 1) ∧ 2 ≤ 2 ∧ 2 + 1 ≤ Fintype.card (Fin 3) ∧
      score (1 / 2) (1 / 4) ≤ score (1 / 2) (1 / 2) ∧ ∀ (a : Fin 3) b,
        StakeSlash.pay 1 1 0 2 (Function.update (fun _ : Fin 3 => true) a b) a
          ≤ StakeSlash.pay 1 1 0 2 (fun _ : Fin 3 => true) a := by
  obtain ⟨hscore, hpay⟩ := quadratic_truthful_composition (A := Fin 3) (p := 1 / 2)
    (q := 1 / 4) (R := 1) (S := 1) (g := 0) (k := 2) (by norm_num) (by norm_num)
    (by simp) true
  refine ⟨by norm_num, by norm_num, by simp, hscore, fun a b => ?_⟩
  have hupd : Function.update (fun _ : Fin 3 => true) a b
      = @Function.update (Fin 3) (fun _ => Bool)
          (fun x y => Classical.propDecidable (x = y)) (fun _ : Fin 3 => true) a b := by
    funext x
    by_cases hx : x = a <;> simp [Function.update, hx]
  rw [hupd]
  exact hpay a b

/-- NEGATIVE for `slash_truthful`: with the named hypothesis `h` (`b ≤ c * S`) dropped, the
conclusion does not hold for all bribes, challenge rates and stakes: at `b = 5`, `c = S = 1`
the bribe exceeds the expected slash and deterrence fails. -/
theorem slash_truthful_NEGATIVE : ¬ ∀ b c S : ℝ, b - c * S ≤ 0 := by
  intro h
  have h5 := h 5 1 1
  norm_num at h5

/-- NEGATIVE for the stage composition `quadratic_truthful_composition`: dropping its named
hypothesis `hk2` (`2 ≤ k`), with `hRS` and `hkn` still holding, the composed conclusion fails.
At threshold `k = 1`, `R = 2`, `S = 1`, `g = 5`, truth no, three attesters, the score leg
still holds at `p = 1/2`, `q = 1/4` but the payment leg fails: Stage 541's own NEGATIVE
`StakeSlash.truthful_equilibrium_NEGATIVE` (attester `0` gains by deviating), reused here. -/
theorem quadratic_truthful_composition_NEGATIVE_dropping_hk2 :
    ¬ ∀ (p q R S g : ℝ) (k : ℕ), -S ≤ R → k + 1 ≤ Fintype.card (Fin 3) → ∀ θ : Bool,
      score p q ≤ score p p ∧ ∀ (a : Fin 3) b,
        StakeSlash.pay R S g k (Function.update (fun _ : Fin 3 => θ) a b) a
          ≤ StakeSlash.pay R S g k (fun _ : Fin 3 => θ) a := by
  intro h
  have hpay := (h (1 / 2) (1 / 4) 2 1 5 1 (by norm_num) (by simp) false).2
  have h0 := hpay 0 true
  have hacc1 : StakeSlash.acc 1 (Function.update (fun _ : Fin 3 => false) 0 true) = true := by
    decide
  have hacc0 : StakeSlash.acc 1 (fun _ : Fin 3 => false) = false := by decide
  simp [StakeSlash.pay, hacc1, hacc0] at h0
  norm_num at h0

end TruthfulReporting

#print axioms TruthfulReporting.quadratic_proper
#print axioms TruthfulReporting.quadratic_best
#print axioms TruthfulReporting.slash_truthful
#print axioms TruthfulReporting.truthful_541
#print axioms TruthfulReporting.challenge_549
#print axioms TruthfulReporting.coalition_553
#print axioms TruthfulReporting.quadratic_truthful_composition
#print axioms TruthfulReporting.quadratic_truthful_composition_witness
#print axioms TruthfulReporting.slash_truthful_NEGATIVE
#print axioms TruthfulReporting.quadratic_truthful_composition_NEGATIVE_dropping_hk2
