/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StakeSlash

/-!
# Reputation and repeated attestation (Stage 1058)

An attester earns `g > 0` each period it stays honest. A false report pays `b` once; it is then
found and the attester is excluded for good. Future periods are discounted by `δ ∈ [0, 1)`.

* `honest_value`: the value of honesty from tomorrow on is `δ g / (1 - δ)`.
* `reputation_deters`: a false report does not pay exactly when `b ≤ δ g / (1 - δ)`.
* `patience_helps`: a more patient attester is deterred by every bribe a less patient one is.
* `myopic_fails` (NEGATIVE): with `δ = 0` any positive bribe pays.

Built on earlier stages: Stage 541's `truthful_equilibrium` (`one_shot_541`), the one-shot
version with stakes.

**Not claimed here.** Imperfect detection. That excluded attesters cannot return under another name.
-/

open scoped Classical

namespace ReputationAttestation

theorem honest_value {δ g : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    HasSum (fun t : ℕ => δ ^ (t + 1) * g) (δ * g / (1 - δ)) := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (δ * g)
  convert h using 1
  · funext t; ring
  · field_simp

theorem reputation_deters {b δ g : ℝ} : b - δ * g / (1 - δ) ≤ 0 ↔ b ≤ δ * g / (1 - δ) := sub_nonpos

theorem patience_helps {δ δ' g : ℝ} (hg : 0 ≤ g) (h : δ ≤ δ') (h1 : δ' < 1) :
    δ * g / (1 - δ) ≤ δ' * g / (1 - δ') := by
  have a : 0 < 1 - δ := by linarith
  have b : 0 < 1 - δ' := by linarith
  rw [div_le_div_iff₀ a b]
  nlinarith [mul_nonneg hg (sub_nonneg.mpr h)]

theorem myopic_fails {b g : ℝ} (hb : 0 < b) : ¬ b ≤ 0 * g / (1 - 0) := by simpa using hb

/-- Stage 541: one-shot truthful equilibrium with stakes. -/
alias one_shot_541 := StakeSlash.truthful_equilibrium

/-- Composition (fix-brief alias round): `reputation_deters` composed with Stage 541's
`truthful_equilibrium` (`one_shot_541`), applied in the proof: the repeated-game bribe
bound deters, and unanimous truthful reporting is a one-shot equilibrium. -/
theorem reputation_one_shot_composition {A : Type*} [Fintype A] {b δ g R S gg : ℝ} {k : ℕ}
    (hb : b ≤ δ * g / (1 - δ)) (hRS : -S ≤ R) (hk2 : 2 ≤ k)
    (hkn : k + 1 ≤ Fintype.card A) (θ : Bool) :
    b - δ * g / (1 - δ) ≤ 0 ∧ ∀ (a : A) bb,
      StakeSlash.pay R S gg k (Function.update (fun _ : A => θ) a bb) a
        ≤ StakeSlash.pay R S gg k (fun _ : A => θ) a :=
  ⟨reputation_deters.mpr hb, one_shot_541 (A := A) hRS hk2 hkn θ⟩

/-- Witness for `reputation_one_shot_composition`: `b = 1`, `δ = 1/2`, `g = 2` (so the
reputation value is `2`); three attesters, `k = 2`, `R = S = 1`, `gg = 0`, `θ = true`;
hypotheses checked and the composition applied. -/
theorem reputation_one_shot_composition_witness :
    (1 : ℝ) ≤ (1 / 2) * 2 / (1 - 1 / 2) ∧ (-(1 : ℝ) ≤ 1) ∧ 2 ≤ 2 ∧
      2 + 1 ≤ Fintype.card (Fin 3) ∧
      (1 : ℝ) - (1 / 2) * 2 / (1 - 1 / 2) ≤ 0 ∧ ∀ (a : Fin 3) bb,
        StakeSlash.pay 1 1 0 2 (Function.update (fun _ : Fin 3 => true) a bb) a
          ≤ StakeSlash.pay 1 1 0 2 (fun _ : Fin 3 => true) a := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  obtain ⟨h1, h2⟩ := reputation_one_shot_composition (A := Fin 3) (b := 1) (δ := 1 / 2)
    (g := 2) (R := 1) (S := 1) (gg := 0) (k := 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) true
  refine ⟨h1, fun a bb => ?_⟩
  have e : Function.update (fun _ : Fin 3 => true) a bb =
      @Function.update (Fin 3) (fun _ => Bool)
        (fun x y => Classical.propDecidable (x = y)) (fun _ : Fin 3 => true) a bb := by
    funext x
    by_cases hx : x = a <;> simp [Function.update, hx]
  rw [e]
  exact h2 a bb

/-- NEGATIVE for `reputation_one_shot_composition`: dropping the named hypothesis `hb`
(`b ≤ δ * g / (1 - δ)`) in the same model breaks deterrence: at `b = 3`, `δ = 1/2`,
`g = 2`, `3 - 2 ≤ 0` is false, while the one-shot hypotheses still hold. -/
theorem reputation_one_shot_composition_NEGATIVE :
    ¬ ∀ (b δ g R S gg : ℝ) (k : ℕ), -S ≤ R → 2 ≤ k → k + 1 ≤ Fintype.card (Fin 3) →
      ∀ θ : Bool, b - δ * g / (1 - δ) ≤ 0 ∧ ∀ (a : Fin 3) bb,
        StakeSlash.pay R S gg k (Function.update (fun _ : Fin 3 => θ) a bb) a
          ≤ StakeSlash.pay R S gg k (fun _ : Fin 3 => θ) a := by
  intro h
  have h1 := (h 3 (1 / 2) 2 1 1 0 2 (by norm_num) (by norm_num) (by simp) true).1
  norm_num at h1

end ReputationAttestation

#print axioms ReputationAttestation.honest_value
#print axioms ReputationAttestation.reputation_deters
#print axioms ReputationAttestation.patience_helps
#print axioms ReputationAttestation.myopic_fails
#print axioms ReputationAttestation.one_shot_541
#print axioms ReputationAttestation.reputation_one_shot_composition
#print axioms ReputationAttestation.reputation_one_shot_composition_witness
#print axioms ReputationAttestation.reputation_one_shot_composition_NEGATIVE
