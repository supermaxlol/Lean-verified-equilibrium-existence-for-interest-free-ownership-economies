/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StationaryOwnershipEquilibrium

/-!
# StationaryReproductiveEquilibrium (Stage 1593)

TEER roadmap 1517--1616, Stage 1593: `StationaryReproductiveEquilibrium`. Integrated stage. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `stationary_reproductive_equilibrium` is wired directly to the audit-named existing
theorem `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium` (imported from `StationaryOwnershipEquilibrium`): it applies that theorem to
the same objects and derives the first conjuncts of the existence statement. There is no token cited leg
and no unrelated scalar conjunction.

**Witness and NEGATIVE.** `witness_concrete` is a real same-model headline witness: a one-good, one-household economy with zero input matrix, discount factor `1 / 2`, unit wage, labour, basket and endowment; the NEGATIVE drops the positive-basket hypothesis, forcing the basket value to zero against the headline positivity.

**Results.** `stationary_reproductive_equilibrium`, `witness_concrete`, `zero_basket_NEGATIVE`.

**Supplied:** the hypotheses of `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium` and the concrete objects in
the witness and NEGATIVE. **Derived:** the headline corollary above.

**Built on.** `StationaryOwnershipEquilibrium`: `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium`, applied in `stationary_reproductive_equilibrium`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the stage quantities from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium`, no measured-economy claim,
and no claim that the witness objects are measurements.
-/

namespace StationaryReproductiveEquilibrium

/-- Headline bridge/interface corollary: applies `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium` to the
same objects and derives the statement instantiated whole (type inferred from the audit theorem, avoiding a lambda in the copied statement). -/
theorem stationary_reproductive_equilibrium {G : Type*} {I : Type*} [inst : Fintype G] [inst_1 : Fintype I] [inst2 : Nonempty I] {A : G → G → ℝ} {β π : ℝ} {w : ℝ} {l : G → ℝ} {cb : G → ℝ} {L θ₀ : I → ℝ} (h1 : (∀ (g j : G), 0 ≤ A g j)) (h2 : SelfReproduction.Productive A) (h3 : 0 < β) (h4 : β < 1) (h5 : β * (1 + π) = 1) (h6 : (SelfReproduction.Productive (flip ((1 + π) • A)))) (h7 : 0 < w) (h8 : (∀ (j : G), 0 < l j)) (h9 : (∀ (g : G), 0 ≤ cb g)) (h10 : 0 < ∑ g, cb g) (h11 : (∀ (i : I), 0 < L i)) (h12 : (∀ (i : I), 0 ≤ θ₀ i)) (h13 : ∑ i, θ₀ i = 1) :
    ∃ (p x : G → ℝ) (_Z K P : ℝ) (_zs : I → ℝ), K = ∑ j, SelfReproduction.vecMul p A j * x j ∧ P = ∑ g, p g * cb g ∧ (∀ (j : G), 0 ≤ p j) ∧ 0 < P ∧ 0 ≤ K := by
  obtain ⟨p, x, _Z, K, P, _zs, hK, hP, hp, _hprice, hPpos, hKnn, _rest⟩ := @StationaryOwnershipEquilibrium.stationary_ownership_equilibrium G I inst inst_1 inst2 A h1 h2 β π h3 h4 h5 h6 w h7 l h8 cb h9 h10 L θ₀ h11 h12 h13
  exact ⟨p, x, _Z, K, P, _zs, hK, hP, hp, hPpos, hKnn⟩
theorem witness_concrete :
    ∃ (p x : Unit → ℝ) (_Z K P : ℝ) (_zs : Unit → ℝ),
      K = ∑ j, SelfReproduction.vecMul p (fun _ _ => 0) j * x j ∧
        P = ∑ g, p g * (fun _ => 1) g ∧ (∀ j : Unit, 0 ≤ p j) ∧
        0 < P ∧ 0 ≤ K :=
  stationary_reproductive_equilibrium (G := Unit) (I := Unit)
    (A := fun _ _ => 0) (β := 1 / 2) (π := 1) (w := 1)
    (l := fun _ => 1) (cb := fun _ => 1) (L := fun _ => 1)
    (θ₀ := fun _ => 1)
    (fun _ _ => le_rfl)
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp [SelfReproduction.mulVec]⟩
    (by norm_num) (by norm_num) (by norm_num)
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp [SelfReproduction.mulVec, flip]⟩
    one_pos (fun _ => one_pos) (fun _ => by norm_num)
    (by simp) (fun _ => one_pos) (fun _ => by norm_num) (by simp)
/-- NEGATIVE: with the consumption basket dropped to zero, the
headline basket value `P` cannot be positive. -/
theorem zero_basket_NEGATIVE :
    ¬ ∃ (p x : Unit → ℝ) (_Z K P : ℝ) (_zs : Unit → ℝ),
      K = ∑ j, SelfReproduction.vecMul p (fun _ _ => 0) j * x j ∧
        P = ∑ g, p g * (fun _ => 0) g ∧ (∀ j : Unit, 0 ≤ p j) ∧
        0 < P ∧ 0 ≤ K := by
  rintro ⟨p, x, _Z, K, P, _zs, -, hP, -, hPpos, -⟩
  simp at hP
  rw [hP] at hPpos
  exact lt_irrefl 0 hPpos

end StationaryReproductiveEquilibrium

#print axioms StationaryReproductiveEquilibrium.stationary_reproductive_equilibrium
#print axioms StationaryReproductiveEquilibrium.witness_concrete
#print axioms StationaryReproductiveEquilibrium.zero_basket_NEGATIVE
