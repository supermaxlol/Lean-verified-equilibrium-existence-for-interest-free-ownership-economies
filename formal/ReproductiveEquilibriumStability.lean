/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import TatonnementStability

/-!
# ReproductiveEquilibriumStability (Stage 1594)

TEER roadmap 1517--1616, Stage 1594: `ReproductiveEquilibriumStability`. Integrated stage. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `reproductive_equilibrium_stability` is wired directly to the audit-named existing
theorem `TatonnementStability.tatonnement_distance_antitone` (imported from `TatonnementStability`): it applies that theorem to
the same objects and derives the antitone distance bound at two dates. There is no token cited leg
and no unrelated scalar conjunction.
Note: audit namespace corrected: theorem lives in namespace TatonnementStability.
**Witness and NEGATIVE.** `witness_concrete` is a real same-model headline witness: one good, zero excess demand, equilibrium price zero and the constant price path at one, so the squared distance does not increase; the NEGATIVE drops the equilibrium dynamics and moves the price away, so the distance strictly increases.

**Results.** `reproductive_equilibrium_stability`, `witness_concrete`, `moving_away_NEGATIVE`.

**Supplied:** the hypotheses of `TatonnementStability.tatonnement_distance_antitone` and the concrete objects in
the witness and NEGATIVE. **Derived:** the headline corollary above.

**Built on.** `TatonnementStability`: `TatonnementStability.tatonnement_distance_antitone`, applied in `reproductive_equilibrium_stability`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the stage quantities from the canonical economy, the full roadmap dynamics, and empirical
measurement.

**Not claimed.** No new proof of `TatonnementStability.tatonnement_distance_antitone`, no measured-economy claim,
and no claim that the witness objects are measurements.
-/

namespace ReproductiveEquilibriumStability

/-- Headline bridge/interface corollary: applies `TatonnementStability.tatonnement_distance_antitone` to the
same objects and derives the statement instantiated whole (type inferred from the audit theorem, avoiding a lambda in the copied statement). -/
theorem reproductive_equilibrium_stability {S : Type*} [inst : Fintype S] (z : (S → ℝ) → S → ℝ) (pstar : S → ℝ) (p : ℝ → S → ℝ) (h1 : (∀ (q : S → ℝ), ∑ s, q s * z q s = 0)) (h2 : (∀ (q q' : S → ℝ), ∑ s, q s * z q' s ≤ 0 → z q' ≠ z q → 0 < ∑ s, q' s * z q s)) (h3 : (∀ (s : S), z pstar s = 0)) (h4 : (∀ (t : ℝ) (s : S), HasDerivAt (flip p s) (z (p t) s) t)) :
    ∀ a b : ℝ, a ≤ b → TatonnementStability.dist2 pstar (p b) ≤ TatonnementStability.dist2 pstar (p a) := by
  intro a b hab
  exact @TatonnementStability.tatonnement_distance_antitone S inst z h1 h2 pstar h3 p h4 a b hab
theorem witness_concrete :
    @TatonnementStability.dist2 Unit _ (fun _ => 0)
        ((fun _ _ => (1 : ℝ)) 1) ≤
      @TatonnementStability.dist2 Unit _ (fun _ => 0)
        ((fun _ _ => (1 : ℝ)) 0) ∧
      @TatonnementStability.dist2 Unit _ (fun _ => 0)
        ((fun _ _ => (1 : ℝ)) 0) = 1 := by
  constructor
  · exact reproductive_equilibrium_stability (S := Unit)
      (fun _ _ => 0) (fun _ => 0) (fun _ _ => 1)
      (fun q => by simp) (fun q q' _ hne => absurd rfl hne)
      (fun _ => rfl)
      (fun t s => by
        show HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t
        exact hasDerivAt_const t (1 : ℝ))
      0 1 (by norm_num)
  · simp [TatonnementStability.dist2]
/-- NEGATIVE: without the tatonnement dynamics, the price path
`t ↦ t` moves away from the equilibrium price zero and the
squared distance increases. -/
theorem moving_away_NEGATIVE :
    ¬ @TatonnementStability.dist2 Unit _ (fun _ => 0)
        ((fun t _ => t) 1) ≤
      @TatonnementStability.dist2 Unit _ (fun _ => 0)
        ((fun t _ => t) 0) := by
  simp [TatonnementStability.dist2]

end ReproductiveEquilibriumStability

#print axioms ReproductiveEquilibriumStability.reproductive_equilibrium_stability
#print axioms ReproductiveEquilibriumStability.witness_concrete
#print axioms ReproductiveEquilibriumStability.moving_away_NEGATIVE
