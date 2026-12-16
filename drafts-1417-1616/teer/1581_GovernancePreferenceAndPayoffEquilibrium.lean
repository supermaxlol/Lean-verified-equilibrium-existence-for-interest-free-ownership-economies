/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MarkovGovernance

/-!
# GovernancePreferenceAndPayoffEquilibrium (Stage 1581)

TEER roadmap 1517--1616, Stage 1581: `GovernancePreferenceAndPayoffEquilibrium`. Separate draft mirror, not integrated into the formal library. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `MarkovGovernance.mixed_stationary_equilibrium_exists` (imported from `MarkovGovernance`): it is existence of a mixed stationary voting equilibrium at discount below one. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: the imported three-cycle instance at discount `1 / 2`, adoption probability `1` everywhere.

**NEGATIVE.** `unit_discount_NEGATIVE` is a same-model hypothesis-drop counterexample: discount `1` with constant payoff `2` has no equilibrium value.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `unit_discount_NEGATIVE` above. Composition: the `headline` proof applies `MarkovGovernance.mixed_stationary_equilibrium_exists`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `unit_discount_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `GovernancePayoffs`, `stabilityMargin`, `stabilityMargin_pos`, `chosen_gt_of_margin_pos`, `stabilityMargin_le_payoff_gap`; replaced `profitable_deviation_NEGATIVE` with `unit_discount_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `MarkovGovernance.mixed_stationary_equilibrium_exists` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `MarkovGovernance`: `MarkovGovernance.mixed_stationary_equilibrium_exists`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving governance preferences and proposal rules from primitives.

**Not claimed.** No new proof of `MarkovGovernance.mixed_stationary_equilibrium_exists`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace GovernancePreferenceAndPayoffEquilibrium

/-- Headline bridge/interface corollary: applies
`MarkovGovernance.mixed_stationary_equilibrium_exists` to the same objects. -/
theorem headline {G : Type*} {I : Type*} [inst : Fintype G] [inst2 : Fintype I] [inst3 : DecidableEq I] {w : G → I → ℝ} {q : G → ℝ} {prop : G → G} {pay : G → I → ℝ} {β : ℝ} (h1 : (∀ (c : G) (i : I), 0 ≤ w c i)) (h2 : (∀ (c : G), 1 / 2 ≤ q c)) (h3 : 0 ≤ β) (h4 : β < 1) :
    ∀ (B : ℝ), 0 ≤ B → (∀ (c : G) (i : I), |pay c i| ≤ B) → Nonempty (MarkovGovernance.MixedStationaryVotingEquilibrium w q prop pay β) :=
  (@MarkovGovernance.mixed_stationary_equilibrium_exists G I inst inst2 inst3 w q prop pay β h1 h2 h3 h4)
/-- NEGATIVE (hypothesis drop): at discount factor `1`, one
constitution, one holder, weight `1`, quota `1 / 2`, identity
proposal and constant payoff `2`, the value equation reads
`V = 2 + V`, so no mixed stationary voting equilibrium exists.
The weight, quota and payoff-bound hypotheses still hold. -/
theorem unit_discount_NEGATIVE :
    ¬ (1 : ℝ) < 1 ∧
      ¬ Nonempty (MarkovGovernance.MixedStationaryVotingEquilibrium
          (fun _ _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ) / 2)
          id (fun _ _ : Fin 1 => (2 : ℝ)) 1) := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨eq⟩
  have h00 := congrFun (congrFun eq.value_eq 0) 0
  simp only [MarkovGovernance.valueOp, id_eq] at h00
  have h2 : eq.V 0 0 = 2 + eq.V 0 0 :=
    calc eq.V 0 0
        = 2 + 1 * ((1 - eq.p 0) * eq.V 0 0 + eq.p 0 * eq.V 0 0) := h00
      _ = 2 + eq.V 0 0 := by ring
  linarith

/-- Non-vacuity witness: the imported three-cycle governance
instance, weights `1 / 3`, quotas `1 / 2`, discount `1 / 2`,
payoffs bounded by `2`. `headline` gives a mixed stationary voting
equilibrium, and the imported witness exhibits one with adoption
probability `1` everywhere. -/
theorem witness_concrete :
    Nonempty (MarkovGovernance.MixedStationaryVotingEquilibrium
        (fun _ _ : Fin 3 => (1 : ℝ) / 3) (fun _ : Fin 3 => (1 : ℝ) / 2)
        MarkovGovernance.cyclePropG MarkovGovernance.cyclePayG (1 / 2)) ∧
      ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
          (fun _ _ : Fin 3 => (1 : ℝ) / 3) (fun _ : Fin 3 => (1 : ℝ) / 2)
          MarkovGovernance.cyclePropG MarkovGovernance.cyclePayG (1 / 2),
        ∀ c, eq.p c = 1 := by
  obtain ⟨hw, hq, hβ0, hβ1, hbound, eq, hp, -⟩ :=
    MarkovGovernance.markov_governance_witness
  exact ⟨headline hw hq hβ0 hβ1 2 (by norm_num) hbound, eq, hp⟩

end GovernancePreferenceAndPayoffEquilibrium

#print axioms GovernancePreferenceAndPayoffEquilibrium.headline
#print axioms GovernancePreferenceAndPayoffEquilibrium.unit_discount_NEGATIVE
#print axioms GovernancePreferenceAndPayoffEquilibrium.witness_concrete
