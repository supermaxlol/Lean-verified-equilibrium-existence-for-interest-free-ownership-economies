# Stage 1581 - GovernancePreferenceAndPayoffEquilibrium

# GovernancePreferenceAndPayoffEquilibrium (Stage 1581)

TEER roadmap 1517--1616, Stage 1581: `GovernancePreferenceAndPayoffEquilibrium`. Integrated stage. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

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
