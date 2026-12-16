# Stage 1585 - InstitutionalSuccessionAndRecovery

# InstitutionalSuccessionAndRecovery (Stage 1585)

TEER roadmap 1517--1616, Stage 1585: `InstitutionalSuccessionAndRecovery`. Integrated stage. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `ConstitutionTransition.phase_in` (imported from `ConstitutionTransition`): it is the phase-in equivalence: keeping old capacity for `k` dates covers exactly when the reserve covers `k` times the bound increase. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: bound `0` to `1`, one phase-in date, reserve `1`, coverage holds.

**NEGATIVE.** `nonnegative_bound_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: lower bound `-1` makes coverage vacuous while the reserve inequality is false.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `nonnegative_bound_dropped_NEGATIVE` above. Composition: the `headline` proof applies `ConstitutionTransition.phase_in`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `nonnegative_bound_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `RecoveryPosition`, `recoveredCapacity`, `recovered_gt_damaged`, `recovered_eq_damaged`, `recovered_lt_damaged`; replaced `recovery_below_decay_NEGATIVE` with `nonnegative_bound_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `ConstitutionTransition.phase_in` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `ConstitutionTransition`: `ConstitutionTransition.phase_in`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** institutional succession and recovery dynamics beyond the phase-in equivalence.

**Not claimed.** No new proof of `ConstitutionTransition.phase_in`, no measured-economy claim, and no claim that the witness numbers are measurements.
