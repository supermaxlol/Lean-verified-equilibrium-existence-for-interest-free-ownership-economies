# Stage 1591 - ReproductiveKernelExistence

# ReproductiveKernelExistence (Stage 1591)

TEER roadmap 1517--1616, Stage 1591: `ReproductiveKernelExistence`. Integrated stage. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `FiniteHorizonEndogenousExistence.finite_existence_from_kernel` (imported from `FiniteHorizonEndogenousExistence`): it gives a finite-horizon equilibrium from kernel membership, parameter validity and positive floors. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: imported kernel witness at horizon `1` with an equilibrium starting at the witness state.

**NEGATIVE.** `kernel_membership_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: idle-hours state is in the domain, outside `KernelAt 1`, and starts no horizon-one equilibrium.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `kernel_membership_dropped_NEGATIVE` above. Composition: the `headline` proof applies `FiniteHorizonEndogenousExistence.finite_existence_from_kernel`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `kernel_membership_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `ExistenceMargins`, `weakestExistenceMargin`; replaced `boundary_not_interior_NEGATIVE` with `kernel_membership_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `FiniteHorizonEndogenousExistence.finite_existence_from_kernel` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `FiniteHorizonEndogenousExistence`: `FiniteHorizonEndogenousExistence.finite_existence_from_kernel`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** kernel existence from primitives at general parameters; this remains a duplicate bridge.

**Not claimed.** No new proof of `FiniteHorizonEndogenousExistence.finite_existence_from_kernel`, no measured-economy claim, and no claim that the witness numbers are measurements.
