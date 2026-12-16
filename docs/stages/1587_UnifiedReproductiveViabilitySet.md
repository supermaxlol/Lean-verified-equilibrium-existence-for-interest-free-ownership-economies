# Stage 1587 - UnifiedReproductiveViabilitySet

# UnifiedReproductiveViabilitySet (Stage 1587)

TEER roadmap 1517--1616, Stage 1587: `UnifiedReproductiveViabilitySet`. Integrated stage. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `FiniteHorizonEndogenousExistence.kernelAt_mono` (imported from `FiniteHorizonEndogenousExistence`): it is horizon monotonicity of the finite-horizon kernel. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: imported kernel witness state in `KernelAt 1`, with `KernelAt 1 ⊆ KernelAt 0`.

**NEGATIVE.** `horizon_order_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: idle-hours state in `KernelAt 0` but not `KernelAt 1` reverses the inclusion.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `horizon_order_dropped_NEGATIVE` above. Composition: the `headline` proof applies `FiniteHorizonEndogenousExistence.kernelAt_mono`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `horizon_order_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `JointMargins`, `weakestJointMargin`; replaced `physical_without_financial_NEGATIVE` with `horizon_order_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `FiniteHorizonEndogenousExistence.kernelAt_mono` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `FiniteHorizonEndogenousExistence`: `FiniteHorizonEndogenousExistence.kernelAt_mono`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** kernel non-emptiness at general parameters; this remains a duplicate bridge.

**Not claimed.** No new proof of `FiniteHorizonEndogenousExistence.kernelAt_mono`, no measured-economy claim, and no claim that the witness numbers are measurements.
