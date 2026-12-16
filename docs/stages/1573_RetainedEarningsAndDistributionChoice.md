# Stage 1573 - RetainedEarningsAndDistributionChoice

# RetainedEarningsAndDistributionChoice (Stage 1573)

TEER roadmap 1517--1616, Stage 1573: `RetainedEarningsAndDistributionChoice`. Integrated stage. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `EscReplacementAndDistribution.distributions_only_free` (imported from `EscReplacementAndDistribution`): it is the distribution bundle: distributions only from free cash, cash safety after distribution, and share-weighted totals. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: free cash `7`, distribution `2`, buffer need `1`, equal shares over two holders.

**NEGATIVE.** `share_sum_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: shares `1, 1` sum to `2` and the weighted total is `4`, not `2`.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `share_sum_dropped_NEGATIVE` above. Composition: the `headline` proof applies `EscReplacementAndDistribution.distributions_only_free`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `witnessBook`, `witnessLines`, `headline`, `share_sum_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `SurplusAllocation`, `allocationResidual`, `allocationResidual_eq_zero`, `allocationResidual_nonneg`, `allocations_le_of_residual_nonneg`; replaced `over_distribution_NEGATIVE` with `share_sum_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `EscReplacementAndDistribution.distributions_only_free` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `EscReplacementAndDistribution`: `EscReplacementAndDistribution.distributions_only_free`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving the retained-earnings choice itself, rather than the distribution constraints at supplied lines.

**Not claimed.** No new proof of `EscReplacementAndDistribution.distributions_only_free`, no measured-economy claim, and no claim that the witness numbers are measurements.
