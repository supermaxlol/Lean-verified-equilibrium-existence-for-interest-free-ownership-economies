# Stage 1573 — RetainedEarningsAndDistributionChoice

# RetainedEarningsAndDistributionChoice (Stage 1573)

TEER roadmap 1517--1616, Stage 1573: `RetainedEarningsAndDistributionChoice`. stage integrated in v2.33, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `EscReplacementAndDistribution.distributions_only_free` (imported from `EscReplacementAndDistribution`): it applies that theorem to
the same objects and derives the quantified statement, instantiated whole. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `SurplusAllocation`, `allocationResidual`, `allocationResidual_eq_zero`, `allocationResidual_nonneg`, `allocations_le_of_residual_nonneg`, `over_distribution_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `EscReplacementAndDistribution.distributions_only_free` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `EscReplacementAndDistribution`: `EscReplacementAndDistribution.distributions_only_free`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `EscReplacementAndDistribution.distributions_only_free`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
