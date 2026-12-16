# Stage 1581 — GovernancePreferenceAndPayoffEquilibrium

# GovernancePreferenceAndPayoffEquilibrium (Stage 1581)

TEER roadmap 1517--1616, Stage 1581: `GovernancePreferenceAndPayoffEquilibrium`. stage integrated in v2.33, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `MarkovGovernance.mixed_stationary_equilibrium_exists` (imported from `MarkovGovernance`): it applies that theorem to
the same objects and derives the quantified statement, instantiated whole. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `GovernancePayoffs`, `stabilityMargin`, `stabilityMargin_pos`, `chosen_gt_of_margin_pos`, `stabilityMargin_le_payoff_gap`, `profitable_deviation_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `MarkovGovernance.mixed_stationary_equilibrium_exists` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `MarkovGovernance`: `MarkovGovernance.mixed_stationary_equilibrium_exists`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `MarkovGovernance.mixed_stationary_equilibrium_exists`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
