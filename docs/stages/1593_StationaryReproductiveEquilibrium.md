# Stage 1593 — StationaryReproductiveEquilibrium

# StationaryReproductiveEquilibrium (Stage 1593)

TEER roadmap 1517--1616, Stage 1593: `StationaryReproductiveEquilibrium`. stage integrated in v2.33, not
integrated into the formal library. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `stationary_reproductive_equilibrium` is wired directly to the audit-named existing
theorem `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium` (imported from `StationaryOwnershipEquilibrium`): it applies that theorem to
the same objects and derives the first conjuncts of the existence statement. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Duplicate scalar content reduced to the bridge/interface headline above plus the NEGATIVE and the concrete witness below; the remaining definition is kept only to state those two.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `stationaryMargin`, `stationaryMargin_below_required_NEGATIVE`, `stationary_reproductive_equilibrium`, `witness_concrete`.

**Supplied:** the hypotheses of `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `StationaryOwnershipEquilibrium`: `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium`, applied in `stationary_reproductive_equilibrium`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
