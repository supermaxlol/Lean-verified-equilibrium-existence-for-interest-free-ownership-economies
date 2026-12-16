# Stage 1512 — FormulaCapstoneInfinite

# Infinite formula capstone (Stage 1512)

Roadmap 1467--1516 (Full Formula), Stage 1512: `FormulaCapstoneInfinite`. This is a
stage integrated in v2.33 for that roadmap; it is integrated in v2.33 into the formal
library and it does not claim the neighbouring stages, which are
mentioned in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and wires `bridge_headline` to a landed result; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The landed leg is used in the bridge headline, not re-derived.

**Supplied:** a stated buffer sequence non-negative at every horizon and the landed approximation antitonicity, bridge_headline.
**Derived:** the all-horizons assembly and the NEGATIVE separating finite checks from all horizons.

**Built on.** `WholeDomainSuccessorClosure`, wired into `bridge_headline`; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that a real buffer sequence stays non-negative; that is the supplied all-horizons hypothesis. The witness numbers are
illustrative stated numbers, not measurements.

## Priority 3 fix

`allHorizons` and `all_horizons_of_nonneg` are the scalar definition and headline. `finite_checks_not_infinite_NEGATIVE` drops the all-horizons hypothesis `h` only; finite checks hold and horizon eight fails. `witness_concrete` applies the headline. `bridge_witness` instantiates the approximation inclusion at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
