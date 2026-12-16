# Stage 1500 — StochasticFormulaKernel

# Stochastic viability kernel (Stage 1500)

Roadmap 1467--1516 (Full Formula), Stage 1500: `StochasticFormulaKernel`. This is a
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

**Supplied:** the survival probability, the horizon, and the two stated buffer outcomes.
**Derived:** the survival product bound, the expected buffer bound, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, wired into `bridge_headline`; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim a stochastic kernel construction; this is the stated-probability layer over the landed kernel approximations. The witness numbers are
illustrative stated numbers, not measurements.

## Priority 3 fix

`survivalProb` and `expectedBuffer` are the scalar definitions and `stochastic_scalar` is the headline. `stochastic_scalar_phalf_necessary_NEGATIVE` replaces the off-model NEGATIVE and drops `hphalf : p ≤ 1 / 2` only. `witness_concrete` applies the headline. `bridge_witness` instantiates the approximation inclusion at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
