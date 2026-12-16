# Stage 1494 — DetachmentPrediction

# Reconciliation delay to detachment prediction (Stage 1494)

Roadmap 1467--1516 (Full Formula), Stage 1494: `DetachmentPrediction`. This is a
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

**Supplied:** the valuation, the reconciled value, the delay and the stated sensitivity bound.
**Derived:** the detachment, its delay bound, monotonicity in delay, and the NEGATIVE.

**Built on.** `CanonicalEconomicState`, wired into the headline; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that the sensitivity bound holds in any measured system; that bound is supplied, not derived here. The witness numbers are
illustrative stated numbers, not measurements.

## Priority 3 fix

`detachment_le_of_delay` is the scalar headline. `stale_valuation_detached_NEGATIVE` drops `h : v ≤ r + sens * delay` only. `witness_concrete` applies the headline. `bridge_witness` applies `bridge_headline` at the landed witness state. Status remains PARTIAL.
