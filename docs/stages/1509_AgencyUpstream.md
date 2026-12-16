# Stage 1509 — AgencyUpstream

# Upstream agency (Stage 1509)

Roadmap 1467--1516 (Full Formula), Stage 1509: `AgencyUpstream`. This is a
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

**Supplied:** the stated redesign cost now, the stated downstream loss per period, and the horizon.
**Derived:** the net saving threshold for upstream redesign and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, wired into `bridge_headline`; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that upstream redesign pays in any particular life or institution; the threshold is derived, the inputs are supplied. The witness numbers are
illustrative stated numbers, not measurements.

## Priority 3 fix

`upstreamSaving_pos` is the scalar headline. `short_horizon_upstream_fails_NEGATIVE` drops `h : cost < n * loss` only. `witness_concrete` applies the headline. Bridge-leg witness is OPEN: `bridge_headline` needs a `GoodStates` hypothesis that no landed source witness supplies for a non-vacuous good set. Status remains PARTIAL.
