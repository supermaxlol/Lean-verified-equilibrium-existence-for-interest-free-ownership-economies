# Stage 1511 — FormulaCapstoneFinite

# Finite formula capstone (Stage 1511)

Roadmap 1467--1516 (Full Formula), Stage 1511: `FormulaCapstoneFinite`. This is a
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

**Supplied:** the finite-horizon buffer, detachment bound and kernel inclusion legs.
**Derived:** their finite assembly and the NEGATIVE where one leg fails.

**Built on.** `WholeDomainSuccessorClosure`, wired into `bridge_headline`; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim the infinite assembly or any empirical leg; finite assembly of stated legs only. The witness numbers are
illustrative stated numbers, not measurements.

## Priority 3 fix

`finiteFormulaLegs` and `finite_assembly` are the scalar definition and headline; the kernel leg remains the bridge headline. `finite_assembly_buffer_necessary_NEGATIVE` replaces the off-model membership NEGATIVE and drops `hb : 0 ≤ buffer` only. `witness_concrete` applies the headline. `bridge_witness` instantiates the kernel inclusion at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
