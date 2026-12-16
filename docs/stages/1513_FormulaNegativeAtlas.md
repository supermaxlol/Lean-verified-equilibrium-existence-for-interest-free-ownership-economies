# Stage 1513 — FormulaNegativeAtlas

# Atlas of formula negatives (Stage 1513)

Roadmap 1467--1516 (Full Formula), Stage 1513: `FormulaNegativeAtlas`. This is a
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

**Supplied:** the same-model NEGATIVE theorems and concrete witnesses of Stages 1493, 1494, 1502, 1509 and 1510, imported and applied.
**Derived:** their joint atlas statement and joint witness.

**Built on.** `FiniteHorizonEndogenousExistence`, wired into the headline, and Stages 1493, 1494, 1502, 1509 and 1510, imported for the atlas NEGATIVE and witness. No import cycle: none of those stages imports this stage.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that these are the only negatives; the atlas assembles stated ones, it does not claim completeness. The witness numbers are
illustrative stated numbers, not measurements.

## Priority 3 fix

`negative_atlas_NEGATIVE` now imports and applies the same-model NEGATIVE theorems of Stages 1493, 1494, 1502, 1509 and 1510; no bare arithmetic leg remains. `witness_concrete` imports and applies their concrete witnesses. `bridge_witness` instantiates the kernel inclusion at the landed stationary witness economy; kernel membership is OPEN. No import cycle: none of the imported stages imports this stage. Status remains PARTIAL.
