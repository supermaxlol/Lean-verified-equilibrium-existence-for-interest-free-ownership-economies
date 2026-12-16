# Stage 1492 — HoldoutDiscipline

# Holdout discipline and multiplicity control (Stage 1492)

Roadmap 1467--1516 (Full Formula), Stage 1492: `HoldoutDiscipline`. This is a
stage integrated in v2.33 for that roadmap; it is integrated in v2.33 into the formal
library and it does not claim the neighbouring stages, which are
headline in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and wires its headline to a landed result; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The headline landed leg is composed, not re-derived.

**Supplied:** the familywise level, the number of comparisons, the stated p-value and the holdout error bound.
**Derived:** the adjusted threshold, its monotonicity in the number of comparisons, and the NEGATIVE.

**Built on.** `FiniteHorizonEndogenousExistence`, wired into the headline; neighbouring stages
1467--1516 are prose-headline only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that any particular empirical claim survives its holdout; this stage formalises the discipline, it does not run the test. The witness numbers are
illustrative stated numbers, not measurements.

## Priority 3 fix

`pass_adjusted_pass_level` is the scalar headline. `unadjusted_pass_adjusted_fail_NEGATIVE` drops `hm : 1 ≤ m` only; adjusted pass holds and the level conclusion fails. `witness_concrete` applies the headline. `bridge_witness` instantiates `holdout_discipline` at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
