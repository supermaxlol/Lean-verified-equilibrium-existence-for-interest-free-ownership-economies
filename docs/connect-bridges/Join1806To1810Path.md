# Connect bridge Join1806To1810Path

Author: Shehzad Ahmed
Status: PARTIAL. Counts unchanged 0 / 2 / 10. No label
upgraded. Not a numbered stage.

## Semantic specification

Stage 1806 restated Stage 1803 on duplicate `Prim`/`State`
types with only a one-step coordinate identification. This
bridge migrates its path, viability kernel, boundedness,
discounted-shadow TVC and restricted Strong legs onto the
genuine Stage 1810 successor path in Stage 1803 types:
inverse identifications with round trips, successor-state
equality, path identification at every date, viability,
kernel membership iff, kernel invariance and maximality,
boundedness iff, TVC iff, and
`restricted_strong_on_1810_path_PARTIAL` with every leg in
Stage 1803 functions. Composes Stage 1806 `path_viable`,
`kernel_invariant`, `kernel_maximal`, `successor_eq_1803`,
`witness_concrete`. Since the connect round, Stage 1806
`claimPrice`/`sector`/`active` are abbreviations of the
Stage 1803 definitions, so those coordinate equalities are
`rfl` regression tests.

## Supplied vs derived

Supplied, unchanged and not derived: `Restrictions`,
per-date positive base, time homogeneity, contraction and
shadow bounds. Derived here: only the transport itself; no
new economic coordinate is supplied or lost (round trips).

## Witness and NEGATIVE

Witness: successor K = 5/4, viable at date 1, claim price
1/2, aggregate saving 3/4, on the Stage 1810 path.
NEGATIVE: the Euler candidate and the zero-base failure
survive migration; dropping the positive-base hypothesis,
successor shares sum to 0, not 1 (concrete).

## Not claimed

Derivation of `Restrictions` or per-date positivity from
primitives; that remains the named next step or a
NEGATIVE bound. No Strong existence upgrade.
