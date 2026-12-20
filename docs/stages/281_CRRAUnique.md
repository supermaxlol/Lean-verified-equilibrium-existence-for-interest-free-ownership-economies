# Stage 281 — With any CRRA utility, every interior equilibrium is a division of ownership

Status: PROVED

Lean 4.35 / Mathlib, 5 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. The stage-268, 270, 275, 279 and 280
sources are inlined.

Setting: exponent `p < 1`, `p ≠ 0`, felicity `1 / p * c ^ p` common to all households.

- `bernoulli_pos_strict` — `t ^ p < 1 + p * (t - 1)` for `0 < p < 1`, `t > 0`, `t ≠ 1`.
- `crra_strict_supergradient_all` — the strict supergradient inequality for every such
  `p` (stage 279 had it for `p < 0` only).
- `crra_equilibrium_is_ownership` — at any strictly positive prices, a strictly positive
  allocation that uses exactly output and is optimal for each household is a division of
  ownership: `x i s = w i * Y s` with `w i > 0`, `∑ w = 1`.

Limits: common exponent and common beliefs; the log case `p = 0` is not restated here
(stage 270 gives its strict inequality). Interior allocations, one date.

Four tests: `witness_crra_equilibrium_is_ownership` constructs exponent
p = -1, probabilities 1/2, 1/2, output 2, 4, the ownership prices and the
half-share allocation ![![1, 2], ![1, 2]], with optimality from the inlined
stage-268 share optimality and stage-279 supergradient inequality, then
applies the headline. `crra_equilibrium_is_ownership_NEGATIVE` drops the
named hypothesis `hsum` (the allocation uses exactly output): each
household holding all of output, ![![2, 4], ![2, 4]], is optimal at these
prices and satisfies every other hypothesis, but no shares summing to one
give this allocation. Composition with earlier stages remains OPEN: the
stage-268, 270, 275, 279 and 280 sources are inlined and this module does
not import those stage modules. Hollow test: the shares are derived
through the inlined equilibrium theorem and strict supergradient
inequality, not supplied. No statement changed.
