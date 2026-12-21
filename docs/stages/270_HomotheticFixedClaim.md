# Stage 270 — Strict cost of a fixed claim for strictly concave homothetic utility

Status: PROVED

Lean 4.35 / Mathlib, 5 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

Setting: stage 268 with the supergradient inequality strict off the diagonal
(`u a < u b + m b * (a - b)` for `a ≠ b`), `π s > 0`.

- `share_strictly_optimal` — any affordable bundle that differs from the share bundle in
  some state gives strictly lower expected utility.
- `fixed_claim_strictly_worse` — a bundle `a * Y s - b` with `b ≠ 0`, when output
  differs across two states, is strictly worse than the share bundle of the same cost.
- `log_strict_supergradient` — log utility satisfies the strict hypothesis.

Limits: the hypotheses are verified for log utility only. Identical preferences and
common probabilities.

Four tests: `witness_fixed_claim_strictly_worse` constructs log utility
with m y = 1 / y, probabilities 1/2, 1/2, output 2, 4, share 3/4 and claim
a = 1, b = 1 satisfying every hypothesis (using
`log_strict_supergradient`), then applies the headline.
`fixed_claim_strictly_worse_NEGATIVE` drops the named hypothesis b ≠ 0
(a = w = 1/2, b = 0) in the same model; the strict loss then fails.
Composition with earlier stages remains OPEN: this module is Mathlib-only
and does not import stages 267 or 268. No statement changed.
