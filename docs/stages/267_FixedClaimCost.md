# Stage 267 — A fixed claim layered on ownership is strictly costly (log utility)

Status: PROVED

Lean 4.35 / Mathlib, 5 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

Setting: as in stage 266 — probabilities `π s > 0`, output `Y s > 0`, state prices
`π s / Y s`, a household of wealth `w` with expected log utility.

- `equity_strictly_optimal` — any affordable bundle that differs from `w * Y s` in some
  state gives strictly lower expected utility.
- `fixed_claim_differs` — if output differs across two states, a bundle `a * Y s - b`
  with `b ≠ 0` is not the ownership bundle.
- `fixed_claim_strictly_worse` — such a bundle, if affordable, is strictly worse than the
  ownership bundle, for the payer (`b > 0`) and the receiver (`b < 0`) alike.

Limits: log utility and common probabilities. The comparison is at the ownership state
prices; it does not say a fixed claim is harmful when beliefs or preferences differ.

Four tests: `witness_fixed_claim_strictly_worse` constructs probabilities
1/2, 1/2, output 2, 4, claim a = 1, b = 1 and wealth 3/4 satisfying every
hypothesis, then applies the headline. `fixed_claim_strictly_worse_NEGATIVE`
drops the named hypothesis b ≠ 0 (a = w = 1/2, b = 0) in the same model; the
bundle is then the ownership bundle and the strict loss fails. Composition
with earlier stages remains OPEN: this module is Mathlib-only and does not
import stage 266. No statement changed.
