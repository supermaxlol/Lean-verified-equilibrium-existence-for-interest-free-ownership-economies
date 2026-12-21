# Stage 394: path uniqueness, heterogeneous patience, sharp constant (γ − 1)·tanh(Δ/4) < 1

Status: PARTIAL

Lean 4.35 + Mathlib. 7 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/PathUniquenessSharp.lean`](../../formal/PathUniquenessSharp.lean).

## What is proved

`unique_noissuance_sharp`: `g = 0`, patience in `[bL, bU]`, `0 < bL`, `e = √((bL/bU)^N)`. If
`(γ − 1)(1 − e) < 1 + e`, i.e. **`(γ − 1)·tanh(Δ/4) < 1`**, `Δ = N·log(bU/bL)`, any two
equilibria with positive returns coincide at every date. This is the Birkhoff–Hopf constant.

Admissible γ (γ < 1 + 1/tanh(Δ/4)):

| bL/bU | N = 10 | N = 30 | N = 100 |
|---|---|---|---|
| 0.99 | 40.8 | 14.3 | 5.06 |
| 0.95 | 8.84 | 3.73 | 2.17 |

Largest allowed spread `N·log(bU/bL)`: 2.197 at γ = 3, 1.022 at γ = 5, 0.446 at γ = 10.

## How

No Hilbert-metric library. `one_d` is a two-point inequality with an exact square certificate
`(1 − e²)wG = ((ν + eμ)w − e(μ + eν))² + (1 − e²)(μ + eν)²(τ − σw)`, `w = e² + (1 − e²)τ`;
`two_weight_sharp` reduces general paths to two-valued ones by splitting on coefficient signs;
stage 393's `klog` at `e` finishes.

## Limits (stated honestly)

* `g = 0` only.
* Sufficient condition only. Outside this region the underlying fixed-point map is numerically
  **not** a contraction (effective factor about 1.01 at γ = 3, 3.5 at γ = 10), so no contraction
  argument can cover every γ; that region needs a degree / P-matrix argument. No second
  equilibrium was found in 257 numerical searches. Open.
* `Nonempty H`, `0 < bL`, positive returns; uniqueness only (existence is stage 364).

Four tests (fix brief section 1). Witness:
`witness_unique_noissuance_sharp` checks every hypothesis at horizon
`N = 1` for `σ = 2`, `c = 6 / 7`, `γ = 3`, patience `![1, 4]` in
`[1, 4]` (so `e = Real.sqrt ((1 / 4) ^ 1) = 1 / 2` and the sharp
condition is `1 < 3 / 2`), starting distribution `![5 / 16, 1 / 8]`,
verifies the explicit equilibrium with return `8` and saving rates
`![1 / 5, 1 / 2]`, and applies `unique_noissuance_sharp` against an
arbitrary second equilibrium with positive returns. NEGATIVE:
`unique_noissuance_sharp_NEGATIVE` drops the named hypothesis
`hx0 : ∀ h, 0 ≤ x0 h` with signed starting holdings
`![40 / 9, -55 / 36]`; returns `1` and `8` are then both equilibria,
so uniqueness fails. The witness is at horizon one; it does not by
itself exhibit the every-horizon content. Composition: the file
imports stage 393 (and through it stage 389) and the headline composes
`pow_ratio`, `eq_to_fix` and `from_rho`; the witness equilibrium
itself is restated here. Hollow: the second equilibrium is arbitrary
and its equality with the explicit one is derived, not supplied.
