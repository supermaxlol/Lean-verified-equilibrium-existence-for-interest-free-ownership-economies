# Stage 394: path uniqueness, heterogeneous patience, sharp constant (γ − 1)·tanh(Δ/4) < 1

Status: PARTIAL

Lean 4.35 + Mathlib. 5 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/PathUniquenessSharp.lean`](../../formal/PathUniquenessSharp.lean).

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
