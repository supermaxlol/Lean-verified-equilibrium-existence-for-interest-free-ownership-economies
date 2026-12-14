# Stage 783 — ConcaveApprox: concave utilities for continuous excess demand, to any precision (Gap D, concave variant)

Status: PROVED

File: [`formal/ConcaveApprox.lean`](../../formal/ConcaveApprox.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 5 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## What was open
Stage 763 (`ConcaveRevealed`) decomposes excess demand on the ε-interior `P` of the price cap into the demands of
consumers with continuous, monotone, CONCAVE utilities, but only when the excess demand is Lipschitz. The case of
merely continuous excess demand was OPEN (finding 89).

## Results
- `Pε_compact`: the ε-interior is compact.
- `infc_le`, `infc_ge`, `infc_abs_lip`: the inf-convolution `g(p) = inf_{q∈P} (f(q) + L‖p−q‖∞)` is L-Lipschitz and
  lies within δ of a continuous `f` on `P` when `L = 2M/η`. Here `M` bounds `f` and `η` is a uniform-continuity
  modulus for δ.
- `approx`: for every δ > 0 there is an excess demand `z̃` with `|z̃ − z| ≤ δ` coordinatewise on `P` that is bounded,
  Lipschitz on `P`, and satisfies Walras' law on `P`. Walras' law is restored by the projection
  `z̃ = g − (p·g) p`, which moves `g` by at most `(n+1)δ0`.
- `approx_decomposition`: `z̃` is exactly the excess demand of `|S|` consumers with continuous, monotone, concave
  utilities (763).

So every continuous excess demand on the ε-interior is, uniformly within any δ > 0, the excess demand of an economy
with concave utilities. The concave version of Debreu–Mantel–Sonnenschein holds up to arbitrary precision.

## Not claimed (OPEN)
An exact concave decomposition of a continuous excess demand that is not Lipschitz. Finding 89, Reny and Aumann show
that the infinite-data Afriat route can fail. So exact equality is not claimed.
