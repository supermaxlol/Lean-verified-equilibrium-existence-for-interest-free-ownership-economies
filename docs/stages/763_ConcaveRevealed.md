# Stage 763 — ConcaveRevealed: Concave utilities for equilibrium data (Gap D, concave variant)

Status: PROVED

File: [`formal/ConcaveRevealed.lean`](../../formal/ConcaveRevealed.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 8 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Lean module: `ConcaveRevealed` (imports `ContinuousRevealed`). Closes the concave variant for
Lipschitz excess demand.

## Statement

Let `P` be the `ε`-interior of the positive unit sphere (`p·p = 1`, every `p_s ≥ ε`). Let `z` be an
excess demand on `P` with Walras' law `p·z(p) = 0`, `|z_k| ≤ M`, and each coordinate `z_k`
`L`-Lipschitz on `P` in the Euclidean distance. Write `w_k(q) = (M/ε + 1) q_k + z_k(q)` and
`x_k(p) = w_k(p)(e_k − p_k p)` (the Debreu trades of Stages 372/606). Then for every `K > 0` with

  `8 (L_w/ε)² W ≤ K ε²`,  `L_w = M/ε + 1 + L`,  `W = M/ε + 1 + M`,

the functions

  `U_k(y) = inf_{p ∈ P} [ −e^{K p_k}/K + (e^{K p_k}/w_k(p)) p·y ]`

are finite, continuous, monotone and **concave** on `ℝ^S`, and `x_k(p)` maximises `U_k` on the
budget `{y : p·y ≤ 0}` for every `p ∈ P`. The trades add up to `z(p)`.

## Proof

**Afriat numbers.** Set `U_p = −F(p_k)` with `F(t) = e^{Kt}/K` and `λ_p = e^{K p_k}/w(p)`.
On the trade surface `p·dx = −w dp_k`, so the 1-form `λ p·dx` is closed exactly when `λ w` is a
function of `p_k`; this is why `λ ∝ 1/w`. If `U_q ≤ U_p + λ_p p·(x_q − x_p)` for all `p, q ∈ P`, then
`U = inf_p (U_p + λ_p p·(y − x_p))` is an infimum of affine functions with gradients `λ_p p > 0`, so it
is concave and monotone. It equals `U_q` at `x_q` (the `p = q` term and the inequality), and on the
budget of `p` it is at most `U_p + λ_p p·y ≤ U_p`. It is finite because the constants and slopes
are bounded on `P`, and a finite concave function on `ℝ^S` is continuous.

**The Afriat inequality.** Since `p·x_p = 0` and `p·x_q = w(q)(p_k − q_k p·q)`, it reads, with
`a = p_k`, `b = q_k`, `c = p·q`, `r = w(q)/w(p)`, after multiplying by `K e^{−Ka}`:

  `1 − K r (a − b c) ≤ e^{K(b − a)}`.                                              (∗)

Let `δ = |p − q|`, so `1 − c = δ²/2` and `a − bc = (a − b) + b δ²/2`. Lipschitz continuity of `w`
gives `|r − 1| ≤ A δ` with `A = L_w/ε`, and `ε ≤ w ≤ W` gives `r ≥ ε/W`. From the hypothesis on `K`
and `W ≥ ε`, also `8A² ≤ Kε`. Two exponential bounds are used: `e^x ≥ 1 + x`, and
`e^x ≥ (1 + x/2)²` for `x ≥ −2` (square `e^{x/2} ≥ 1 + x/2 ≥ 0`).

* `a < b`, `u = b − a`. By the second bound the right side of (∗) is at least `1 + Ku + K²u²/4`, so (∗)
  follows from `(r − 1)u ≤ Ku²/4 + r b δ²/2`. This is trivial if `r ≤ 1`. If `r > 1`, then
  `(r − 1)u ≤ A δ u` and `r b ≥ ε`, and
  `K(Ku²/4 + εδ²/2 − Aδu) = (Ku/2 − Aδ)² + δ²(Kε/2 − A²) ≥ 0`.
* `a ≥ b`, `r ≥ 1`. The left side is at most `1 − K(a − b) ≤ e^{K(b−a)}`.
* `a ≥ b`, `r < 1`, `Aδ ≤ 1/2`. Then `r ≥ 1/2`. If `K(a − b) ≥ 2`, then `K r (a − b) ≥ 1` and the
  left side is `≤ 0`. Otherwise the second bound gives `e^{K(b−a)} ≥ 1 − K(a − b) + K²(a − b)²/4`, and
  (∗) follows from `(1 − r)(a − b) − r b δ²/2 ≤ K(a − b)²/4`, which holds because
  `(1 − r)(a − b) ≤ Aδ(a − b)`, `r b δ²/2 ≥ εδ²/4` and
  `K(K(a−b)²/4 + εδ²/4 − Aδ(a−b)) = (K(a−b)/2 − Aδ)² + δ²(Kε/4 − A²) ≥ 0`.
* `a ≥ b`, `r < 1`, `Aδ > 1/2`. Then `4A²δ² > 1`, and
  `K r b δ²/2 ≥ K ε² δ²/(2W) ≥ 8A²δ²/2 > 1`, so the left side of (∗) is negative.

## Numerical check (scratchpad `t7b.py`)

Three goods, `ε = 0.2`, a smooth `z_k` with measured Lipschitz constant, 3,000 sampled prices:
minimum slack of (∗) over all 9 million pairs is `−4·10⁻¹⁶` (rounding on the diagonal) at the
proved `K` and at `K/50`, and `−0.074` at `K = 3`. A small `K` fails; the proved `K` works.

## Limits

* Lipschitz `z` is assumed. For `z` only continuous on the interior the concave question stays
  OPEN (the known infinite-data results give quasi-concave utilities only; Stage 637/647/648).
* The utilities are concave, not strictly concave.
* `K` is explicit but large (`K ≈ 8 L_w² W/ε⁴`).

## Status

PROVED. `ConcaveRevealed.lean` is Lean-clean: 0 errors, 0 `sorryAx`, 8 audited statements. Confirmed by the release CI build. This closes ledger item 7 (Gap D, concave variant) for excess demand that is Lipschitz on the ε-interior of the price sphere. The general (non-Lipschitz, infinite-data) case is still subject to finding 89.

## Witness / NEGATIVE backfill (check-first, this round)
No witness/NEGATIVE pair was present in `formal/ConcaveRevealed.lean`;
added `ConcaveRevealed.decomposition_witness` (one good, `ε = 1/2`,
`z = 0`, `M = L = 0`, `K = 128`, price `p = 1` in the `ε`-interior;
`decomposition` applied by name) and
`ConcaveRevealed.decomposition_without_walras_NEGATIVE` (same one-good
model with `z = 1`, `M = 1`, `K = 4608`, retaining nonemptiness, the
bound, the Lipschitz hypothesis and the `K` bound, dropping the named
hypothesis `hW : ∀ p ∈ P, dot p (z p) = 0`; at `p = 1` the dot product
is `1` and the trades sum to `0 ≠ 1`), each with a qualified
`#print axioms`. **Label mismatch flagged:** this note said PROVED while
the module header carried no Status line; a `Status: PROVED.` line has
been added to the header so header and note agree. Non-Lipschitz excess
demand remains OPEN as stated above.
Honest status of this round: the additions are **not compiled** (no local
compile run) and the new axiom audits are **not in evidence** until a
compile/CI verdict covers them.
