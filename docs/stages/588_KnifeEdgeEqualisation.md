# Stage 588: KnifeEdgeEqualisation

Status: PROVED

File: [`formal/KnifeEdgeEqualisation.lean`](../../formal/KnifeEdgeEqualisation.lean). Status: previously **compiled** (full compile against the repository imports: 0 errors, no sorryAx); with the witness and NEGATIVE below there are now 16 `#print axioms` audits, pending a compile verdict for the two new declarations in this round.

Label: **proved**, under the assumptions below.

**The knife-edge r(1 − lam) = 1 + lam for two households, and the exact criterion.** Stage 587 proved
equalisation when `r (1 − lam) < 1 + lam` and a persistent lead when `r (1 − lam) > 1 + lam`. On the
knife-edge the Möbius bound of 587 has exponent `r a = 1`, so there is no uniform contraction. The gap is
still strict: with `F(z) = a log z − log(lam + z) + log(1 + lam z)`,

  `((lam + ρ)/(1 + lam ρ))^r = ρ · exp(−r F(ρ))`,

and `F` is strictly increasing on `[1, ∞)` with `F(1) = 0` (derivative from 587). So
`φ(y) = (1 + y)(1 − exp(−r F(1 + y)))` is nondecreasing, nonnegative, and positive for `y > 0`.

(i) `slow_tendsto`: if `a_{t+1} ≤ max(a_t − c φ(a_t)/(t + 1), D_t)` with `D_t → 0` and `c > 0`, then
    `a_t → 0`. If the excess stayed above `δ/2`, the steps would sum to at least `c φ(δ/2)` times a tail
    of the harmonic series, which diverges. Once the excess is below `δ`, it stays there.
(ii) `PairEdge`, `ratio_tendsto_one`, `share_tendsto`: the argument of 587 with the contraction
     `1 + K(ρ − 1)` replaced by `ρ − φ(ρ − 1)`.
(iii) `power_knife_share_tendsto`: on the knife-edge both shares tend to 1/2.
(iv) `power_equalise_iff`: for `b > 0`, `r ≥ 0`, `0 < lam < 1`, shares equalise from every positive
     start if and only if `r (1 − lam) ≤ 1 + lam`. **This closes the n = 2 boundary.**

Numerics: convergence on the knife-edge is very slow. At lam = 0.3 with start ratio 20, the excess ratio
is still about 0.28 after 4·10^6 steps. No rate is claimed.

Still open: the closed-form global boundary for n ≥ 3 (bistable numerically, see 587).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 593: n ≥ 3 boundary: 593 gives inf_{ρ>1} log ρ / log q(ρ).
- Nothing in this note stays OPEN.

## Witness and NEGATIVE

Witness: `power_knife_share_tendsto_witness`.
Two households, `b = 1`, `lam = 1 / 2`, `r = 3`, on the knife-edge
`3 * (1 - 1 / 2) = 1 + 1 / 2`.
Every headline hypothesis (`hb`, `hl0`, `hl1`, `hcond`) is checked, and
`power_knife_share_tendsto` is applied by name: both shares tend to
`1 / 2` from every positive start.

NEGATIVE: `power_knife_share_tendsto_hcond_drop_NEGATIVE`.
The same model with `r = 4`, dropping the named hypothesis
`hcond : r * (1 - lam) = 1 + lam`; `hb`, `hl0` and `hl1` are retained.
Above the knife-edge some positive start keeps a lead (stage 587), so
both shares do not tend to `1 / 2` from every positive start.

Limits: the witness is exactly on the knife-edge at one parameter
point and gives no convergence rate; the NEGATIVE jumps to `r = 4`,
well above the edge, and its failing start is the one supplied by
stage 587 rather than a closed-form start.
