# Stage 606: a monotone, quasi-concave utility for each Debreu consumer, any bounded excess demand

Status: PARTIAL

File: [`formal/RevealedUtility.lean`](../../formal/RevealedUtility.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 7 clean audits, no sorryAx; 4 linter warnings, not errors).

It imports stage 372
`ContinuousMantel`.

## Result

Let `P` be any set of positive unit price vectors on which consumer `k`'s weight `w` is positive. Define

  `U_k(y) = − sup ({0} ∪ {p_k : p ∈ P, p · y ≤ 0})`,

minus the highest `k`-th price in `P` at which `y` is affordable.

* `U_trade`: `U_k(x_k(p)) = −p_k`. This uses stage 372 `step_lt`: if `x_k(p)` is affordable at `q ≠ p` then `q_k < p_k`.
* `rational`: at every `p ∈ P`, `x_k(p)` maximises `U_k` over the budget `p · y ≤ 0`.
* `mono`: `U_k` is monotone.
* `quasiconcave`: `U_k` is quasi-concave on all of `ℝ^S`, so preferences are convex.
* `decomposition`: take `P = {p ∈ Cap : p_s ≥ ε for all s}` and `A = M/ε + 1`. Then every Walras `z` with `|z_k| ≤ M`
  on `P` is the sum of `n` trades. Each trade exhausts its budget and maximises a real-valued, monotone,
  quasi-concave utility. Continuity of `z` and a Lipschitz bound are not needed.

## Erratum to stage 372 (published in v2.0+)

`ContinuousMantel.continuous_decomposition` assumes `hpk : ∀ k, ∀ q ∈ Cap, ε ≤ q k`, over the whole positive unit
sphere. With two or more goods, no `ε > 0` satisfies this, because points of `Cap` have arbitrarily small
coordinates. So the theorem holds only vacuously, although `docs/stages/372_ContinuousMantel.md` describes it as a
statement on the ε-interior. The supporting lemmas (`step_lt`, `warp`, `trade_injOn`, `no_cycle`, `rationalised`,
`positive_weight`) are unaffected. `positive_weight` already takes an arbitrary price set `P`. Stage 606 (v) is the
intended statement on the ε-interior, and it is stronger: it gives a monotone, quasi-concave utility in place of a
linear order. The v2.8 release notes record this erratum.

## Not claimed, still OPEN (Gap D)

* Continuity of `U_k`. As defined, `U_k` jumps where the affordable set in `P` changes.
* Strict convexity: `x_k(p)` is a maximiser, but uniqueness is not shown for `U_k`.
* Concave (not just quasi-concave) utility, strict monotonicity, and non-negative consumption.
* Literature: Debreu (1974) and Mantel (1974) give continuous, monotone, strictly convex preferences for
  continuous `z`. Castro–Gothen (arXiv 2510.25738, Thm 3.1, attributed to Debreu) rescale demand by a bounded positive
  function and keep SARP. These claims have not been checked against the original papers.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 637, 647, 648: continuity (637), strict quasi-concavity (647/648); concave utilities OPEN.
- Whatever the list does not cover stays OPEN.

## Witness and NEGATIVE

Witness: `U_trade_witness` (added in this round; none was
present). Two goods, consumer `0`, prices
`P = {![3 / 5, 4 / 5], ![4 / 5, 3 / 5]}`, chosen price
`p = ![3 / 5, 4 / 5]`, constant weight `1`; `U_trade` is applied
by name and the chosen trade has utility `-(3 / 5) = -p 0`.

NEGATIVE: `U_trade_hw_drop_NEGATIVE` (added in this round). The
same `P` and `p` with constant weight `-1`, dropping the named
hypothesis `hw` (positive weight on `P`); `hP` and `hp` are
retained. The conclusion fails: the trade is affordable at the
other price `q = ![4 / 5, 3 / 5]`, so its utility is at most
`-q 0 = -(4 / 5) < -(3 / 5)`.

Limits: the witness instantiates `U_trade` on a two-price set,
not the `decomposition` over the whole `ε`-interior, and the
NEGATIVE drops `hw` for `U_trade`, not for `rational`, `mono` or
`quasiconcave`. The label above is corrected from PROVED to
PARTIAL to match the file header (Gap D: continuity, strict
convexity and concavity remain OPEN except as the update above
records). The audit count above is the actual 7 `#print axioms`
declarations (5 before this round, plus the two added here).
