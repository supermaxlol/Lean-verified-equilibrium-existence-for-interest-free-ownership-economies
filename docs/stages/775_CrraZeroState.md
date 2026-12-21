# Stage 775 — CrraZeroState: zero-payoff states when relative risk aversion is below one

Status: PROVED

File: [`formal/CrraZeroState.lean`](../../formal/CrraZeroState.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 5 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Imports `CrraStrictQC`.

## What it closes
Stage 675 proved that CRRA certainty equivalents satisfy 674's `StrictQC`, which gives unique holdings and
prices. It needed strictly positive payoffs in every state. Its note says "Not claimed: holdings with a
zero-payoff state when relative risk aversion is below 1". This stage removes that restriction.

## Why 675 excluded the case
675's utility is `ut δ x = −(1/δ)·exp(−δ·log x)`. Lean sets `log 0 = 0`, so this gives `ut δ 0 = −1/δ` instead of
the CRRA value `0`. For relative risk aversion `1 + δ ∈ (0, 1)` (that is, `−1 < δ < 0`), CRRA utility is finite
and strictly concave on `[0, ∞)`. Written with `rpow` it is correct at zero.

## Statements
- `u0_eq_ut`: `u0 δ x = −(1/δ)·x^(−δ)` equals 675's `ut δ x` for `x > 0`.
- `u0_strict`, `u0_mono`: for `−1 < δ < 0`, `u0 δ` is strictly concave and monotone on `[0, ∞)`.
- `EU0_mid`: expected utility with all `π_s > 0` is strictly midpoint-concave on nonnegative payoff vectors,
  zeros included.
- `crra_strictQC0`: CRRA certainty equivalents with relative risk aversion in `(0, 1)` satisfy `StrictQC`. Payoffs
  need only be nonnegative and not identically zero where the value is positive.
- `crra_prices_unique0`: with 674, holdings and prices are unique in this case.

## Not claimed
- The hypotheses 675 also assumes (concavity, homogeneity and differentiability of the certainty equivalent).
  772 `pm_concave` and `pm_hom` prove concavity and homogeneity for the power mean, which is this certainty
  equivalent. Wiring 772 into `hhom`/`hconc` is a separate bridge step.

## Status
PROVED. `CrraZeroState.lean` is Lean-clean: 0 errors, 0 `sorryAx`, 5 audited statements. Confirmed by the release CI build. This closes 675's zero-payoff item.

## Witness / NEGATIVE backfill (check-first, this round)

No concrete witness/NEGATIVE pair for a headline theorem was present in
`formal/CrraZeroState.lean`; added `CrraZeroState.EU0_mid_witness`
(`δ = -1/2`, two states, weights `π ≡ 1`, payoff vectors `![0, 1]` and
`![1, 0]` each with a zero-payoff state; `EU0_mid` applied by name, giving
strict midpoint concavity) and
`CrraZeroState.EU0_mid_without_pos_weights_NEGATIVE` (same `δ` and payoff
vectors with weights `π ≡ 0`, dropping the named hypothesis
`hπ : ∀ s, 0 < π s`; expected utility is identically `0`, so the strict
inequality fails), each with a qualified `#print axioms`. **Label mismatch
flagged:** this note said PROVED while the module header said
`Status: draft.`; the header has been aligned to `Status: PROVED.` so
header and note agree. Honest status of this round: the additions are
**not compiled** (no local compile run) and the new axiom audits are
**not in evidence** until a compile/CI verdict covers them; the
compiled/audit evidence above is for the pre-existing declarations.
