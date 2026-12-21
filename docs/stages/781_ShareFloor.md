# Stage 781 — ShareFloor: household savings floor with no bound on the voted pooling rate (688, unconditional case)

Status: PARTIAL

File: [`formal/ShareFloor.lean`](../../formal/ShareFloor.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## What 778 left open

Stage 778 (`HouseholdFloor`) gives each household a savings floor only when every voted pooling rate is at least
some τ0 > 0. With no bound on the rate, pooling may do nothing. Here founders' surplus does that work instead.

## Results

1. `after_ge_own`: after pooling at any rate τ in [0, 1], a household keeps at least `y_h / N` of its own resources,
   because the mean is at least `y_h / N`.
2. `surplus_floor`: suppose start-up costs satisfy `c_j ≤ cm` and supply slopes satisfy `θ_j ≤ θm`. Then founders'
   surplus is at least
   `σ(A) = min( A/(4n), (A/n)² / (8 cm² θm) )`,
   where `A` is total savings and `n` the number of issues.
   Proof: pick the issue with the largest value `q_j X_j ≥ A/n`. Either the start-up cost takes at most half of
   that value, in which case `cap_le` gives a surplus of at least `A/(4n)`. Or `X_j ≥ (A/n)/(2cm)`, in which case
   the surplus is at least `X_j²/(2θ_j)`.
3. `share_step`: in one period, a household with surplus share `ς_h ≥ ς0` saves at least
   `a · η · ς0 · σ(A) / N`, where `a ≤ γ/(1+γ)` and `η ≤ 1 − τ_C`.
4. `share_floor`: along any path whose total savings stay at least `F ≥ 0`, the floor `a η ς0 σ(F) / N` holds
   from period 1 on.
5. `share_floor_prim`: combined with 688's `self_sustaining`, the floor follows from 688's primitives plus the
   bounds `cm`, `θm`, `η` and `ς0`.
6. `floor_pos`: the floor is strictly positive when all of these constants are positive.

## Not claimed

- A floor for a household with surplus share 0, no claims share and no pooling. Its savings follow its own
  portfolio return, and nothing here bounds that return below by one. This case stays **OPEN**; no counterexample
  is built.
- The bound `θm` is needed. With very elastic supply, price sits close to cost and surplus is close to zero.

## Witness / NEGATIVE backfill (check-first, this round)

No concrete witness/NEGATIVE pair was present in
`formal/ShareFloor.lean`; added `ShareFloor.after_ge_own_witness`
(two households with resources `![2, 6]`, `τ = 1/2`: household `0`
keeps `3 ≥ 1 = 2/2`, by `after_ge_own` applied by name) and
`ShareFloor.after_ge_own_without_nonneg_rate_NEGATIVE` (same
households with `τ = -1`, dropping the named hypothesis
`hτ0 : 0 ≤ τ`; household `0`'s resources after pooling are then
`0 < 1`, so the conclusion fails), each with a qualified
`#print axioms`. **Label mismatch flagged:** this note said PARTIAL
while the module header said `Status: draft.`; the header has been
aligned to `Status: PARTIAL.` so header and note agree (the
zero-surplus-share case above stays OPEN). Honest status of this
round: the additions are **not compiled** (no local compile run) and
the new axiom audits are **not in evidence** until a compile/CI
verdict covers them; the compiled/audit evidence above is for the
pre-existing declarations.
