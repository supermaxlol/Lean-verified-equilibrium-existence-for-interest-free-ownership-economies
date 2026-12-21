# Stage 758: effort when the control vote reacts to contract values (`VoteMonotone`)

Status: PROVED

File: [`formal/VoteMonotone.lean`](../../formal/VoteMonotone.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

## Setting
In 750 the owner valuation `val m j = m_j E_p[r_j]/(4κ_j)` was monotone in the contract values `m` when control was
held fixed. Here the unit payoffs depend on the voted control profile, `R_{sj}(τ(m))`. The profile is
`τ(m)_j = rmed(wc_j, fav_j·(m))`, the lowest weighted median of household favourites (712, 756).

## What is proved
- (i) `voted_mono`: favourites that are monotone in `m` give a voted profile that is monotone in `m` (756 `rmed_mono`).
- (ii) `vval_mono`: suppose also that payoffs are nonnegative and nondecreasing in the voted profile. Then the
  valuation is monotone in `m ≥ 0`. Proof: `m_j · E_p[R_j(τ(m))]`, where both factors are nonnegative and nondecreasing.
- (iii) `vote_effort_select`: on any box `[lo, hi]` with `lo ≥ 0` that the valuation maps into itself, there is a least
  and a greatest consistent contract value (714 `effort_select`, Tarski). So 703's loop keeps a canonical selection
  when the vote reacts.
- (iv) `vote_not_mono` (NEGATIVE): take one household whose favourite equals the contract value, payoff `1 − τ`, and
  `κ = 1/4`. The valuation is `m(1 − m)`, so `val(1/2) = 1/4 > 0 = val(1)`. When the vote cuts owner payoff as the
  promised value rises, monotonicity fails.

## What it means
Monotonicity holds exactly when favourites and payoffs move in the same direction. When they do, Tarski gives the
least and greatest effort, as before. When they do not, the route in 681/703 (`learn_geometric`) is still to learn `m`
over time. The question is therefore settled: PROVED under alignment, NEGATIVE without it.

## Not claimed / OPEN
- Existence of a consistent value without monotonicity. The Brouwer route of 704 needs the vote to be continuous, and
  the lowest median is not continuous in general.
- Which fixed point learning reaches when the vote reacts. 756's argument covers the profile, not `m`.

## Witness / NEGATIVE backfill (check-first, this round)
A NEGATIVE (`vote_not_mono`) was already present, but no concrete witness
applying the headline `vval_mono` by name; added
`VoteMonotone.vval_mono_witness` (one project/state/household, `κ = 1 / 4`,
probability `1`, payoff `max (τ ()) 0`, clamped favourite, weight `1`;
valuation at `m = 0` at most that at `m = 1 / 2`) and
`VoteMonotone.vval_mono_without_payoff_monotone_NEGATIVE` (same model with
payoff `max (1 - τ ()) 0`, dropping the named hypothesis `hRm` while `hR0`
is retained; valuation `1 / 4` at `m = 1 / 2` and `0` at `m = 1`), each with
a qualified `#print axioms`. Note label PROVED aligns with the module header
(Status: PROVED); no mismatch.
Honest status of this round: the additions are **not compiled** (no local
compile run) and the new axiom audits are **not in evidence** until a
compile/CI verdict covers them.
