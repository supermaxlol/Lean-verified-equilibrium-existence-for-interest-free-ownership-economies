# Stage 415: a new issue and the same-date secondary market

Status: PARTIAL

File: [`formal/SecondaryJoint.lean`](../../formal/SecondaryJoint.lean). Status: **compiled** (full compile: 0 errors, 0 warnings, 6 declarations with qualified `#print axioms` lines (4 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

## Question
Existing shares trade on the same date as a new issue. Holders are richer when the secondary
price is higher and spend part of that wealth on the new issue, so the two markets are linked.
Do both clear at once, with production funded from proceeds?

## Results
- `general_exists`: for continuous supplies and continuous demand meeting box boundary
  conditions, every market clears at once (from stage 414's `zero_exists`, Brouwer).
- `log_secondary_exists`: households hold cash `c i` and shares `a i` and spend fixed shares
  `α i`, `β i` (`α i + β i ≤ 1`) of wealth `c i + q_old a i` on the new issue and on existing
  shares. Suppose some cash goes to each asset and `Σ (1 − β i) a i > 0`. Then positive prices
  exist at which both markets clear, capacity is optimal and production is funded from proceeds.
  The secondary price is `Σ β c / Σ (1 − β) a`.
- `no_seller_no_clearing`: if `Σ (1 − β i) a i = 0` and some cash goes to existing shares, the
  secondary market clears at no positive price. The seller condition is substantive.
- `example_joint`: cash 2, one share, α = 1/2, β = 1/4, θ = 3/4. The secondary price is 2/3,
  the new-issue price is 4/3, and capacity is 1.

## Not proved
- That fixed spending shares are each household's optimum. That is log/Cobb–Douglas demand,
  which this stage assumes rather than re-derives.
- CRRA households other than log.
- Uniqueness.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_log_secondary_exists` applies `log_secondary_exists` to `exH` with `θ = 3/4`, `K = 10` (the three sums `1`, `1/2`, `3/4` checked) and identifies `qn = 4/3`, `qo = 2/3` via `example_joint`.
* NEGATIVE: `log_secondary_exists_NEGATIVE` drops `hθ : 0 < θ` in the same model with `θ = 0`: supply is `0` but profit `qn·x` on `Icc 0 10` is maximised at `x = 10` for `qn > 0`, so `SecJoint` cannot hold.
* Composition: The headline composes stage-414 clearing with the household wealth/demand definitions; the witness instantiates it on `exH`. Log shares remain supplied, hence PARTIAL.
* Hollow test: Both prices are derived jointly; household shares and technology are supplied. Label unchanged: PARTIAL.
