# Curvature below log with no last date: everybody works

Module: `formal/CoreBelowLogForever.lean`. Label: **PROVED** (infinite horizon, all households working). Author: Shehzad Ahmed.

This module extends `CoreBelowLog` from finite trees to the infinite shock tree with no last date, uncertain cuts, failed repairs, and node-by-node voting over the levy split and compute investment.

Because utility below log (`0 < σ < 1`) is bounded below by `-1 / (1 - σ)` on `c ≥ 0` and bounded above on the uniform goods cap `gTop` of `BandsA`, optimal plans pass to the infinite-horizon diagonal limit through stopped rival plans (`stopAt M b`). At any horizon `M`, a stopped rival consumes positive labour income after `M`, so finite-cut optimality bounds the rival head up to a geometric tail in `β^M / (1 - β)` that vanishes as `M` grows.

## Main results

- `below_log_in_band`: from `VoteBaseA` with `0 < ℓ_j` and `0 < σ_j < 1` for all `j`, one positive band `[m0, M]` for capital and `[cT, ch]` for compute capacity supports an infinite-horizon `VoteEqA` equilibrium across all shock trees within the levy and closure limits.
- `loop_below_log`: closes the full infinite-horizon chain, institutional viability, and goods-balance settlement (`CompleteA`) at every node below log.
- `below_log_forever_witness`: applies `loop_below_log` to the yearly two-household economy with chosen-hours base data, tight repair rule, `1 / 4` cut probability, and curvature `σ = 1 / 2`.
- `floor_zero_no_work_NEGATIVE`: confirms that dropping `0 < ℓ_j` eliminates the positive income floor used by the stopped-rival argument.

## Scope boundaries

- Every household works (`0 < ℓ_j`) and has `0 < σ_j < 1`; log and `σ ≥ 1` are proved in `CoreAnyCurvature.lean`. Non-working owners and mixed profiles across `σ = 1`, log included, are proved in `CoreBelowLogAble.lean` and `CoreMixedLog.lean`, PARTIAL in the respects named there.
- As in the core loop, ballots decide one node at a time taking continuation returns as given, and uniqueness is not claimed.
