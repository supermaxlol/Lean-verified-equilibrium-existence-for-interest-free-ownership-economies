# Stage 819 — ChosenContributions (members choose their own contributions)

Status: PROVED

File: [`formal/ChosenContributions.lean`](../../formal/ChosenContributions.lean) (8 theorems; imports FairShares). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 8 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

802 took the contributions `τ_h` as given. Here household `h` has endowment `w_h > 0` and patience `δ_h > 0`, consumes
`w_h − τ_h` now and `R τ_h` later (`R` the fund's gross return, taken as given), with utility
`log (w_h − τ_h) + δ_h log (R τ_h)`. There is no interest-bearing asset; the only alternative is storage at return 1.

## Proved

- **(i) `tstar_mem`, `optimal`, `optimal_unique`.** The best contribution is `τ*_h = δ_h w_h / (1 + δ_h)`, strictly
  better than any other `τ ∈ (0, w_h)`. It does not depend on `R`, so the total `S* = Σ τ*_h` (`S_pos`) is fixed by
  endowments and patience.
- **(ii) `patient_save_more`.** More patient members contribute more.
- **(iii) `fair_return`.** Under the 802 fair shares at inflow `S* + D`, member `h` receives exactly `R* τ*_h` with
  `R* = 1 + D/S*`: the return members expect is the return the fund pays.
- **(iv) `join_beats_storage`.** With `D ≥ 0` every member does at least as well in the fund as with storage, strictly
  better when `D > 0`.
- **(v) `chosen_equilibrium`.** All of the above at once.

## Not claimed

- Log utility and price-taking members.
- No second-date income besides the fund; with other income see Stage 827.
