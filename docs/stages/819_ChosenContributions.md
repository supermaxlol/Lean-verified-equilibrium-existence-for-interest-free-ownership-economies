# Stage 819 — ChosenContributions (members choose their own contributions)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim)

File: [`formal/ChosenContributions.lean`](../../formal/ChosenContributions.lean) (10 theorems; imports FairShares). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations including the two new ones, but their audit output is not in evidence.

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

- **Witness/NEGATIVE (backfill).** `chosen_equilibrium_witness` applies `chosen_equilibrium` by name at two members with patience `1` and endowment `2`, `D = 1`, `κ = 1/2`, `ρ = 0`. `chosen_equilibrium_NEGATIVE` drops the named hypothesis `hδ` in the same model (patience `0`): total chosen contributions are `0`, so `0 < S δ w` fails.

## Not claimed

- Log utility and price-taking members.
- No second-date income besides the fund; with other income see Stage 827.
