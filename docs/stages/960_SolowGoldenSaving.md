# Stage 960: SolowGoldenSaving (the saving share that maximises rest consumption)

Status: PROVED

File: [`formal/SolowGoldenSaving.lean`](../../formal/SolowGoldenSaving.lean) (5 audited declarations; imports Mathlib, `SolowStep`). Not compiled in this backfill round; no CI verdict in evidence.

At the rest stock `K_s` of Stage 951, consumption is `c(s) = (1 - s) A K_s^α`.

* `log_cons`: `log c(s) = log(1 - s) + log A + α/(1-α) · log(s A / δ)`.
* `golden_share`: for every share `0 < s < 1`, `c(s) ≤ c(α)`. Investing the capital share `α`
  gives the most consumption at rest.
* `optimal_share_below`: the optimal path of Stage 945 invests `αβ < α`, so it does not maximise
  rest consumption. Patience below one makes waiting costly.

## Not claimed

Anything about welfare along the path to the rest stock.

## Backfill audit

Witness: `golden_share_witness` applies `golden_share` by name at
`α = δ = 1 / 2`, `A = 2`, `s = 1 / 4`. NEGATIVE: `golden_share_NEGATIVE`
drops the named hypothesis `hα1` (`α < 1`) at `α = 2`, `A = 2`,
`δ = 1 / 2`, `s = 1 / 2`; rest consumption there is one quarter while at
the share `α = 2` it is negative, so the golden-share inequality fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
