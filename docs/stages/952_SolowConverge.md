# Stage 952: SolowConverge (partial depreciation: convergence from any start)

Status: PROVED

File: [`formal/SolowConverge.lean`](../../formal/SolowConverge.lean) (6 audited declarations; imports Mathlib, `SolowStep`). Not compiled in this backfill round; no CI verdict in evidence.

Iterate the map of Stage 951, `K_{t+1} = s A K_t^α + (1 - δ) K_t`, from any `K_0 > 0`.

* `up`: from below the rest stock, the path rises and stays below it.
* `down`: from above, the path falls and stays above it.
* `converges`: from every `K_0 > 0`, `K_t → K_s = (s A / δ)^(1/(1-α))`.

The proof is monotone and bounded, then the limit is a rest point, and `K_s` is the only positive
rest point (Stage 951, `grow` and `shrink`).

## Not claimed

That the fixed share `s` is optimal. With `δ < 1` the optimal policy has no closed form; its convergence is open. With `s = α β` and `δ = 1` this is the optimal path of Stages 945 to 948.

## Backfill audit

Witness: `converges_witness` applies `converges` by name at
`α = δ = s = 1 / 2`, `A = 2`, `K0 = 1`. NEGATIVE:
`converges_NEGATIVE` drops the named hypothesis `hK0` (`0 < K0`) at the
same technology, depreciation and saving share, starting from stock
zero; the path stays at zero while the rest stock is four, so it does
not converge to the rest stock. Label: the formal header carries no
explicit status label, so the note label PROVED is retained and flagged
as unmatched in the header, not upgraded. Not compiled in this backfill
round; no CI verdict in evidence.
