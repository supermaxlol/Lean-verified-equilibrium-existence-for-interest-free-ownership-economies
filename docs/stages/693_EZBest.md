# Stage 693 — EZBest

Status: PARTIAL

File: [`formal/EZBest.lean`](../../formal/EZBest.lean). Axiom audits: 4 qualified `#print axioms` (`EZBest.best_exists`, `EZBest.hist_value`, `EZBest.best_exists_witness`, `EZBest.best_exists_hpos_drop_NEGATIVE`); `evidence/axioms/EZBest.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

The best portfolio for 677's weighted certainty equivalent (677 open item).

## Results
1. `budget_compact`: the budget set is a closed subset of [0, 1/q]^J.
2. `best_exists`: a maximiser exists (compact argmax; homogeneity extends the bound to all z ≥ 0).
3. `best_weighted`: with G continuous, homogeneous and positive, a > 0, and one asset paying in every state, the best weighted value is attained and positive.
4. `hist_value`: 677's step with the certainty-equivalent factor m derived rather than assumed.

## Not claimed / OPEN
- A closed form for the maximiser outside log (only existence).

Limits (actual): `best_exists` assumes positive prices `hq`, continuity of `M` on the nonnegative orthant `hcont`, homogeneity `hhom`, and positivity somewhere on the budget set `hpos`; it proves existence of a maximiser, not a closed form or uniqueness. `best_weighted`/`hist_value` additionally assume `G` continuous, homogeneous and positive on positive vectors, positive weights, nonnegative payoffs, and one asset paying in every state. The file header label is PARTIAL; this note previously said PROVED and is corrected to PARTIAL to match.

## Witness and NEGATIVE

`best_exists_witness`: one asset, unit prices, `M z = z 0`; `best_exists` applied by name. `best_exists_hpos_drop_NEGATIVE`: same unit prices with `M z = -(z 0)`; `hq`, `hcont`, `hhom` retained, `hpos` dropped (on the budget set `z 0 = 1`, so `M z = -1`), and the conclusion fails since it requires a nonnegative `zs` with `0 < -(zs 0)`.
