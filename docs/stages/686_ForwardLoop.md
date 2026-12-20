# Stage 686 — ForwardLoop

Status: PARTIAL

File: [`formal/ForwardLoop.lean`](../../formal/ForwardLoop.lean). Axiom audits: 5 qualified `#print axioms` (`ForwardLoop.dpath_exists_unique`, `ForwardLoop.consumes_forward`, `ForwardLoop.stationary_saves`, `ForwardLoop.dpath_exists_unique_witness`, `ForwardLoop.dpath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/ForwardLoop.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Households have log felicity and plan to horizon `N_h`. By 670/671 the optimal consumption rate is `1/(1+β a n)` for any price path. So the loop is forward-looking exactly when the setup's `γ` is `β a (N − t)`, and no within-period fixed point is needed.

- `dpath_exists_unique`: exactly one path with setups that change by date.
- `consumes_forward`: every household consumes the optimal fraction at every date.
- `stationary_saves`: with an infinite horizon, households save `β` times their resources.

OPEN: non-log felicity, where the rate depends on prices through the certainty equivalent `m`. That needs a function-space fixed point. Not claimed: households foreseeing pool transfers.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 696, 706: non-log households in the loop.
- Nothing in this note stays OPEN.

Limits (actual): `dpath_exists_unique` assumes depreciation `hd1 : ∀ j, d j ≤ 1` and an admissible initial state `hp0` (savings positive, holdings nonnegative); the dated setup family `P`, depreciation `d`, initial state `p0` and state sequence `ω` are supplied. `consumes_forward` assumes `Forward P β N`, `0 < β h` and a `PStep`; `stationary_saves` assumes `Stationary P β`, `β h < 1` and a `PStep`. The file header lists non-log felicity in the loop as OPEN (the update above records later closure) and households foreseeing pool transfers as not claimed. The file header label is PARTIAL and this note already agreed.

## Witness and NEGATIVE

`dpath_exists_unique_witness`: one state/project/household, dated family `fun _ _ => unitSetup` (679), depreciation `1 / 2`, initial savings and holdings `1`, states `fun _ => 0`; `dpath_exists_unique` applied by name. `dpath_exists_unique_hd1_drop_NEGATIVE`: same family, initial state and states with depreciation `2`; `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
