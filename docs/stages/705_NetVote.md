# Stage 705 — NetVote

Status: PARTIAL

File: [`formal/NetVote.lean`](../../formal/NetVote.lean). Axiom audits: 5 qualified `#print axioms` (`NetVote.nvotes_undefeated`, `NetVote.balanceN`, `NetVote.npath_exists_unique`, `NetVote.npath_exists_unique_witness`, `NetVote.npath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/NetVote.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Closes 702's item "votes compare installed payoff gross of cost and outside claims": voters now compare incomes that include installed cash flow net of operating cost and outside claims, `max(R−oc,0)·cut ω`.

## Results
1. `nvotes_mem`, `nvotes_undefeated`: the vote outcome is undefeated under net incomes.
2. `netN_nonneg`, `paidN_nonneg`, `netNW_pos`, `ncash_nonneg`.
3. The full loop with net votes: `nstep_exists`, `nstep_unique`, `npath_*`, `balanceN`, `nfinal_pos`, `payN_le_fund` (702's results carry over).

## Not claimed / OPEN
- Not merged into 703's master relation (separate relation; the merge is mechanical).
- Selection among undefeated profiles as in 697.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 707, 711, 721: merged into the master loop (711); least/greatest selection among profiles (707/721).
- A selection-free unique profile stays OPEN (697: not unique in general).

Limits (actual): `npath_exists_unique` assumes depreciation `hd1 : ∀ j, d j ≤ 1`, retention `hl0 : 0 ≤ lam`, `hl1 : lam ≤ 1` and an admissible initial state `hp0 : Ok p0`; the setup family `P`, operating cost `oc`, outside shares `ω` (in `[0, 1]` by type), depreciation, retention, initial state and state sequence are supplied. `nvotes_undefeated` assumes an equilibrium `e` and nonnegative installed holdings `hH`. The net vote is not merged into 703's master relation in this stage (711 is a separate relation), and selection among undefeated profiles is not unique in general. The file header label is PARTIAL and this note already said PARTIAL; no label correction was needed.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `npath_exists_unique`. `npath_exists_unique_witness`: one state/project/household, family `fun _ => unitSetup` (679), operating cost `0`, outside share, depreciation and retention `1 / 2`, initial savings, holdings and reserve `1`, states `fun _ => 0`; `npath_exists_unique` applied by name. `npath_exists_unique_hd1_drop_NEGATIVE`: same family, cost, share, retention, initial state and states with depreciation `2`; `hl0`, `hl1`, `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
