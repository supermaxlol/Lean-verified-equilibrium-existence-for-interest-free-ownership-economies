# Stage 702 — CombinedLoop

Status: PARTIAL

File: [`formal/CombinedLoop.lean`](../../formal/CombinedLoop.lean). Axiom audits: 4 qualified `#print axioms` (`CombinedLoop.balanceK`, `CombinedLoop.kpath_exists_unique`, `CombinedLoop.kpath_exists_unique_witness`, `CombinedLoop.kpath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/CombinedLoop.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Reserve (689), operating cost (690), installed votes (691) and outside claims (700) in ONE loop; 699 included via oc = f.

## Results
1. `kfinal_pos`: resources stay positive.
2. `kstep_exists`, `kstep_pos`, `kstep_unique`, `kpath_exists_unique`: exactly one path of savings, holdings and reserve.
3. `balanceK`: resources after both pools + new reserve = income (net of costs and outside claims) + old reserve.

## Not claimed / OPEN
- Votes compare installed payoff gross of cost and outside claims (as 691).
- Joint failure (698) not wired in.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 703, 705: joint failure wired in through storage (703); votes net of cost and outside claims (705).
- Nothing in this note stays OPEN.

Limits (actual): `kpath_exists_unique` assumes depreciation `hd1 : ∀ j, d j ≤ 1`, retention `hl0 : 0 ≤ lam`, `hl1 : lam ≤ 1` and an admissible initial state `hp0 : Ok p0`; the setup family `P`, operating cost `oc`, outside shares `ω` (in `[0, 1]` by type), depreciation, retention, initial state and state sequence are supplied. The vote in this stage compares installed payoff gross of operating cost and outside claims (net-income votes are 705, a separate relation), and joint failure (698) is not wired into `KStep`. The file header label is PARTIAL; this note previously said PROVED and is corrected to PARTIAL to match.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `kpath_exists_unique`. `kpath_exists_unique_witness`: one state/project/household, family `fun _ => unitSetup` (679), operating cost `0`, outside share, depreciation and retention `1 / 2`, initial savings, holdings and reserve `1`, states `fun _ => 0`; `kpath_exists_unique` applied by name. `kpath_exists_unique_hd1_drop_NEGATIVE`: same family, cost, share, retention, initial state and states with depreciation `2`; `hl0`, `hl1`, `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
