# Stage 700 — OutsideClaims

Status: PARTIAL

File: [`formal/OutsideClaims.lean`](../../formal/OutsideClaims.lean). Axiom audits: 4 qualified `#print axioms` (`OutsideClaims.outside_accounts`, `OutsideClaims.cpath_exists_unique`, `OutsideClaims.cpath_exists_unique_witness`, `OutsideClaims.cpath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/OutsideClaims.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Outside claims on installed output (678 open item).

## Results
1. Owners keep the share 1−ω_j of installed operating cash flow; outside claimants get ω_j.
2. `outside_accounts`: owners + outside claimants = 690's full installed cash flow; `owners_le`, `zero_claims`.
3. `cstep_exists`, `cstep_pos`, `cstep_unique`, `cpath_exists_unique`: exactly one path.
4. `balanceC`: accounts close over time net of costs and outside claims.

## Not claimed / OPEN
- Outside claimants as households inside the loop (their receipts leave the loop).

Limits (actual): `cpath_exists_unique` assumes depreciation `hd1 : ∀ j, d j ≤ 1`, retention `hl0 : 0 ≤ lam`, `hl1 : lam ≤ 1` and an admissible initial state `hp0 : Ok p0`; the setup family `P`, operating cost `oc`, outside shares `ω` (in `[0, 1]` by type), depreciation, retention, initial state and state sequence are supplied. `owners_le` assumes nonnegative holdings `hH`. Outside claimants are not households inside the loop; their receipts leave it. The file header label is PARTIAL; this note previously said PROVED and is corrected to PARTIAL to match.

## Witness and NEGATIVE

`cpath_exists_unique_witness`: one state/project/household, family `fun _ => unitSetup` (679), operating cost `0`, outside share, depreciation and retention `1 / 2`, initial savings, holdings and reserve `1`, states `fun _ => 0`; `cpath_exists_unique` applied by name. `cpath_exists_unique_hd1_drop_NEGATIVE`: same family, cost, share, retention, initial state and states with depreciation `2`; `hl0`, `hl1`, `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
