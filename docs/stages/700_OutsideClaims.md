# Stage 700 — OutsideClaims

Status: PROVED

File: [`formal/OutsideClaims.lean`](../../formal/OutsideClaims.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 2 linter warnings, not errors).

Outside claims on installed output (678 open item).

## Results
1. Owners keep the share 1−ω_j of installed operating cash flow; outside claimants get ω_j.
2. `outside_accounts`: owners + outside claimants = 690's full installed cash flow; `owners_le`, `zero_claims`.
3. `cstep_exists`, `cstep_pos`, `cstep_unique`, `cpath_exists_unique`: exactly one path.
4. `balanceC`: accounts close over time net of costs and outside claims.

## Not claimed / OPEN
- Outside claimants as households inside the loop (their receipts leave the loop).
