# Stage 702 — CombinedLoop

Status: PROVED

File: [`formal/CombinedLoop.lean`](../../formal/CombinedLoop.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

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
