# Stage 705 — NetVote

Status: PARTIAL

File: [`formal/NetVote.lean`](../../formal/NetVote.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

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
