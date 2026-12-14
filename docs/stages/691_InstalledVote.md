# Stage 691 — InstalledVote

Status: PARTIAL

File: [`formal/InstalledVote.lean`](../../formal/InstalledVote.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

The control vote on project j's design used to be cast only by new-unit holders, with weight `u h j`. Now every unit votes: the weight is `H h j + u h j`. The incomes compared in the vote include installed payoff under each design: status quo `inc + z W(R, H h)`, and the switch of j also switching installed units of j. Payoffs, claims, pools and saving follow 680 under the new votes.

## Results
1. `ivotes_mem`: the voted design mix lies in [0, 1].
2. `installed_votes`: a holder of installed units has positive weight even if it buys nothing new. `ivotes_zero`: with no installed units this is 680's vote.
3. `vstep_exists`, `vstep_pos`, `vstep_unique`, `vpath_exists_unique`: exactly one path for every sequence of states.
4. `balanceV`: the pools only redistribute.

## Not claimed
- A resale market for installed units.
- Outside claimants on installed output.
- One combined Lean statement with 689 and 690. Each is a separate extension of 680, and the proof chain is identical (on paper).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 700, 701, 702: resale, outside claims, combined step.
- Nothing in this note stays OPEN.
