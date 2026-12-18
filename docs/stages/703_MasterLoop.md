# Stage 703 — MasterLoop

Status: PARTIAL

File: [`formal/MasterLoop.lean`](../../formal/MasterLoop.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 6 linter warnings, not errors).

One step relation that merges 681 (learned contract values), 682 (endogenous menu), 683 (failure), 685 (robust loop) and 702 (reserve + operating cost + installed votes + outside claims).

State: savings, holdings, reserve, contract values `m`. Each step: menu from current holdings, 702's step on menu-restricted holdings, failed/closed projects carry nothing forward, `m` updated from observed payoffs (`m_j` kept for projects off the menu).

## Results
1. `mstep_exists`, `mstep_pos`, `mstep_unique`, `mpath_exists_unique`: exactly one path; savings > 0, holdings ≥ 0, reserve ≥ 0, `m` > 0 throughout.
2. `master_accounts`: each step's accounts close (702's `balanceK`).
3. `master_failed`, `master_closed`: failed or off-menu projects carry no units forward.
4. `storage_cov`: a storage asset gives the covering condition every date.

## Not claimed / OPEN
- 698 (joint failure) enters only through the covering condition (storage); no-storage joint failure stays an impossibility (698).
- Votes on gross payoff (net-income votes = 705, separate relation, not merged here).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 705, 711, 748, 749, 751: net votes (705/711); reserve instead of storage (748/749/751, period level); full merge OPEN.
- Whatever the list does not cover stays OPEN.

## Update 2026-12-02 (stage 754)
Storage is not needed when households have reserve income: 754 `ReserveMaster` (compiled) runs this loop (menu, failure, learned contract values, netted costs) on 749's reserve equilibrium, with a unique path for any number of issues (753). 754b adds state-dependent retention and net-income rules.

Capstone witness/NEGATIVE pair: `formal/Witness703_711_754.lean`; see `docs/connect-bridges/CAPSTONE_WITNESSES.md`. PARTIAL; counts unchanged 0 / 2 / 10; no label upgraded.
