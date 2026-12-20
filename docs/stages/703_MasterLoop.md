# Stage 703 — MasterLoop

Status: PARTIAL

File: [`formal/MasterLoop.lean`](../../formal/MasterLoop.lean). Axiom audits: 3 qualified `#print axioms` in this file (`MasterLoop.mpath_exists_unique`, `MasterLoop.master_accounts`, `MasterLoop.master_failed`), recorded in `evidence/axioms/MasterLoop.txt` as only `propext`, `Classical.choice`, `Quot.sound`, no `sorryAx`; plus 2 qualified audits for the capstone witness/NEGATIVE pair in `formal/Witness703_711_754.lean` (`CapstoneWitness703.witness703`, `CapstoneWitness703.witness703_NEGATIVE`), recorded in `evidence/axioms/Witness703_711_754.txt` on the same terms. No formal edit and no compile in the backfill round: the pair already existed, so no new audit is outstanding for this stage.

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

Limits (actual): `mpath_exists_unique` assumes depreciation bound `hd1 : ∀ s j, dS s j ≤ 1`, retention `hl0 : 0 ≤ lam`, `hl1 : lam ≤ 1`, learning rates `hr0 : ∀ j, 0 ≤ lr j`, `hr1 : ∀ j, lr j < 1` and an admissible initial state `hp0 : MOk p0`; the menu `Av`, setup family `P`, operating cost `oc`, outside shares `ω`, failure predicate `F`, depreciation, learning rates, retention, initial state, shocks and states are supplied. Joint failure enters only through each setup's covering field (storage, `storage_cov`), and votes here are on gross payoff (net-income votes are 705/711, separate relations). The file header label is PARTIAL and this note already said PARTIAL; no label correction was needed.

## Witness and NEGATIVE

Already covered before this round, so no pair was added to `MasterLoop.lean`: `CapstoneWitness703.witness703` in `formal/Witness703_711_754.lean` applies `MasterLoop.mpath_exists_unique` by name (two states, two households, one project on the menu, setup from `FullCycle.setup_exists`), and `CapstoneWitness703.witness703_NEGATIVE` keeps the same data with initial savings `-1`, retaining `hd1`, `hl0`, `hl1`, `hr0`, `hr1` and dropping the named hypothesis `hp0 : MOk p0`, so no admissible path exists. Note the NEGATIVE changes the initial state rather than a step parameter; a same-initial-state `hd1`-drop pair in-file was not added in this round.
