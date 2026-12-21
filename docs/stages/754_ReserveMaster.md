# Stage 754 — ReserveMaster: the master loop with reserve income instead of a storage asset

Status: PROVED

File: [`formal/ReserveMaster.lean`](../../formal/ReserveMaster.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 3 linter warnings, not errors).

## Statement
State: savings `S > 0`, aggregate installed capacity `X ≥ 0`, learned contract values `m > 0`. At each date:
1. the menu `Av X` depends on installed capacity (682);
2. a shock `ξ` and the contract values `m` pick the date's primitives `P X ξ m` on that menu (`RSetup`: beliefs
   `π_h > 0`, net payoffs `R ≥ 0` with every issue paying in some state, supply parameters). Operating cost and
   outside claims are netted inside `R` with limited liability (690/699/700);
3. the market is 749's A3 equilibrium with reserve income `y > 0` (`IsEq`). No storage asset, no covering condition:
   every project may pay zero in the same state;
4. capacity carried forward: each issue's volume times `1 − Dd F dS` (failure writes everything off, 683; otherwise
   depreciation); off-menu issues carry nothing (`carry`);
5. savings `S' = β (W + y)` (751);
6. contract values learned from realised unit payoffs (`EffortLearning.upd` with `MasterLoop.obs`, 681/703).

Results:
- `rstep_exists`: a next state exists (nonempty menus). Proof: 749 `a3_hetero`.
- `rstep_pos`: admissibility (`S > 0`, `X ≥ 0`, `m > 0`) is preserved (needs `β > 0`, `dS ≤ 1`, `0 ≤ lr < 1`).
- `rstep_unique`: the next state is unique for ANY number of issues. Proof: 753 `multi_unique` gives unique state
  wealths and unique volumes; savings, capacity and learning depend only on those.
- `rpath_exists_unique`: exactly one path for every sequence of shocks and states.
- `reserve_failed`: a failed project carries no capacity forward.

## Why only aggregates are carried
703 carries each household's installed holdings. With redundant issues individual holdings are not unique (666, a
fact), so the reserve loop carries aggregate capacity per issue (what the menu 682 and failure 683 use) and each
household's savings. Both are unique.

## What this settles
- 749's open item "loop integration: replacing storage with the reserve inside the 703/711 loops" (with 754b).
- 751's open item "the other 703 components" (menu, failure, learned contract values, netted operating cost).
- 703's caveat that storage is necessary under joint failure holds only without reserve income (698's setting).

## Not claimed / OPEN
- Individual installed holdings (not unique with redundant issues, 666; a fact, not a gap).
- The retention rate here is the constant `β`; state-dependent retention and net-income rules are 754b.
- The savings rule from an intertemporal problem (stage 759).

Capstone witness/NEGATIVE pair: `formal/Witness703_711_754.lean`; see `docs/connect-bridges/CAPSTONE_WITNESSES.md`. PARTIAL; counts unchanged 0 / 2 / 10; no label upgraded.

## Witness / NEGATIVE check (check-first, this round)
Checked first: a witness/NEGATIVE pair for the 754 headline already exists
as the capstone pair `CapstoneWitness703.witness754` /
`witness754_NEGATIVE` in `formal/Witness703_711_754.lean` (applying
`ReserveMaster.rpath_exists_unique`; NEGATIVE drops `hp0`), recorded
above and in `docs/connect-bridges/CAPSTONE_WITNESSES.md`. No duplicate
pair was added to `formal/ReserveMaster.lean` in this round. Note label
PROVED aligns with the module header (Status: PROVED); no mismatch.
Honest status of this round: no new formal code was added here, nothing
was compiled in this round (no local compile run), and no new axiom audit
is in evidence from this round; the capstone compile evidence is the
pre-existing record cited above, not a verdict from this round.
