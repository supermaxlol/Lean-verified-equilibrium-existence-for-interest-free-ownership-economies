# Stage 691 — InstalledVote

Status: PARTIAL

File: [`formal/InstalledVote.lean`](../../formal/InstalledVote.lean). Axiom audits: 5 qualified `#print axioms` (`InstalledVote.vpath_exists_unique`, `InstalledVote.ivotes_zero`, `InstalledVote.balanceV`, `InstalledVote.vpath_exists_unique_witness`, `InstalledVote.vpath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/InstalledVote.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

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

Limits (actual): `vpath_exists_unique` assumes depreciation `hd1 : ∀ j, d j ≤ 1` and an admissible initial state `hp0` (positive savings, nonnegative installed holdings); the setup family `P`, depreciation `d`, initial state and state sequence are supplied. `ivotes_mem`, `installed_votes` and `ivotes_zero` need no such hypotheses; `balanceV` needs only a nonempty household type. No resale market, outside claimants, or combined statement with 689/690 is proved in this file (later stages are noted above). The file header label is PARTIAL and this note already said PARTIAL; they agree.

## Witness and NEGATIVE

`vpath_exists_unique_witness`: one state/project/household, family `fun _ => unitSetup` (679), depreciation `1 / 2`, initial savings and holdings `1`, states `fun _ => 0`; `vpath_exists_unique` applied by name. `vpath_exists_unique_hd1_drop_NEGATIVE`: same family, initial state and states with depreciation `2`; `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
