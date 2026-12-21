# Stage 683 — FailureLoop

Status: PARTIAL

File: [`formal/FailureLoop.lean`](../../formal/FailureLoop.lean). Axiom audits: 5 qualified `#print axioms` (`FailureLoop.fpath_exists_unique`, `FailureLoop.failed_capacity_zero`, `FailureLoop.rebuild`, `FailureLoop.fpath_exists_unique_witness`, `FailureLoop.fpath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/FailureLoop.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Failure `F s j` is part of the realised state. Failed projects have depreciation 1 (`Dd`): all their units are wound down after paying the period's payoff. With 649's technology that payoff is the wind-down value (`Rf_fail`).

- `fpath_exists_unique`: exactly one path.
- `failed_removed`, `failed_capacity_zero`: no units or capacity remain after a failure.
- `rebuild`: capacity after a failure comes only from new financing.
- Failure pricing: 602 applies to each period's equilibrium. It is cited, not re-proved.

Not claimed: joint failure (excluded by `hcov`); failure probability responding to effort.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 698, 703, 748, 749, 751: joint failure (impossible without storage, 698; reserve replaces storage, 748/749/751); effort-dependent failure OPEN.
- Whatever the list does not cover stays OPEN.

Limits (actual): `fpath_exists_unique` assumes depreciation `hd1 : ∀ s j, dS s j ≤ 1` and an admissible initial state `hp0` (savings positive, holdings nonnegative); the setup family `P`, failure event `F`, depreciation schedule `dS` and state sequence `ω` are supplied, so failure probability does not respond to effort or capacity here. `failed_removed`/`failed_capacity_zero` assume `F s j`; `rebuild` assumes zero installed capacity; `Rf_fail` assumes `F s j` and cites 649's technology. Joint failure of every project is excluded by each setup's `hcov`. The file header label is PARTIAL and this note already agreed.

## Witness and NEGATIVE

`fpath_exists_unique_witness`: one state/project/household, constant family `fun _ => unitSetup` (679's unit setup), no failure `F = fun _ _ => False`, depreciation `dS = fun _ _ => 1 / 2`, initial savings and holdings `1`, shocks `fun _ => 0`; `fpath_exists_unique` applied by name. `fpath_exists_unique_hd1_drop_NEGATIVE`: same family, failure event, initial state and shocks with `dS = fun _ _ => 2`; `hp0` retained, `hd1` dropped, `Dd F dS 0 0 = 2`, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
