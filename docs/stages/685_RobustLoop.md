# Stage 685 — RobustLoop

Status: PARTIAL

File: [`formal/RobustLoop.lean`](../../formal/RobustLoop.lean). Axiom audits: 5 qualified `#print axioms` (`RobustLoop.rpath_exists_unique`, `RobustLoop.branch_accounts`, `RobustLoop.rfailed_removed`, `RobustLoop.rpath_exists_unique_witness`, `RobustLoop.rpath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/RobustLoop.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Stages 680–683 run together. Each date has an aggregate shock `ξ`, known before trading, and the setup is `P X ξ`. Then the state is realised. The menu depends on capacity, claims are adjudicated, and failed projects are wound down.

- `rpath_exists_unique`: exactly one path for every sequence of shocks and states.
- `branch_accounts`: in every branch, resources stay positive, the pools only redistribute, no allowed claim is overpaid, and the claims pool pays out no more than it collected.
- `rfailed_removed`, `rexit`: failed and closed projects carry no units forward.

Not claimed: every project failing in the same state; filing, delay and cost of disputes.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 698, 751: joint failure; filing/delay/dispute costs OPEN.
- Whatever the list does not cover stays OPEN.

Limits (actual): `rpath_exists_unique` assumes depreciation `hd1 : ∀ s j, dS s j ≤ 1` and an admissible initial state `hp0` (savings positive, holdings nonnegative); the menu rule `Av`, setup family `P X ξ`, failure event `F`, depreciation schedule `dS`, shock sequence `ξ` and state sequence `ω` are supplied. `branch_accounts` assumes an equilibrium `e` and nonnegative installed holdings `hH`; `rfailed_removed` assumes `F s j` and `rexit` a closed project. Joint failure of every project is excluded by each setup's `hcov`; filing, delay and cost of disputes are not modelled. The file header label is PARTIAL and this note already agreed.

## Witness and NEGATIVE

`rpath_exists_unique_witness`: one state/project/household/shock, menu `fun _ => Finset.univ` with 682's `menuUnitSetup`, no failure `F = fun _ _ => False`, depreciation `dS = fun _ _ => 1 / 2`, initial savings and holdings `1`, shock and state sequences `fun _ => 0`; `rpath_exists_unique` applied by name. `rpath_exists_unique_hd1_drop_NEGATIVE`: same menu, family, failure event, initial state and sequences with `dS = fun _ _ => 2`; `hp0` retained, `hd1` dropped, `Dd F dS 0 0 = 2`, and any first step forces next holdings `(1 - 2) * (1 + u 0 ⟨0, _⟩) ≤ -1`, contradicting admissibility.
