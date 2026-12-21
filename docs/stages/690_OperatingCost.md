# Stage 690 — OperatingCost

Status: PARTIAL

File: [`formal/OperatingCost.lean`](../../formal/OperatingCost.lean). Axiom audits: 5 qualified `#print axioms` (`OperatingCost.cost_accounts`, `OperatingCost.balanceO`, `OperatingCost.opath_exists_unique`, `OperatingCost.opath_exists_unique_witness`, `OperatingCost.opath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/OperatingCost.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Installed units now use up an operating cost `oc s j ≥ 0` in every state in which they run. Running is decided once the state is known: a unit runs iff its payoff covers its cost, and an idle unit costs nothing. So the installed cash flow per unit is `max(netT s j − oc s j, 0)`. It replaces installed output in income, in claimable private losses and in the pools. The loop is otherwise 689's (reserve carried).

## Results
1. `shutdown_best`, `runs_iff`: the cash flow is the better of running and idling. It equals running's exactly when the payoff covers the cost.
2. `cost_accounts`: gross output of running units = operating cash flow + operating cost incurred.
3. `op_le_out`: costs never raise cash flow. `zero_cost`: with oc = 0, this is 689.
4. `ostep_exists`, `ostep_pos`, `ostep_unique`, `opath_exists_unique`: exactly one path; savings > 0, holdings and reserve ≥ 0.
5. `balanceO`: the accounts close over time, net of operating costs.

## Not claimed
- ~~Costs committed before the state is known. These can make income negative and would need a limited-liability rule (OPEN).~~ CLOSED by 699 LimitedLiability: owners receive `max(n − f, 0)`, the supplier bears the shortfall, a break-even fee exists iff costs are covered in expectation; 703's master loop takes committed fees via `oc := f`.
- Permanent scrapping of idle units.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 699: costs committed before the state (C6).
- Permanent scrapping of idle units stays OPEN.

Limits (actual): `opath_exists_unique` assumes depreciation `hd1 : ∀ j, d j ≤ 1`, retention `hl0 : 0 ≤ lam`, `hl1 : lam ≤ 1` and an admissible initial state `hp0 : Ok p0`; the setup family `P`, operating-cost schedule `oc`, depreciation `d`, retention `lam`, initial state and state sequence are supplied, and `oc ≥ 0` is assumed only in `op_le_out` (`hoc`), not in the path theorem. `shutdown_best`, `runs_iff` and `cost_accounts` are unconditional; `balanceO` needs only a nonempty household type. Costs are variable (decided after the state); committed costs and permanent scrapping are not claimed in this file. The file header label is PARTIAL; this note previously said PROVED and is corrected to PARTIAL to match.

## Witness and NEGATIVE

`opath_exists_unique_witness`: one state/project/household, family `fun _ => unitSetup` (679), operating cost, depreciation and retention `1 / 2`, initial savings, holdings and reserve `1`, states `fun _ => 0`; `opath_exists_unique` applied by name. `opath_exists_unique_hd1_drop_NEGATIVE`: same family, operating cost, retention, initial state and states with depreciation `2`; `hl0`, `hl1`, `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
