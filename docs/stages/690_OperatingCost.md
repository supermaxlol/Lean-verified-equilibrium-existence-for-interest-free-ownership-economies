# Stage 690 — OperatingCost

Status: PROVED

File: [`formal/OperatingCost.lean`](../../formal/OperatingCost.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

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
