# Stage 752 — SingleIssueUnique: uniqueness of the A3 equilibrium and of the reserve path, one issue

Status: PROVED

File: [`formal/SingleIssueUnique.lean`](../../formal/SingleIssueUnique.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 1 linter warning, not errors).

## Results
1. `eq_unique`: with a single issue, any two A3 equilibria at the same savings coincide in weights, price and
   holdings. Beliefs may be heterogeneous.
   Proof:
   - The budgets give u_h = S_h/q.
   - Clearing then reads Σ S_h/q = supplyC(q). The left side is strictly decreasing in q and the right side is
     nondecreasing, so q is unique.
   - Every household holds a positive amount, so its first-order condition holds with equality: w_h·B_h = q, with
     B_h > 0. So the weights are unique as well.
2. `path_unique`: two 751 paths with the same state sequence and the same initial savings coincide at every date.

With 749 and 751, the single-issue reserve economy therefore has exactly one path.

## Not claimed / OPEN
- Uniqueness with two or more issues.
- Merging the path with 703's components.

## Update 2026-12-02 (stage 753)
The uniqueness item with two or more issues and reserve income is closed by 753 `MultiIssueUnique` (compiled): state wealth, weights, prices of held issues, volumes and the 751 savings path are unique.

## Witness / NEGATIVE backfill (check-first, this round)
No witness/NEGATIVE pair was present in `formal/SingleIssueUnique.lean`;
added `SingleIssueUnique.eq_unique_witness` (two households `Fin 2`, one
issue/state `Unit`, `θ = 1/4`, `K = 2`, `c = 0`, `π = R = y = S = 1`;
equilibrium from 749 `a3_hetero`, uniqueness by `eq_unique` applied by
name) and `SingleIssueUnique.eq_unique_without_unique_issue_NEGATIVE`
(same constants with two issues `Fin 2`, dropping the named hypothesis
`[Unique J]`; diagonal vs swapped holdings at weights `![3,3]`, prices
`![2,2]` are distinct equilibria), each with a qualified `#print axioms`.
Note label PROVED aligns with the module header (Status: PROVED; two or
more issues OPEN there is the uniqueness scope, settled by 753 — the
NEGATIVE records exactly that holdings uniqueness fails with two issues);
no mismatch. Honest status of this round: the additions are **not
compiled** (no local compile run) and the new axiom audits are **not in
evidence** until a compile/CI verdict covers them.
