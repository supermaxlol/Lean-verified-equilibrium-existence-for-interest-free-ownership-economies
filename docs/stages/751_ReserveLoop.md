# Stage 751 — ReserveLoop: a dynamic path of A3 equilibria with reserve income and no storage

Status: PROVED

File: [`formal/ReserveLoop.lean`](../../formal/ReserveLoop.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx).

## Statement (`reserve_loop`)
Same primitives as 749: heterogeneous beliefs, payoffs R ≥ 0 with each issue paying in some state, reserve income
y_h > 0, and supply `supplyC`. On top of these, fix a savings fraction β > 0. For every realised state sequence σ and every positive initial
savings S₀, a path exists at all dates t in which:
- S_t > 0;
- the date's market at savings S_t is an A3 equilibrium (`IsEq`: weights, positive prices, feasible holdings,
  first-order conditions, clearing, every budget Σ_j q_j u_hj = S_{t,h});
- S_{t+1,h} = β·(Σ_j R_{σ_t j} u_{t,hj} + y_h).

No storage asset and no covering condition are needed. Every project may pay zero in the same state, at any date.

## Correction to 703's note
703's docstring says that, by 698, without storage no period equilibrium exists under joint failure, so storage is
"necessary, not a convenience". That holds only for wealth coming purely from asset payoffs (698's setting). With
reserve income, 749 provides the period equilibrium and 751 provides the path. Storage is one route; the reserve is
another. (The docstring is not edited yet; it is flagged for the release doc pass.)

## Not claimed / OPEN
- Uniqueness of the path (749 has no uniqueness).
- The other 703 components: endogenous menu, failure/closure, learned contract values, operating cost, votes.
  These are not merged into this loop.
- The savings rule is a fixed fraction β, not derived from an intertemporal problem. 746 derives the β-rule for
  log utility in a single-household setting only.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 752: path unique for one issue (752).
- Whatever the list does not cover stays OPEN.

## Update 2026-12-02 (stage 753)
The uniqueness item with two or more issues and reserve income is closed by 753 `MultiIssueUnique` (compiled): state wealth, weights, prices of held issues, volumes and the 751 savings path are unique.

## Update 2026-12-02 (stage 754)
The other 703 components (menu, failure/closure, learned contract values, netted operating cost) are merged with this path in 754 `ReserveMaster`; state-dependent retention and net-income rules in 754b. Still OPEN: the savings rule from an intertemporal problem (stage 759).

## Update 2026-12-02 (stage 759)
759 `ReserveSaving` (compiled) derives the savings rule. A log household saves exactly `β` of its resources for
any return distribution, provided next resources are proportional to savings, i.e. the reserve income is a return on
savings (`random_bellman_eq`). With lump-sum income the β-rule breaks the Euler equation (`lumpsum_not_euler`,
NEGATIVE), so in that reading it is behavioural. 751's existence result itself is unchanged.

## Witness / NEGATIVE backfill (check-first, this round)
No witness/NEGATIVE pair was present in `formal/ReserveLoop.lean`; added
`ReserveLoop.reserve_loop_witness` (one household/issue/state, all `Unit`,
`θ = K = π = R = y = β = S₀ = 1`, `c = 0`; `reserve_loop` applied by name)
and `ReserveLoop.reserve_loop_without_beta_pos_NEGATIVE` (same model with
`β = 0`, dropping the named hypothesis `hβ : 0 < β`; the recursion forces
date-1 savings to `0`, contradicting positivity), each with a qualified
`#print axioms`. Note label PROVED aligns with the module header
(Status: PROVED); no mismatch. Honest status of this round: the additions
are **not compiled** (no local compile run) and the new axiom audits are
**not in evidence** until a compile/CI verdict covers them; the compiled
status above refers to the pre-existing module.
