# Stage 711 — NetMaster

Status: PROVED

File: [`formal/NetMaster.lean`](../../formal/NetMaster.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 4 linter warnings, not errors).

A1 + A2 core: 703's master loop with 705's net-income votes (`NStep`) in place of 702's `KStep`, and the retention rate given by a state rule `Λ(state, shock, s) ∈ [0,1]` instead of a constant.

## Results
1. `nmstep_exists`, `nmstep_pos`, `nmstep_unique`: one master step exists, keeps positivity, and is unique.
2. `nmpath_exists_unique`: unique path from any admissible start, for every retention rule with values in [0,1].
3. `net_master_accounts`, `net_master_failed`, `net_master_closed`: 703's accounting, failure and closure statements carry over.

## Not claimed / OPEN
- How households rank retention rates (see 712: ideal points taken as given).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 723, 745: ideal retention points for concave values (723), derived for CRRA with one-period affine payouts (745).
- Concavity of continuation values inside this loop, and strategic voting, stay OPEN.

## Update 2026-12-02 (stage 755)
Strategic voting on the retention rate is settled by 755 `MedianStrategyProof` (compiled): under single-peaked (or concave, 723/745) values, no household gains by misreporting its ideal rate; the voted rate is the truthful one. Coalitional manipulation is not formalised.

## Update 2026-12-02 (stage 757)
757 `BellmanConcave` (compiled): the Bellman operator preserves concavity (convex feasible graph, jointly concave
reward, affine transitions). The limit of value iteration from a concave start is concave. So inside the loop the value of
the retention rate is concave, and the median vote is strategy-proof and undefeated (`loop_vote`). Still open:
convergence of value iteration for CRRA γ ≠ 1 on a continuum of states.

Capstone witness/NEGATIVE pair: `formal/Witness703_711_754.lean`; see `docs/connect-bridges/CAPSTONE_WITNESSES.md`. PARTIAL; counts unchanged 0 / 2 / 10; no label upgraded.
