# Stage 490: OverlapHeteroExistence

Status: PROVED

File: [`formal/OverlapHeteroExistence.lean`](../../formal/OverlapHeteroExistence.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 13 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Joint equilibrium with overlapping payoffs, heterogeneous beliefs and
endogenous project selection.

Stage 483 proved uniqueness for log households with any positive beliefs; stage 489 proved
existence only when all households share one belief, and every issue was always financed. Here
beliefs may differ, and issue `j` has cost `c_j k + k²/(2θ_j)` with `c_j ≥ 0`, so a project whose
price does not exceed `c_j` is not financed.

No fixed-point theorem is used. Consider the concave programme (Eisenberg–Gale form)

  maximise  `Φ(u) = Σ_h S_h EU_h(u_h) − Σ_j (c_j X_j + X_j²/(2 θ_j))`,  `X_j = Σ_h u_hj`,
  subject to `u ≥ 0`, `X_j ≤ K_j`.

(i) `planner_exists`: a maximiser with positive state wealth exists. The search is restricted to
    a compact set by a wealth floor; any feasible point at least as good as the equal split lies
    above the floor.
(ii) `planner_vi`: at the maximiser, `Σ_j Σ_h (r_hj − c_j − X_j/θ_j)(v_hj − u_hj) ≤ 0` for every
     feasible `v`, where `r_hj` is household `h`'s reservation price of issue `j`.
(iii) `column`: for one issue this inequality gives a price `q_j > 0` with `r_hj ≤ q_j`, equality
      for every holder, and `X_j` equal to the firm's supply at `q_j`.
(iv) `sel_exists`: those prices and holdings form a joint equilibrium `SelEq` of funding,
     capacity and ownership. `funded_iff`: project `j` is financed exactly when `c_j < q_j`.
(v) `sel_unique`: every household's state wealth, the capacity of every project (hence the set of
    financed projects) and the price of every financed project are unique.
(vi) `overlap_hetero_exists`, `overlap_hetero_exists_unique`: with `c = 0` this is the stage-483
     equilibrium `OverlapEq`, which therefore exists for heterogeneous beliefs.

Assumptions: log households with `π h s > 0`, `Σ_s π h s = 1`, `S_h > 0`; `R s j ≥ 0`; every state is
covered and every issue pays in some state; `θ_j, K_j > 0`.

Not proved: non-log utility with overlap (the programme relies on log utility), short sales,
fixed (non-convex) start-up costs, and endogenous savings. The programme is a proof device; no
welfare claim is made for it.

## Witness/NEGATIVE backfill
- `sel_exists_witness`: two households, heterogeneous beliefs `![![1/2, 1/2], ![1/4, 3/4]]`, payoffs `![![1, 3], ![1, 0]]`, savings `![4, 2]`, `θ = K = ![3, 1]`, `c = ![0, 1/2]`; all hypotheses checked and `sel_exists` applied.
- `sel_exists_NEGATIVE`: same beliefs/payoffs/savings/`θ`/`c` with named hypothesis `hK` dropped at `K = ![3, -1]`; clearing issue `1` requires total holdings `supplyC 1 (-1) (1/2) q₁ ≤ -1`, against nonnegative holdings, so no `SelEq` exists.
- Composition: `sel_exists` composes `planner_exists`/`planner_vi`/`column` in this module. Non-log utility, short sales and fixed start-up costs remain not proved as above.
