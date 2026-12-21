# Stage 565: CohortBox

File: [`formal/CohortBox.lean`](../../formal/CohortBox.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Equilibria with issuance lie in a fixed box.

The stage-364 path with issuance, in normal form (derived from stage 364 in Lean by stages 568–569;
this stage takes the normal form as its definition), reads for `t = 1..N`, with `ρ 0 = 1`, `p > 1`, `e ≥ 0`:

  `ρ t ^ p = ∑_h π h T_h(t)/T_h(0) + e ∑_{1 ≤ j < t} ρ j ^ p ∑_h T_h(t)/T_h(j)`,  `T_h(t) = ∑_{t ≤ k ≤ N} b_h^k ρ k`.

(i) `upper`: with `∑ π ≤ W`, every solution has `ρ t ^ p ≤ W (1 + e |H|)^(t-1)` (discrete Gronwall), so
    `ρ t ≤ M = max 1 W · (1 + e |H|)^N`.
(ii) `lower`, `lower_box`: every solution has `c ≤ ρ N ^ (p − 1)` and `c ρ N ≤ ρ t ^ p` for all `1 ≤ t ≤ N`, with a constant
     `c > 0` built from `π`, `b`, `N` and the upper bound only (not from the solution); hence
     `m ≤ ρ t` for all `1 ≤ t ≤ N` with `m = (c · c^(1/(p−1)))^(1/p) > 0`.

So for `e` in a bounded range all solutions lie in one compact box inside `(0, ∞)^N`: the compactness input of stage
564 (ii). Status: PROVED for the normal form. Stage 569 (`CohortNormalForm.box`) transfers the box to stage 364's
equilibria; the derivative step is stages 566 and 570.

Witness/NEGATIVE backfill: `lower_box_witness` applies `lower_box`/`le_M` to one household, weight `2`, patience `1`, `p = 2`, no issuance, constant path `1` checked to solve the system. `le_M_NEGATIVE` drops the solution hypothesis (`hf`): path jumping to `3` escapes the upper box. Label unchanged: PROVED for the normal form.
