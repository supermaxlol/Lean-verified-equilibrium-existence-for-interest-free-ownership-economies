# 737 NegishiIncome (D1: A3 equilibrium with reserve income)

Status: PARTIAL

File: [`formal/NegishiIncome.lean`](../../formal/NegishiIncome.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

- `negishi_budget`: first-order conditions at weight `w` plus `w·phi = S` give the exact budget `Σ q_j u_j = S`.
  The budget gap is the only equilibrium condition the planner misses (728).
- `weight_selfmap`: the update `w ↦ S/Φ(w)` maps into `[S, S/phimin]`.
- `weight_exists`: one household, by the intermediate value theorem.
- `weights_exist`: any finite number of households. `w ↦ (S_h/Φ_h(w))_h` is a continuous self-map of the compact
  convex box `Π_h [S_h, S_h/phimin]`; Brouwer's fixed-point theorem gives Negishi weights. Brouwer comes from
  `FixedPointTheorems.brouwer` (harfe/fixed-point-theorems-lean4, MIT; already a dependency of this repo and
  credited in NOTICE.md; sorry-free).

Hypothesis still taken as given (PROVED ON PAPER, not in Lean): each spending share `Φ_h` is continuous in the weight
profile (maximum theorem plus uniqueness of the planner's wealth profile; 729's `cont_of_unique` route) and lies in
`[phimin, 1]` with `phimin > 0`.

Side note (on paper, not checked): a direct Eisenberg–Gale potential does not exist in general here, because
the household's first-order field `S·∇V/(u·∇V)` is a gradient only if `u·∇V` is a function of `V`, which holds with
one state or `y = 0` but not generically. That is why the fixed-point route is used.
