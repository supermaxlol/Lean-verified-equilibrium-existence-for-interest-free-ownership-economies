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

## Witness / NEGATIVE backfill (check-first)

Label: PARTIAL, as in this note (the file header defers to the note for the label; no mismatch, no label change).
`weights_exist_witness` applies `weights_exist` by name to one household (`Unit`), `S = 1`, `phimin = 1/2`, constant share `Φ = 1/2`: a weight profile in the box satisfies `w h * (1/2) = 1` for every household, hence `w () = 2`.
`weight_exists_without_continuity_NEGATIVE` drops the named hypothesis `hc : ContinuousOn Φ (Icc S (S / phimin))` in `weight_exists`, with `S = 1`, `phimin = 1/2` and discontinuous `Φ w = if w ≤ 1 then 1/2 else 1` (bounds `phimin ≤ Φ w ≤ 1` retained); no `w ∈ Icc 1 2` satisfies `w * Φ w = 1`.
Added this round; not compiled yet and no axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
