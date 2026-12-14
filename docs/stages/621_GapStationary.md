# Stage 621 — GapStationary

Status: PROVED

File: [`formal/GapStationary.lean`](../../formal/GapStationary.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx; 25 linter warnings, not errors).

Unique stationary share law and convergence in law when contribution gaps are unbounded.

Setting: windows of 2L periods, i.i.d. with law ν. Every window has gmin ≤ g ≤ G, e ≥ 0, Σg + Σe ≤ Dt. A window
is good when every household contributes at least ε in each half. Only ν(good) > 0 is assumed.

- `step_weak` / `run_weak`: any step, with any e ≥ 0, never increases the ratio bound Rb.
- `good_window`: a good window lands in K = {x ≥ φK} and contracts R ↦ 1 + κ(R − 1) (stage 619 on both halves).
- `back_bound`: with c ≥ 1 good windows among n backward windows, Rb ≤ 1 + κ^(c−1)(1/φK² − 1).
- `full`: second Borel–Cantelli; almost every path has infinitely many good windows.
- `aeContracting`, then `stationary`, `unique`, `converge` via stage 620.

Scope: i.i.d. windows. Dependence across windows is not covered and stays OPEN.
