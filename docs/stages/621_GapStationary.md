# Stage 621 — GapStationary

Status: PARTIAL

File: [`formal/GapStationary.lean`](../../formal/GapStationary.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 8 clean audits, no sorryAx; 25 linter warnings, not errors).

Unique stationary share law and convergence in law when contribution gaps are unbounded.

Setting: windows of 2L periods, i.i.d. with law ν. Every window has gmin ≤ g ≤ G, e ≥ 0, Σg + Σe ≤ Dt. A window
is good when every household contributes at least ε in each half. Only ν(good) > 0 is assumed.

- `step_weak` / `run_weak`: any step, with any e ≥ 0, never increases the ratio bound Rb.
- `good_window`: a good window lands in K = {x ≥ φK} and contracts R ↦ 1 + κ(R − 1) (stage 619 on both halves).
- `back_bound`: with c ≥ 1 good windows among n backward windows, Rb ≤ 1 + κ^(c−1)(1/φK² − 1).
- `full`: second Borel–Cantelli; almost every path has infinitely many good windows.
- `aeContracting`, then `stationary`, `unique`, `converge` via stage 620.

Scope: i.i.d. windows. Dependence across windows is not covered and stays OPEN.

## Witness and NEGATIVE

Witness: `stationary_witness` (added in this round; none was present).
Two households, one window type with probability one, returns and
contributions `![1, 1]`, `L = 1`, `ε = 1`, `Gd = univ`, start
`![3/4, 1/4]`; `stationary` is applied by name and the backward-limit law
is stationary.

NEGATIVE: `stationary_hp_drop_NEGATIVE` (added in this round). The same
model with `Gd = ∅`, dropping the named hypothesis `hp`
(`Measure.dirac () ∅ = 0`); `gb`, `hε`, `hgood` (vacuously), `hGd`, `hΦ`
and `hx₀` are retained. The conclusion fails: no path lies in `Ω₀ ∅`, so
the backward limit is constantly `![3/4, 1/4]`, but one window moves that
start, so its point mass is not stationary.

Limits: the witness has a single certain window type, so it does not
probe genuinely random windows, unbounded gaps, `unique` or `converge`;
the NEGATIVE drops `hp` by emptying `Gd`, not by making good windows
rare but possible. The label above is corrected from PROVED to PARTIAL to
match the file header (dependence across windows is not covered). The
audit count above is the actual 8 `#print axioms` declarations (6 before
this round, plus the two added here).
