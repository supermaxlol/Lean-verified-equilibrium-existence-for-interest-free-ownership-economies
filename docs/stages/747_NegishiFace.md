# Stage 747 — NegishiFace: D1 with a top-face condition

Status: PROVED (face condition OPEN in this stage; derived from primitives in 748/749)

File: [`formal/NegishiFace.lean`](../../formal/NegishiFace.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

## Why
742's `a3_equilibrium` assumed `phimin ≤ Φ_h(w)` at **every** weight profile. That can fail: a household whose reserve
income is large relative to its savings may hold nothing at a low weight, and then Φ_h = 0.

## What is proved
- **weights_face**: take the box Π_h [S_h, w̄_h] with 0 < S_h ≤ w̄_h. Assume each Φ_h is continuous with Φ_h ≤ 1, and that on the
  top face (w_h = w̄_h) spending satisfies w̄_h Φ_h(w) ≥ S_h. Then some w has w_h Φ_h(w) = S_h for every h. **No lower
  bound on Φ_h is used.** Proof: Brouwer (harfe/fixed-point-theorems-lean4, MIT) applied to
  w_h ↦ max S_h (min w̄_h (w_h + S_h − w_h Φ_h(w))). At a fixed point:
  - the lower clamp would force S_h(1 − Φ_h) < 0, which contradicts Φ_h ≤ 1;
  - the upper clamp together with the face condition gives equality;
  - in the interior, the fixed-point equation is the budget equation.
- **floor_face**: 742's floor implies the face condition with w̄_h = S_h/phimin. So 747 is strictly more general than 742.
- **a3_face**: the full A3 equilibrium (weights, positive prices, holdings, feasibility, first-order conditions with
  equality on held issues, clearing, every budget Σ_j q_j u_hj = S_h). It is assumed only that the face condition holds at planner
  maximisers inside the box.

## Still OPEN
Deriving the face condition from primitives. It requires that a household at its top weight w̄_h spends at least
S_h, whatever the other households' weights are within their boxes. With bounded capacity K and every other household also at
its top weight, the planner may still give household h nothing. So for some primitives the condition, and possibly
the equilibrium itself, can fail.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 748, 749: face condition derived from primitives.
- Nothing in this note stays OPEN.

## Witness / NEGATIVE backfill

Label mismatch flagged and fixed: this note said PARTIAL while the formal header says PROVED (face condition OPEN in this stage, derived in 748/749); the note label now matches the header. `weights_face_witness` applies `weights_face` and `floor_face` by name in the one-household model (`S = 1`, `wb = 2`, `Φ = 1/2`). `weights_without_face_NEGATIVE` drops the named hypothesis `hface` in the same model with `Φ = 0` (continuity and `Φ ≤ 1` retained): no weight profile satisfies `w * Φ = S`. Qualified `#print axioms` lines for both are in the formal file. This backfill was not compiled in this round (no local compile run) and the axiom-audit output is not in evidence here; the compiled status above refers to the pre-existing stage content.
