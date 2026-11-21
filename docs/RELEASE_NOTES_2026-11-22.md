# Release notes — 22 November 2026 (v2.5)

Extends v2.4 (227 modules, 2,484 audited declarations) with Stages 388–395.

- Modules: 235 (was 227). Audited declarations: 2,589 (was 2,484).
- Each new module was compiled with `lake env lean` against the pinned Mathlib (v4.35.0), and its
  retained log shows 0 errors, 0 warnings, and only `[propext, Classical.choice, Quot.sound]`.
- Unlike v2.4, some new modules import earlier modules instead of restating them:
  `PathUniquenessIssuanceCommon` and `PathUniquenessSpread` import `PathUniquenessNoIssuance`;
  `PathUniquenessSharp` imports `PathUniquenessSpread`; `StrictPotentials` imports
  `DebreuAssembly` (stage 353) and `StrictRationalisation`.
- After compilation, header comments of six of the new files were edited (stage labels, cross-references).
  Only text inside `/- … -/` comments changed. A script checked that each file, with comments removed,
  is identical to the compiled version. The retained logs come from those compilations.
- `scripts/verify_release.py` passes for all 235 modules.
- Per-stage statements and limits: `docs/stages/388_*.md` to `docs/stages/395_*.md`.

## What is new

**Sequential incomplete markets (388, 390).**
- Two dates, consumption today, incomplete markets tomorrow, heterogeneous CRRA: equilibrium exists (388,
  by reduction to stage 386).
- Finite event tree, heterogeneous CRRA with `γ > 1`, non-negative payoffs, quantitative non-redundancy:
  a sequential equilibrium exists with strictly positive traded prices (390). A price-free consumption floor
  gives a price-free price bound, which breaks the circularity of stage 382.

**Path uniqueness at every horizon (389, 392, 393, 394).** For the stage-364 model, any two equilibria
with positive returns coincide at every horizon when:
- there is no issuance and `1 < γ < 2`, any households (389);
- all households share one patience, every `γ > 1`, without issuance (389) or with issuance (392);
- there is no issuance and `(γ − 1)·tanh(Δ/4) < 1`, `Δ = N·log(b_max/b_min)` (394; 393 proves the
  weaker `tanh(Δ/2)` version).

**Strict SMD for Lipschitz excess demand (391, 395).** Strictly concave, strictly monotone utilities with
unique demand rationalise a bounded Lipschitz Walras excess demand on the price cap.

## Still open (unchanged by this release)

- Sequential incomplete markets with `γ ≤ 1`, or with payoffs of either sign.
- Path uniqueness with different patience outside the `tanh(Δ/4)` region (no issuance), and with
  issuance for any `γ > 1`. Numerical searches (257 and 191 cases) found no second equilibrium; this is
  evidence, not proof.
- Strict SMD for merely continuous excess demand.
