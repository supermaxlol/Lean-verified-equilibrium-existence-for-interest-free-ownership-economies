# Stage 704 — EffortFixedPoint

Status: PARTIAL

Scope check: Says it closes 681's effort item, but uniqueness, closed graph and compact range are only argued on paper. The claims below are limited to what the Lean states.


File: [`formal/EffortFixedPoint.lean`](../../formal/EffortFixedPoint.lean). Axiom audits: 5 qualified `#print axioms` (`EffortFixedPoint.effort_fixed`, `EffortFixedPoint.effort_equilibrium`, `EffortFixedPoint.effort_unique`, `EffortFixedPoint.effort_fixed_witness`, `EffortFixedPoint.effort_fixed_hmap_drop_NEGATIVE`); `evidence/axioms/EffortFixedPoint.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Closes 681's within-period effort item: a contract value `m` consistent with the effort and equilibrium it induces.

## Results
1. `effort_fixed`: continuous valuation mapping a box into itself has a consistent `m` (Brouwer).
2. `effort_equilibrium`: continuity follows from unique period equilibria with closed graph and compact range (651's `cont_of_unique`).
3. `effort_unique`: valuation Lipschitz with constant < 1 ⇒ consistent `m` unique.

## Not claimed / OPEN
- Instance check (unique + closed graph + compact) for every 507 setup is PROVED ON PAPER only, as for 651.
- Uniqueness without the contraction condition (multiple self-fulfilling effort levels possible).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 714: effort selection (least/greatest consistent value).
- 714 assumes the valuation is monotone in m; 750 proves that only when control is fixed. The vote-reactive case stays OPEN.

Limits (actual): `effort_fixed` assumes `hlh : lo ≤ hi`, continuity `hc : ContinuousOn Φ (Icc lo hi)` and the box mapping into itself `hmap`; the box and valuation `Φ` are supplied. `effort_equilibrium` additionally assumes a closed equilibrium graph `hE`, unique outcomes `hU`, compact range `hK`/`hxK` and a continuous valuation rule `hV` — the instance check for every 507 setup is on paper only. `effort_unique` assumes the contraction bound `hL : L < 1` with `hlip`; uniqueness without it is not claimed. The file header label is PARTIAL and this note already said PARTIAL; no label correction was needed.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `effort_fixed`. `effort_fixed_witness`: one project, unit box, `Φ m j = m j / 2 + 1 / 2` with `hlh`, `hc`, `hmap` checked in the proof; `effort_fixed` applied by name. `effort_fixed_hmap_drop_NEGATIVE`: same box and form with `Φ m j = m j / 2 + 2`; `hlh` and `hc` retained, named hypothesis `hmap` dropped, and a fixed point in the box would need `m 0 = 4`. The affine model checks non-vacuity of `effort_fixed` and the necessity of `hmap`; it does not instantiate `effort_equilibrium`'s equilibrium-continuity route or `effort_unique`.
