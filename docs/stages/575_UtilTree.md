# Stage 575: UtilTree

Status: PROVED

File: [`formal/UtilTree.lean`](../../formal/UtilTree.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 2 linter warnings, not errors).

Label: **proved**, under the assumptions below.

Stage 390's event-tree argument for any `Util` (Gap C redesign, step 2).

This is `ConsumptionFloor` (stage 390) from `inc` to `equilibrium_exists`, with CRRA's `u γ`
replaced by a `Util` `V` (stage 574) and `c^{−γ}` by `V.d c`. The price cap `Vb · E^γ / π`
becomes `Vb · (V.d E)⁻¹ / π`. The γ-free parts (the event tree, the box, the clip map, the
truncated clearing, `Sb`) are copied unchanged.

## Witness and NEGATIVE

Witness: `equilibrium_exists_witness`.
The tree has two nodes. Node `1` is the child of root node `0`.
One asset is traded at the root only. It pays `1` at both nodes.
Two households have CRRA coefficient `2`, weight `1` and endowment `2`.
Every headline hypothesis is checked for this economy.
The headline is then applied to it.

NEGATIVE: `equilibrium_exists_NEGATIVE`.
The same economy has endowment `0` everywhere.
This drops the endowment positivity hypothesis `he`.
Positive consumption cannot sum to zero endowment.
So the headline conclusion fails.
