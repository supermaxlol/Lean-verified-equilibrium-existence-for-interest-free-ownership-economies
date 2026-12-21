# Stage 966: LabourCapitalCRS (labour, wages and capital at the stationary state, solved together)

Status: PROVED

Scope check: The joint theorem uses the interior hours formula without requiring phi rho Lw at most w, so corner cases are not covered. The claims below are limited to what the Lean states.


File: [`formal/LabourCapitalCRS.lean`](../../formal/LabourCapitalCRS.lean) (6 audited declarations; imports Mathlib, `HolderFixedPoint`, `HolderLabour`, `WageGrant`). Not compiled in this backfill round; no CI verdict in evidence.

Output is `Y = A K^α L^(1-α)`. Write `k = K / L` for capital per unit of labour.

* `scale`: `A (k L)^α L^(1-α) = L · A k^α`. Output per unit of labour depends only on `k`.
* `exhaust`: output is paid out as `mpk(k) · K + wage(k) · L`. Capital income plus wages is all of
  output.
* `stationary`: at the stationary ratio `k* = K*_δ` of Stage 922, with `w = wage(k*)` and
  `ρ = (R - 1) k*`, the wage and `ρ` are positive and `β R = 1`.
* `joint`: total labour `L*` from Stage 965 is positive and solves the holder's feedback equation,
  and capital `K* = k* L*` is positive and pays out all of output.

So at the stationary state the capital ratio fixes the wage and the capital income per unit of
labour. These fix total labour and the holder's hours, which fix capital and output.

## Not claimed

The same loop off the stationary state, along a transition path.

## Backfill audit

Witness and NEGATIVE were already in the formal file, so no formal
change was made in this round: `witness_exhaust_stationary` applies
`exhaust` and `stationary` by name at `α = β = 1 / 2`, `A = 1`,
`δ = 0`, `k = L = 1`, and `stationary_NEGATIVE` drops the named
hypothesis `hα1` (`α < 1`) at `α = 2`, where the wage at the stationary
ratio is negative. Only the audited-declaration count above was
corrected, from four to the six `#print axioms` lines in the file.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
