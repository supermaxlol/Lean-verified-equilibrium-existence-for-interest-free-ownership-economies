# Stage 936: CapitalOutput (the capital-output ratio)

Status: PROVED

File: [`formal/CapitalOutput.lean`](../../formal/CapitalOutput.lean) (4 audited declarations; imports Mathlib, `DepreciationGolden`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

At the stationary capital stock `K*_δ` of Stage 922:

* `kstar_pow`: `K*_δ^(1 - α) = α A β / (1 - β (1 - δ))`.
* `capital_output`: `K*_δ / Y = α β / (1 - β (1 - δ))`, where `Y = A K*_δ^α`.

So the ratio of capital to output depends only on the capital share `α`, patience `β` and wear
`δ`. Productivity `A` changes the scale of the economy, not this ratio.

## Not claimed

Paths away from the stationary state.

## Backfill witness and NEGATIVE

- `capital_output_witness` applies `capital_output` by name at `α = 1 / 2`, `A = 2`, `β = 1 / 2`, `δ = 0`.
- `capital_output_NEGATIVE` drops the single named hypothesis `hβ1` (`β < 1`) in the same model with `β = 2`; then `kstar_d (1 / 2) 2 2 0 = 4`, the capital-output ratio is `1`, and the formula gives `-1`, so the conclusion fails.
- Audited count 2 → 4, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
