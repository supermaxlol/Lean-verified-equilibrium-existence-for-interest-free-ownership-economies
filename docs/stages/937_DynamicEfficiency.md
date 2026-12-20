# Stage 937: DynamicEfficiency (no over-accumulation)

Status: PROVED

File: [`formal/DynamicEfficiency.lean`](../../formal/DynamicEfficiency.lean) (6 audited declarations; imports Mathlib, `DepreciationGolden`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

The golden-rule stock `K_gold = (α A / δ)^(1 / (1 - α))` is where the marginal product of capital
equals wear, `mpk(K_gold) = δ`. In the standard theory it gives the most consumption
`A K^α - δ K` that can be kept up forever; that maximum is not proved here. This stage compares it with the stationary stock `K*_δ` of Stage 922.

* `net_return`: at `K*_δ`, `mpk - δ = (1 - β) / β`. The net return is positive and set by
  patience alone.
* `above_wear`: so `δ < mpk(K*_δ)`.
* `golden_mpk`: `mpk(K_gold) = δ`.
* `below_golden`: for `δ > 0`, `K*_δ < K_gold`.

So the economy holds less capital than the golden rule. It does not save too much: an
interest-free ownership economy run by the most patient household is dynamically efficient in
this sense.

## Not claimed

That consumption rises along every path toward `K_gold`, and anything off
the stationary state.

## Backfill witness and NEGATIVE

- `below_golden_witness` applies `below_golden` by name at `α = 1 / 2`, `A = 2`, `β = 1 / 2`, `δ = 1`.
- `below_golden_NEGATIVE` drops the single named hypothesis `hβ1` (`β < 1`) in the same model with `β = 2`; then `kstar_d (1 / 2) 2 2 1 = 4` while `kgold (1 / 2) 2 1 = 1`, so the conclusion `4 < 1` fails.
- Audited count 4 → 6, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
