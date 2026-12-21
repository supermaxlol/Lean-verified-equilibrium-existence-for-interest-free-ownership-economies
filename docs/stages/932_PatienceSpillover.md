# Stage 932: PatienceSpillover (a more patient holder raises everyone's wage)

Status: PROVED

File: [`formal/PatienceSpillover.lean`](../../formal/PatienceSpillover.lean) (6 audited declarations; imports Mathlib, `ProductionHolder`, `WageGrant`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

In the stationary state of Stages 917 and 921 the capital stock is set by the patience `b` of the
most patient household. This stage compares two economies that differ only in `b`.

* `kstar_mono`: a more patient top household means a strictly larger capital stock `K*`.
* `wage_mono`: the wage `(1 - α) A K^α` rises strictly with `K`.
* `spillover`: so every non-holder's consumption, its wage share `w(K*) / n`, is strictly higher
  when the holder is more patient.
* `return_falls`: and the gross return `R* = 1 / b` is strictly lower.

So concentration of capital in the most patient household is not a loss for the others in this
model: the more patient that household is, the more capital there is and the higher the wage.

## Not claimed

A welfare ranking across economies for the holder itself, or for
households with different patience.

## Backfill witness and NEGATIVE

- `spillover_witness` applies `spillover` by name at `α = 1 / 2`, `A = 1`, `b1 = 1 / 4`, `b2 = 1 / 2`, `n = 2`.
- `spillover_NEGATIVE` drops the single named hypothesis `h12` in the same model with the patience order reversed; by `spillover` itself the wage share at patience `1 / 2` is not below that at patience `1 / 4`, so the conclusion fails.
- Audited count 4 → 6, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
