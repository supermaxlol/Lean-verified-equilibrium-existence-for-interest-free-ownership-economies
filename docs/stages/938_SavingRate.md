# Stage 938: SavingRate (the saving rate and the consumption share)

Status: PROVED

File: [`formal/SavingRate.lean`](../../formal/SavingRate.lean) (4 audited declarations; imports Mathlib, `CapitalOutput`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

In the stationary state of Stages 922 and 923 the economy invests `δ K` each date to replace wear
and consumes the rest of output.

* `consumption_share`: consumption is the fraction `1 - δ α β / (1 - β (1 - δ))` of output.
* `saving_rate_below_alpha`: the investment rate `δ α β / (1 - β (1 - δ))` is strictly below the
  capital share `α` (for `β < 1`).

So the economy reinvests less than capital earns. The rest of capital income is consumed by the
holder, which is what Stage 928 found.

## Not claimed

Saving rates along paths away from the stationary state.

## Backfill witness and NEGATIVE

- `saving_rate_below_alpha_witness` applies `saving_rate_below_alpha` by name at `α = 1 / 2`, `β = 1 / 2`, `δ = 1`.
- `saving_rate_below_alpha_NEGATIVE` drops the single named hypothesis `hβ1` (`β < 1`) in the same model with `β = 2`; the investment rate is then `1`, which is not below `α = 1 / 2`, so the conclusion fails.
- Audited count 2 → 4, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
