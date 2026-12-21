# Stage 916: ModifiedGoldenRule (the return on capital from production)

Status: PROVED

File: [`formal/ModifiedGoldenRule.lean`](../../formal/ModifiedGoldenRule.lean) (6 audited declarations; imports Mathlib). This backfill edit was not compiled and no CI verdict for it is in evidence.

Output `A K^α`, `0 < α < 1`; gross return `R(K) = 1 + α A K^(α - 1)`.

* `kstar_pos`, `mpk_pos`: the stock `K* = (α A β / (1 - β))^(1/(1 - α))` and the marginal product
  are positive.
* `golden_rule`: `β R(K*) = 1`.
* `golden_unique`: `K*` is the only positive stock with `β R(K) = 1`.

## Not claimed

Depreciation; wages from production as grants.

## Backfill witness and NEGATIVE

- `golden_rule_witness` applies `golden_rule` by name at `α = 1 / 2`, `A = 2`, `β = 1 / 2` (there `kstar = 1` and the marginal product is `1`).
- `golden_rule_NEGATIVE` drops the single named hypothesis `hA` (`0 < A`) in the same model with `A = 0`; `hα`, `hα1`, `hβ`, `hβ1` still hold, the marginal product is `0`, and `β * (1 + mpk) = 1 / 2 ≠ 1`.
- No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
