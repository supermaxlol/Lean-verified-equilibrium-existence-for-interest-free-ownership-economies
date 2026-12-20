# Stage 922: DepreciationGolden (the return on capital with depreciation)

Status: PROVED

File: [`formal/DepreciationGolden.lean`](../../formal/DepreciationGolden.lean) (9 audited declarations; imports Mathlib, `ModifiedGoldenRule`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

Stage 916 had no depreciation. Here a fraction `δ ≥ 0` of capital wears out each date, so
the gross return is `R(K) = 1 - δ + α A K^(α - 1)`. Write `D = 1 - β (1 - δ)`.

* `kstar_d_pos`: the stock `K*_δ = (α A β / D)^(1 / (1 - α))` is positive.
* `golden_rule_d`: at `K*_δ` the patient holder's condition `β R(K*_δ) = 1` holds.
* `golden_unique_d`: `K*_δ` is the only positive stock where it holds.
* `kstar_d_zero`: with `δ = 0` it is Stage 916's `K*`.
* `kstar_d_anti`: faster wear lowers the stationary stock: `δ1 < δ2` gives `K*_δ2 < K*_δ1`.
* `others_d`: every less patient household has `β_i R(K*_δ) ≤ 1`, so Stage 908's test still
  says it holds no capital.

So depreciation changes the size of the capital stock, not who holds it.

The economic reading is a wear rate `0 ≤ δ ≤ 1`. The proofs need only `δ ≥ 0`, so they cover that
range; values above one have no physical meaning here and are not used anywhere in the argument.

## Not claimed

Wages and resource clearing with depreciation (Stage 921 has `δ = 0`),
and the path to the stationary state.

## Witness and NEGATIVE (already in file)

- Check-first: `witness_golden_rule_d` (applies `golden_rule_d` and `kstar_d_pos` by name at `α = β = 1 / 2`, `A = 1`, `δ = 0`) and `D_pos_NEGATIVE` (drops the named hypothesis `hβ1`, `β < 1`, at `β = 2`, `δ = 0`) were already present in the formal file, with qualified `#print axioms` lines; no formal edit was made in this round.
- Audited count corrected 7 → 9 to match the nine qualified `#print axioms` lines. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
