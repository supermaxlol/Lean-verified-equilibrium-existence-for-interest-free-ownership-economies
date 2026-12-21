# Stage 914: ConstrainedWelfare (welfare in the no-borrowing stationary state)

Status: PROVED

File: [`formal/ConstrainedWelfare.lean`](../../formal/ConstrainedWelfare.lean) (9 audited declarations; imports Mathlib, `StationaryHolder`). This backfill check was not compiled and no CI verdict for it is in evidence.

* `htm_value`: a household consuming a constant grant `y` gets `log y / (1 - β)`.
* `holder_value`: the capital holder gets `log ((R - 1) K + y) / (1 - β)`.
* `holder_gap`: with `R > 1`, `K > 0`, the holder's value is strictly higher at the same `β`.
* `grant_floor_value`: the grant gives every household a finite lifetime value.
* `no_grant_htm_zero`: with no grant and no saving, consumption is zero.

## Not claimed

Comparisons across different discount factors; welfare along the transition.

## Batch H audit

Witness: `holder_gap_witness` applies the value gap and holder value at
discount factor one half, return two, capital three and grant one.
NEGATIVE: `holder_gap_NEGATIVE` drops `1 < R` and the strict gap fails at
return one. Composition: `holder_value_stationary_composition` applies the
Stage 908 holder consumption path at the same parameters. Hollow test: the
headline is proved in the file. Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Witness and NEGATIVE were already in the file, so no formal edit was made in this round. Not compiled in this evidence; no CI verdict.
