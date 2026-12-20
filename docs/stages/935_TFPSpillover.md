# Stage 935: TFPSpillover (better technology raises wages, not the return)

Status: PROVED

File: [`formal/TFPSpillover.lean`](../../formal/TFPSpillover.lean) (5 audited declarations; imports Mathlib, `ProductionHolder`, `WageGrant`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

Compare two stationary economies (Stages 917 and 921) that differ only in productivity `A`.

* `kstar_mono_A`: higher `A` gives a strictly larger capital stock `K*`.
* `wage_mono_A`: higher `A` gives a strictly higher wage `(1 - α) A K*^α`.
* `return_same`: the gross return `R*` is the same in both. It is pinned by patience,
  `b R* = 1`, whatever the technology.

So in the stationary state a gain in productivity goes to wages and to a larger stock of
capital. It does not raise the rate the holder earns.

## Not claimed

The path from one technology to the other.

## Backfill witness and NEGATIVE

- `wage_mono_A_witness` applies `wage_mono_A` by name at `α = 1 / 2`, `A1 = 2`, `A2 = 4`, `b = 1 / 2`.
- `wage_mono_A_NEGATIVE` drops the single named hypothesis `h12` (`A1 < A2`) in the same model with the productivities swapped (`A1 = 4`, `A2 = 2`); the wages are `4` and `1`, so the conclusion `4 < 1` fails.
- Audited count 3 → 5, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
