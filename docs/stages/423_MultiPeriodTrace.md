# Stage 423: exact three-household, two-enterprise, multi-date trace

Status: PROVED

File: [`formal/MultiPeriodTrace.lean`](../../formal/MultiPeriodTrace.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 16 declarations with qualified `#print axioms` lines (14 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

## Results
- `dist_total`: total distributions = Σ_j (units of j) × (net per unit of j).
- Date 1 (normal): nets (2, 1); households receive 10, 11, 9.
- Date 2 (workshop loss 14): reserve 4, pool 6 of a claim of 10, owners 4 (`date2_waterfall`);
  nets (2, 3/5); households receive 10, 9, 7; total 26 (`date2_conserved`).
- Reinvestment: half of each date-2 distribution buys a new farm issue at price 2; proceeds 13;
  farm units 33/2; farm shares (1/2, 3/10, 1/5) → (5/11, 7/22, 5/22), summing to 1; next
  resources (6, 11/2, 9/2), all positive.
- Date 3 counterexample: a workshop loss of 30 gives net −1 per unit, so without limited
  liability (stage 402) owners would owe beyond output.

## Not claimed
- The numbers are a fixture, not data about any real enterprise.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_dist_total` applies `dist_total` to the exact trace at date 2 (`hold`, `L2`, `B`, `out`, `N`, pool `6`), with conserved total `26`, waterfall `4/6/4` at enterprise `1`, farm shares summing to `1`, and next resources `6, 11/2, 9/2`.
* NEGATIVE: `net_nonneg_NEGATIVE` drops `hcover` of `CycleWaterfall.net_nonneg` on the same trace at date 3 (`L3`): owner loss `20 > 10 = N 1 · out 1` and net distribution `-1`, not nonnegative.
* Composition: The witness composes the stage-401 waterfall accounting with this stage's trace fixtures; the NEGATIVE is the same trace at the boundary date.
* Hollow test: Conservation of distributions is derived from holdings clearing supply. Label unchanged: PROVED.
