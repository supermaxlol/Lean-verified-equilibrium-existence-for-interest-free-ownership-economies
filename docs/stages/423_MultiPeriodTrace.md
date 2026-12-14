# Stage 423: exact three-household, two-enterprise, multi-date trace

Status: PROVED

File: [`formal/MultiPeriodTrace.lean`](../../formal/MultiPeriodTrace.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 14 clean audits).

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
