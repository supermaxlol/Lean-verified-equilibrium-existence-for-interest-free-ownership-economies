# Stage 692 — EZLimit

Status: PARTIAL

File: [`formal/EZLimit.lean`](../../formal/EZLimit.lean). Axiom audits: 5 qualified `#print axioms` (`EZLimit.rate_limit`, `EZLimit.rate_vanish`, `EZLimit.rateT_floor`, `EZLimit.rate_limit_witness`, `EZLimit.rate_limit_hk_drop_NEGATIVE`); `evidence/axioms/EZLimit.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

The infinite-horizon limit of 676's value coefficient A_n (676 open item).

## Results
1. Under the change of variable B = A^(1/(1-ρ)) the recursion is geometric: B' = 1 + k·B with k = (β m^ρ)^(1/(1-ρ)).
2. `B_limit`, `A_limit`: for k < 1, B_n → 1/(1−k) and A_n → (1−k)^(ρ−1).
3. `rate_limit`: the consumption rate converges to 1 − k; `rate_vanish`: for k ≥ 1 the rate at horizon n is at most 1/(n+2) (no positive infinite-horizon rate).
4. `BT_bound`, `rateT_floor`: with date-varying m and a uniform bound k n ≤ k̄ < 1, coefficients stay bounded and the rate stays at least 1 − k̄ at every horizon.

## Not claimed / OPEN
- Limits with time-varying m outside the log case (676's dated value handles finite horizons only).

Limits (actual): `rate_limit`/`A_limit` assume `hρ1 : ρ < 1`, `hβ : 0 < β`, `hm : 0 < m` and `hk : kk ρ β m < 1`; `rate_vanish` instead assumes `1 ≤ kk ρ β m` and proves only the bound `rate ρ β m n ≤ 1 / (n + 2)` at each `n` (no separate `Tendsto` statement is proved for that case). `BT_bound`/`rateT_floor` assume a uniform bound `∀ n, kk ρ β (m n) ≤ kb` with `0 ≤ kb < 1` and `∀ n, 0 < m n`; no limit theorem for time-varying `m` is proved in this file. The file header label is PARTIAL; this note previously said PROVED and is corrected to PARTIAL to match.

## Witness and NEGATIVE

`rate_limit_witness`: `ρ = 0`, `β = 1 / 2`, `m = 1`, so `kk 0 (1 / 2) 1 = 1 / 2 < 1`; `rate_limit` applied by name. `rate_limit_hk_drop_NEGATIVE`: same `ρ = 0`, `m = 1` with `β = 2`; `hρ1`, `hβ`, `hm` retained, `hk` dropped (`kk 0 2 1 = 2`), and the conclusion fails because the rate is positive at every horizon and so cannot tend to `1 - 2 = -1`.
