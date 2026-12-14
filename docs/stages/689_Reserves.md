# Stage 689 — Reserves

Status: PROVED

File: [`formal/Reserves.lean`](../../formal/Reserves.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 2 linter warnings, not errors).

In stage 680 the claims fund is only the period's contributions, and whatever it does not pay out is handed back in the same period. Protection had no balance sheet over time. Here the fund keeps a share `lam ∈ [0,1]` of its unspent balance as a reserve `r ≥ 0`, which is added to the next period's fund.

The state is (savings, installed holdings, reserve). In each state:
- the fund is `F = τ Σ finc2 + r`;
- allowed claims `A` are paid at the rate `frac F A`;
- the share `lam` of `F − paid` becomes the next reserve;
- the rest is returned equally, then the voted income pool and saving run as in 680.

## Results
1. `rstep_exists`, `rstep_pos`, `rstep_unique`, `rpath_exists_unique`: exactly one path for every sequence of states. Savings stay > 0; holdings and the reserve stay ≥ 0.
2. `balance3`: Σ resources after both pools + new reserve = Σ income + old reserve. The reserve only moves resources across periods.
3. `pay3_le_fund`: the fund never pays more than contributions plus the reserve.
4. `reserve_covers`: if claims ≤ contributions + reserve, they are paid in full, even when they exceed this period's contributions.
5. `reserve_le`: r' ≤ lam (τ Σ finc2 + r). `reserve_zero`: with lam = 0 and r = 0, no reserve is carried (680).

## Not claimed
- An optimal or voted retention rate `lam`.
- Investing the reserve.
- Households foreseeing the reserve.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 711, 713, 748: voted retention rate (711); reserve under joint failure (713/748); investing the reserve OPEN.
- Whatever the list does not cover stays OPEN.
