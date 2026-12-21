# Stage 689 — Reserves

Status: PARTIAL

File: [`formal/Reserves.lean`](../../formal/Reserves.lean). Axiom audits: 5 qualified `#print axioms` (`Reserves.rpath_exists_unique`, `Reserves.balance3`, `Reserves.reserve_covers`, `Reserves.rpath_exists_unique_witness`, `Reserves.rpath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/Reserves.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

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

Limits (actual): `rpath_exists_unique` assumes depreciation `hd1 : ∀ j, d j ≤ 1`, retention `hl0 : 0 ≤ lam`, `hl1 : lam ≤ 1` and an admissible initial state `hp0 : Ok p0` (savings positive, holdings and reserve nonnegative); the setup family `P`, depreciation `d`, retention `lam`, initial state and state sequence are supplied. `balance3` needs only a nonempty household type; `reserve_covers` assumes solvency `hsolv` (claims at most contributions plus reserve). The retention rate is a fixed rule, not voted or optimal; the reserve is held, not invested; households do not foresee it. The file header label is PARTIAL; this note previously said PROVED and is corrected to PARTIAL to match.

## Witness and NEGATIVE

`rpath_exists_unique_witness`: one state/project/household, family `fun _ => unitSetup` (679), depreciation and retention `1 / 2`, initial savings, holdings and reserve `1`, states `fun _ => 0`; `rpath_exists_unique` applied by name. `rpath_exists_unique_hd1_drop_NEGATIVE`: same family, retention, initial state and states with depreciation `2`; `hl0`, `hl1`, `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
