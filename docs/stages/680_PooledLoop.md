# Stage 680 — PooledLoop

Status: PARTIAL

File: [`formal/PooledLoop.lean`](../../formal/PooledLoop.lean). Axiom audits: 5 qualified `#print axioms` (`PooledLoop.ppath_exists_unique`, `PooledLoop.pools2_balance`, `PooledLoop.installed_claims_covered`, `PooledLoop.ppath_exists_unique_witness`, `PooledLoop.ppath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/PooledLoop.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Closes 679's open item. In 679, installed units paid their owners after both pools, so protection covered only new units.
Here installed output goes through the same steps as new output:
- private losses: the owner keeps `z h s` of installed output;
- claims pool: the allowed claim `d h s (1 − z h s)` × installed output joins the claims, and the kept installed output joins the levy base;
- voted income pool: its base includes installed output.

Results:
- `finc2_pos`, `fsettled2_pos`, `final2_pos`: resources stay positive.
- `pstep_exists`, `pstep_pos`, `pstep_unique`, `ppath_exists_unique`: exactly one path for every state sequence (under 507's `hinj`).
- `pools2_balance`: total after both pools = total income before them, installed output included. Protection is funded from members' own income only.
- `installed_claims_covered`: when the fund covers allowed claims, every allowed claim, installed losses included, is paid in full.

Not claimed:
- outside claimants on installed units' payoff;
- control-vote weight for installed units (votes are by new units, as in 679);
- a resale market;
- forward-looking saving.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 686, 691, 700, 701: forward-looking saving, installed votes, outside claims, resale.
- Nothing in this note stays OPEN.

Limits (actual): `ppath_exists_unique` assumes depreciation `hd1 : ∀ j, d j ≤ 1` and an admissible initial state `hp0` (savings positive, holdings nonnegative); the setup family `P` indexed by installed capacity is supplied, including each setup's `hinj`, and the shock sequence is supplied. `pools2_balance` is an accounting identity for any setup/holdings/prices/units with a nonempty household type; `installed_claims_covered` pays claims in full only under solvency `hsolv : Σ allowed ≤ fund`. No outside claimants on installed payoff, no control-vote weight for installed units, no resale market. The file header label is PARTIAL; this note previously said PROVED and is aligned to the header.

## Witness and NEGATIVE

`ppath_exists_unique_witness`: one state/project/household, constant family `fun _ => unitSetup` (679's unit setup), initial savings and holdings `1`, shocks `fun _ => 0`, depreciation `1 / 2`; `ppath_exists_unique` applied by name. `ppath_exists_unique_hd1_drop_NEGATIVE`: same family, initial state and shocks with depreciation `d = fun _ => 2`; `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
