# Stage 680 — PooledLoop

Status: PROVED

File: [`formal/PooledLoop.lean`](../../formal/PooledLoop.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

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
