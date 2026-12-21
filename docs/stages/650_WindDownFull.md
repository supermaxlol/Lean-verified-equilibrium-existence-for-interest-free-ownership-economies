# Stage 650: WindDownFull

Status: PARTIAL (aligned to the `formal/WindDownFull.lean` file header; this note previously said PROVED — label mismatch flagged)

File: [`formal/WindDownFull.lean`](../../formal/WindDownFull.lean). Axiom audits: 7 qualified `#print axioms` (`WindDownFull.net_rest`, `WindDownFull.paid_pay`, `WindDownFull.division_delivers`, `WindDownFull.claimants_receive`, `WindDownFull.failure_xpath`, `WindDownFull.division_delivers_witness`, `WindDownFull.division_delivers_hw_drop_NEGATIVE`); `evidence/axioms/WindDownFull.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 5, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Question:** After stage 649, do stage 524's tilt and pool layers still hold on the failure payoffs?

**Answer:** Yes. Stage 524 is generic over any `FullCycle.Setup`, and its claims layer already *is* stage 538's wind-down rule.

- `net_rest`, `paid_pay`: 524's `net = max(R − φD, 0)` is 538's `rest`, and `paid = min(R, φD)` is 538's total paid to claimants, with all claims treated as one bucket.
- `failure_zero`: if the gross payoff is at or below the claims, owners get 0 and claimants get the whole payoff.
- `division_delivers`, `divisions_total`: a tilted project is two divisions with separate liability, as 524 itself treats it. Wind each division down with 538's `wind`. Holders are then credited exactly `netA P a s j · u h j`, which is the payoff in 524's pre-pool income.
- `claimants_receive`: claimants receive exactly `paidA`.
- `failure_xpath`: the pool layer acts only on pre-pool income, so 524's accounts and its unique path apply unchanged. With stage 601's storage this extends to joint failure.

**Closes:** the 538/543/552 item "embed failure pricing into 524", and the 524 re-check that 649 left open.

**Not claimed:** voting and filing rules beyond 524's own limits.

Limits (actual): `division_delivers` assumes a positive division weight (`hw : 0 < w`), positive total holdings (`hu`) and the firm account holding capacity times gross payoff (`hf`); `failure_xpath` assumes `δ h > -1` (`hδ`) and positive initial savings (`hS0`). Voting and filing rules beyond stage 524's own limits are not claimed.

## Witness and NEGATIVE

`division_delivers_witness`: one state, project and holder (`Fin 1`), allowed claims bucket `φ * D = 1 / 2`, gross payoff `R = 2` (so `net = 3 / 2`), `w = 1`, `u = 1`, firm account `st.f = 2`; `division_delivers` applied by name. `division_delivers_hw_drop_NEGATIVE`: same claims, payoff and holdings with `hu` and `hf` retained for `w = -1` (hence `st.f = -2`), dropping `hw`; the wind-down credits the holder `0`, not `w * u h * net = -3 / 2`.
