# Stage 710 — ResaleFriction

Status: PROVED

File: [`formal/ResaleFriction.lean`](../../formal/ResaleFriction.lean). Axiom audits: 5 qualified `#print axioms` (`ResaleFriction.churn_cost`, `ResaleFriction.band_iff`, `ResaleFriction.band_collapse`, `ResaleFriction.band_iff_witness`, `ResaleFriction.band_iff_hupper_drop_NEGATIVE`); `evidence/axioms/ResaleFriction.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

701's open item: resale with frictions (seller receives (1−f) of the price).

## Results
1. `churn_cost`, `churn_strict`: selling installed and rebuying new keeps state wealth but costs f·q·x > 0, so resale is no longer outcome-neutral and no household churns.
2. `band_iff`: no marginal trade gains iff (1−f)q ≤ r ≤ q, where r is the holder's marginal value: an inaction band.
3. `band_collapse`: f = 0 gives r = q (701). `band_wide`: width f·q > 0.

Paths on which every holder's marginal value stays in its band have no resale, so they equal the no-resale loops of 678–702.

## Not claimed / OPEN
- Equilibrium resale price when valuations leave the band (second clearing condition).
- Lemons (privately known unit quality).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 716, 717: lemons; resale price outside the band.
- Nothing in this note stays OPEN.

Limits (actual): `band_iff` is about the linear marginal gain `gain r q f x` for a supplied marginal value `r`, price `q` and friction `f` (the iff itself needs no `0 ≤ f < 1` hypothesis); `churn_cost`/`churn_strict` assume equal payoff columns `hjk` and equal prices `hq`. The general-equilibrium resale price outside the band and lemons are not proved in this file (OPEN as originally written; later stages above notwithstanding). The file header label is PROVED and this note already said PROVED.

## Witness and NEGATIVE

`band_iff_witness`: `q = 1`, `f = 1 / 2`, marginal value `r = 3 / 4` inside the band `[1 / 2, 1]`; `band_iff` applied by name, unit buy and unit sell each lose `1 / 4`. `band_iff_hupper_drop_NEGATIVE`: same `q`, `f` with `r = 2`; the lower band condition `(1 - f) * q ≤ r` is retained, the named upper condition `r ≤ q` is dropped, and a unit buy gains, so the no-gain conclusion fails.
