# Stage 708 — LargeHousehold

Status: PROVED

File: [`formal/LargeHousehold.lean`](../../formal/LargeHousehold.lean). Axiom audits: 3 qualified `#print axioms` (`LargeHousehold.no_wealth_free_rate`, `LargeHousehold.no_wealth_free_rate_witness`, `LargeHousehold.no_wealth_free_rate_hκ_drop_NEGATIVE`); `evidence/axioms/LargeHousehold.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

695's open item: environments reacting to the SIZE of the household's position. Answer: homotheticity FAILS.

## Results
1. `obj_one`, `obj_tenth`: closed forms of the log-utility objective under linear price impact (return 2 − (1−κ)W).
2. `ret_pos`: the return stays positive for W ≤ 1.
3. `no_wealth_free_rate`: no consumption rate is optimal at both W = 1 and W = 1/10 (optimum > 0.55 at W = 1, < 0.55 at W = 1/10).

So 695's scale-free condition is sharp: with price impact, no C(n,e)·U(W) form holds.

## Not claimed / OPEN
- Existence of optimal policies for general size-reactive environments (standard, not formalised).
- Bounds on how far the rate moves when price impact is small.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 715, 726, 735, 736: price impact; optimal policy; log without truncation; infinite horizon.
- Nothing in this note stays OPEN.

Limits (actual): the result is for the specific one-period log objective `obj W κ = κW · (2 − (1−κ)W)(1−κ)W` (linear price impact, `β = 1`) at the two wealths `W = 1` and `W = 1 / 10`, with the rate restricted to `κ ∈ [0, 1]`; it is a negative result about wealth-free rates in this model, not a general existence or rate-movement bound (both OPEN as originally written, later stages above notwithstanding). The file header label is PROVED; this note previously said NEGATIVE and is corrected to PROVED to match — the proved statement itself is the negative claim.

## Witness and NEGATIVE

`no_wealth_free_rate_witness`: rate `κ = 1 / 2`, objective values `3 / 8` at `W = 1` and `39 / 8000` at `W = 1 / 10`; `no_wealth_free_rate` applied by name to show `1 / 2` is not optimal at both. `no_wealth_free_rate_hκ_drop_NEGATIVE`: same objective and wealths with `κ = -20`; the named condition `κ ∈ Icc 0 1` is dropped and `-20` beats every rate in `[0, 1]` at both wealths, so the conclusion fails without the domain restriction.
