# Stage 829 — ReserveChoice (which capacity and reserve pay every claim on every path)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded)

File: [`formal/ReserveChoice.lean`](../../formal/ReserveChoice.lean) (8 theorems and 1 definition; imports RepeatedShocks). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

## Setting

826 fixes the regular capacity `C` and the reserve target `T` and asks which claims paths are paid. Here `C` and `T`
are chosen. Claims at each date lie in `[0, Lmax]`. A pair `(C, T)` *covers* when every such claims path is paid in
full at every date (826's buffer shortfall `d` never passes `T`).

## Proved

- **`d_const`, `drains`.** If the same excess `a > 0` arrives every date, the shortfall after `t` dates is `t·a`, so
  it passes any finite reserve.
- **`d_zero`.** If no date has an excess, the shortfall is zero.
- **`covers_iff`.** With `T ≥ 0` and `Lmax ≥ 0`, `(C, T)` covers exactly when `C ≥ Lmax`. No finite reserve makes up
  for a capacity below the largest claim.
- **`covers_any_T`.** With `C ≥ Lmax` every reserve `T ≥ 0` covers; the reserve is never drawn.
- **`best_worst_case`.** With the 806 steady payout `I − C`, `C = Lmax` covers for every `T ≥ 0`, and every covering
  capacity pays at most `I − Lmax`, with equality only at `C = Lmax`.

## Not claimed

- Under the every-path criterion the capacity is derived and the reserve has no role. A capacity below `Lmax` (and a
  positive reserve) is sensible only if some claims paths may go unpaid; the tolerated probability of that must then
  be stated. That tolerance is a primitive of the model, not something it derives.
- No probability law over claims paths is used here.

## Witness and NEGATIVE

Witness and NEGATIVE were already present in the formal file, so no formal change was made in this round. `witness_covers_iff` applies `covers_iff` by name at largest claim `5`, capacity `5`, reserve `0`. `covers_NEGATIVE` drops the named hypothesis `hC` (`Lmax ≤ C`) in the same model: capacity `3` against largest claim `5` does not cover, even with reserve `10`.
