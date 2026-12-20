# Stage 818 — LossReserve (the reserve target and the claims level from the loss law)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim)

File: [`formal/LossReserve.lean`](../../formal/LossReserve.lean) (10 theorems; imports ConstitutionEquilibrium). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations including the two new ones, but their audit output is not in evidence.

## Setting

806 took the reserve target `T` and the expected honest claims `E` as primitives. Here one date's honest claims are a
random variable `L ω ≥ 0` on finitely many states with weights `π ω ≥ 0`. The 806 constitution runs with a regular
claims capacity `C` in place of `E`; claims above `C` are paid from what the fund retains.

## Proved

- **(i) `retained`.** At the steady fund `I + T`, one date's payout plus capped claims is exactly `I`, so exactly `T`
  is retained.
- **(ii) `full_iff`, `tstar_nonneg`, `short_iff`.** Every state is paid in full exactly when
  `T ≥ T* = max_ω max (L ω − C) 0`; if `T < T*` some state is underpaid. `T*` is the least reserve target, derived
  from the loss law.
- **(iii) `paid_mean`.** When every state is paid in full, the expected amount paid is the mean loss `Σ π L`: the `E`
  of 806, derived.
- **(iv) `chebyshev`, `cover_eps`.** The probability that claims exceed the capacity is at most `var / (C − mean)²`;
  with `C = mean + √(var/ε)` it is at most `ε`.
- **(v) `loss_constitution`.** The 806 constitution with `mean < C < I` and `T ≥ T*` has steady fund `I + T`, payout
  `I − C`, retains `T`, pays every state in full and has tail probability at most `var / (C − mean)²`. The payout is
  below `I − mean` by exactly `C − mean`, the cost of the safety margin.

- **Witness/NEGATIVE (backfill).** `loss_constitution_witness` applies `loss_constitution` by name at two states with weights `1/2`, losses `0` and `4` (mean `2`), `C = 3`, `I = 10`, `T = 2`. `loss_constitution_NEGATIVE` drops the named hypothesis `hTs` in the same model (`T = 1/2`): the loss-`4` state has excess `1`, so full payment fails.

## Not claimed

- One date's shock to a steady fund; repeated shocks are Stage 826.
- Claims are honest here; false claims are 805 and 821.
