# Stage 761 — ProductivityResale

Status: PROVED

File: [`formal/ProductivityResale.lean`](../../formal/ProductivityResale.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx).

701's open item: installed units of a different productivity.

An installed unit of `j` has productivity `a > 0` relative to a new unit of `k`: `R s j = a · R s k` in every state.

## Results
1. `resv_scale`: reservation prices scale, `resv j = a · resv k`.
2. `held_le_scaled`: an asset held positively is priced at most `a` times its scaled substitute.
3. `resale_eq_scaled`: if each is held by some household, `q j = a · q k`. Installed units resell at the new-unit price
   per unit of effective capacity.
4. `seller_neutral_scaled`: at that price, selling `x` installed units and buying `a·x` new ones changes no household's
   wealth in any state and no spending. The no-resale loops give the same paths with capacity counted in effective units.
5. `reduces_701`: `a = 1` gives 701 `resale_eq`.

## Not claimed / OPEN
- Productivity that differs by state (the two are then different assets; only the Kelly conditions apply).
- Privately known productivity: that is lemons (716/760).
- Existence with the installed stock as a second traded asset, in Lean (still OPEN from 701).
