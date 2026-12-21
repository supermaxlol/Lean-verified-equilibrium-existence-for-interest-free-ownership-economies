# Stage 1030: SecondaryTrading (secondary trading from household choice)

File: [`formal/SecondaryTrading.lean`](../../formal/SecondaryTrading.lean) (21 audited declarations; imports Mathlib, `NoArbitrageIssue`, `VotedPricedIssuance`). Label: **PROVED**, aligned with the formal header. The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Stage 884 left open a price that also clears a secondary market in existing units. Stage 887
derived the issue price from price-taking bidders. This stage derives the secondary price of
existing units the same way, from each household's own choice of trade, and links it to the
issue price.

**Setting.** A unit is worth `v`. Household `i` has cash `m_i ≥ 0` and `s_i ≥ 0` units. It
buys `z_i` units at price `p > 0` (sells if `z_i < 0`). Its end wealth is
`m_i - p z_i + (s_i + z_i) v` (`wealth`). Trades are `Feasible` when there is no short sale
(`z_i ≥ -s_i`) and no borrowing (`p z_i ≤ m_i`). A trade is `Optimal` when it is feasible
and no feasible trade gives more wealth.

**One household.**

* `wealth_eq`: wealth is `m + s v + z (v - p)`. `wealth_gain`: the last term is Stage 887's
  `gain` with no new units (`γ = 0`), where `unitValue = pstar = v` (`unitValue_zero`,
  `pstar_zero`).
* `fair_no_gain`: at `p = v` every trade leaves wealth unchanged, and every feasible trade is
  optimal (`fair_all_optimal`).
* `below_unique`: for `p < v` the unique optimal trade is to spend all cash, `z = m / p`.
  `above_unique`: for `p > v` it is to sell every unit, `z = -s`.
* `buy_interior_price`: if a positive purchase is best among all purchases, then `p = v`
  (Stage 887's `optimal_interior_price` at `γ = 0`). `sell_interior_price`: the same for a
  positive sale.

**The market.** `Clears v p m s z`: every `z_i` is optimal and `Σ z = 0`.

* `trade_sum_zero`: at any clearing profile the gains `z_i (v - p)` add up to zero. Trade
  moves value, it does not create it.
* `clearing_iff`: with some cash (`Σ m > 0`) and some units (`Σ s > 0`), a clearing profile
  exists exactly at `p = v`. Below value every household buys and nobody sells. Above value
  every household sells and nobody buys.
* `clears_no_gain`: at any clearing profile no household gains or loses from trade.

**Secondary market and issue together.**

* `law_one_price`: after an issue at Stage 887's no-arbitrage price `p*`, the value of a unit,
  and so the clearing secondary price, is `p*`. Secondary trades at it are neutral.
* `fair_issue_keeps_price`: with every new unit sold (`λ = 1`), `p* = V₀`, so a fair issue
  leaves the secondary price at `V₀`.
* `round_trip`: if the issue price is below `p*`, buying `u > 0` new units and valuing them at
  the post-issue secondary price gains `u (v(p) - p) > 0`, an arbitrage. `issue_dominated`: if
  it is above `p*`, buying new units leaves the buyer poorer than not buying.
* `fair_issue_then_trade`: Stage 884's fair sale with `λ = 1` moves no value
  (`fair_sale_neutral`), and secondary trades of the resulting shares at the post-issue firm
  value move none either. The whole sequence is value-neutral for every household.

Status: **PROVED** for the claims above.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_clearing_iff`: `clearing_iff` applied by name at `v = p = 2`, two households each
  with cash `1` and units `1`.
* `clearing_iff_NEGATIVE_dropping_hM`: same two households with units `1` but cash `0`, at
  `v = 2`, `p = 1`, dropping the named hypothesis `hM` (`0 < ∑ i, m i`) while keeping `hp`,
  `hm`, `hs`, `hS`; the zero profile clears (`below_unique`) while `p ≠ v`, so the
  equivalence fails.

## Not claimed

Risk-neutral households who agree on `v`. With that, trade happens only
because households are indifferent at `v`. Trade driven by risk sharing or by different beliefs,
frictions (Stage 710 covers spreads), and borrowing to buy units are not covered.
