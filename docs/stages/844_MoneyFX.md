# Stage 844 — MoneyFX (money and nominal exchange rates)

Status: **PARTIAL**. Fiat worthlessness assumes the backward induction step. Price level, nominal exchange rate and neutrality are identities at supplied equations and real trade values. Money demand and price formation are not derived.

File: [`formal/MoneyFX.lean`](../../formal/MoneyFX.lean) (8 audited declarations; imports DynamicEconomy). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Proved

- **`no_hold`, `fiat_worthless`**: unbacked money has no value in a finite horizon. By backward induction its price
  is zero at every date.
- **`price_level`**: under cash in advance, the nominal price level is `P = M/V`. It is unique given the real value
  `V` of trades at the equilibrium prices of 839/840.
- **`nominal_fx`**: by the law of one price, the nominal exchange rate is `e = P_H/P_F = (M_H/M_F)(V_F/V_H)`. It is
  unique.
- **`neutral`**: scaling a money stock scales the price level and the exchange rate by the same factor. No real
  quantity changes.

## Not claimed

- A positive value of unbacked money in an infinite horizon.
- Why trades must be paid in money: the cash-in-advance constraint is supplied.
- Interest on money: there is none.

## Witness and NEGATIVE (backfill)

The formal file carried no witness/NEGATIVE pair and there is no separate `Witness844` module, so an in-file pair was added. `fiat_worthless_witness` applies `fiat_worthless` by name at the identically zero price path with `T = 2`. `fiat_worthless_NEGATIVE` takes the constant price path `q = 1` with the same `T = 2`, dropping the single named hypothesis `hT` (`q (T + 1) = 0`, while `hq` holds and `hstep` holds vacuously); the conclusion is then false already at `t = 0`. The PARTIAL label above matches the formal header and is unchanged.
