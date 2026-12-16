# Stage 844 — MoneyFX (money and nominal exchange rates)

Status: **PARTIAL**. Fiat worthlessness assumes the backward induction step. Price level, nominal exchange rate and neutrality are identities at supplied equations and real trade values. Money demand and price formation are not derived.

File: [`formal/MoneyFX.lean`](../../formal/MoneyFX.lean) (6 audited declarations; imports DynamicEconomy). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, standard axioms only, no sorryAx)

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
