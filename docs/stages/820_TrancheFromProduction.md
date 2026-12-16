# Stage 820 — TrancheFromProduction (the dividend, the seller's valuation and the tranche price from production)

Status: PROVED

File: [`formal/TrancheFromProduction.lean`](../../formal/TrancheFromProduction.lean) (7 theorems; imports TrancheContract). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 7 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

803 took the tranche dividend and the seller's valuation `v_s` as given. Here an enterprise chooses input `x` to
maximise `A x − x²/2 − c x` (`c < A`); the fund buys a tranche share `g ∈ (0, 1]` of the profit; the seller and the
fund value the dividend stream at patiences `δ_s` and `δ_f`.

## Proved

- **(i) `profit_max`.** The best input is `x* = A − c`, with profit `Π* = (A − c)²/2`; any other input earns
  `(x − x*)²/2` less.
- **(ii) `D_pos`.** The dividend `D = g Π*` is positive.
- **(iii) `seller_value`, `fund_value`.** `Σ δⁿ D = D/(1 − δ)` at each patience: `v_s` and `v_f`, derived.
- **(iv) `gains_iff`.** There are gains from trade (`v_s < v_f`) exactly when the fund is more patient than the seller.
- **(v) `nash_price`.** On the prices acceptable to both and safe for the reserve, `[v_s, min v_f cap]` with the 803 cap,
  the symmetric Nash price `P* = min ((v_s + v_f)/2) cap` maximises `(P − v_s)(v_f − P)`.
- **(vi) `tranche_from_production`.** All of the above from technology, tranche share and the two patiences.

## Not claimed

- Equal bargaining power; a riskless dividend (risk enters through 804 and 821).
- One fund patience `δ_f`; Stage 825 replaces it by the members' own patiences.
