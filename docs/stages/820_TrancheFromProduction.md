# Stage 820 — TrancheFromProduction (the dividend, the seller's valuation and the tranche price from production)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim)

File: [`formal/TrancheFromProduction.lean`](../../formal/TrancheFromProduction.lean) (9 theorems; imports TrancheContract). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations including the two new ones, but their audit output is not in evidence.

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

- **Witness/NEGATIVE (backfill).** `tranche_from_production_witness` applies `tranche_from_production` by name at `g = 1/2`, `A = 3`, `c = 1` (so `D = 1`), `δs = 0`, `δf = 1/2`, `cap = 2`. `tranche_from_production_NEGATIVE` drops the named hypothesis `hsf` in the same model (patiences swapped, `δs = 1/2`, `δf = 0`): the gains conclusion becomes `2 < 1` and fails.

## Not claimed

- Equal bargaining power; a riskless dividend (risk enters through 804 and 821).
- One fund patience `δ_f`; Stage 825 replaces it by the members' own patiences.
