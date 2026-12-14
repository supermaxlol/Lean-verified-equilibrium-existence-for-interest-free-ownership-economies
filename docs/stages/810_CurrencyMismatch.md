# Stage 810 — CurrencyMismatch (foreign-currency debt against domestic revenue)

Status: PROVED

File: [`formal/CurrencyMismatch.lean`](../../formal/CurrencyMismatch.lean) (6 theorems; imports `ShockIncidence`). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

Revenue `R s ≥ 0` is earned in domestic units. Debt is owed in foreign units, with face `Dx ≥ 0`. In state `s`, one
foreign unit costs `e s > 0` domestic units, so a rise in `e` is a depreciation. Servicing the debt costs `e s · Dx`
domestic units. An ownership claim pays the investor `α R s` domestic units.

## Proved

- **(i) `fx_default_iff`.** The enterprise defaults exactly when `R s < e s · Dx`.
- **(ii) `critical_rate`.** With `Dx > 0`, it defaults exactly when the exchange rate passes the critical level
  `R s / Dx`.
- **(iii) `depreciation_mono`, `depreciation_cost`.** A depreciation in every state enlarges the default set and raises
  the expected shortfall, although no physical output has changed.
- **(iv) `own_fx_free`.** The ownership obligation does not involve `e` and never exceeds revenue. No path of the
  exchange rate causes a default.
- **(v) `investor_fx_risk`.** The foreign investor's receipts in foreign units, `α R / e`, fall with depreciation.
  Under ownership the investor carries the currency risk. Under debt the enterprise carries it, or the public if the
  debt is guaranteed.

## Not claimed

- The exchange rate is exogenous. Its feedback from defaults is not modelled. Net foreign-exchange flows are treated in
  813–814.
