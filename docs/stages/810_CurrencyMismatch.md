# Stage 810 — CurrencyMismatch (foreign-currency debt against domestic revenue)

Status: PROVED

File: [`formal/CurrencyMismatch.lean`](../../formal/CurrencyMismatch.lean) (8 theorems; imports `ShockIncidence`). Status: **compiled** for the pre-backfill release version only (fresh build of the release in CI: 0 errors, 0 warnings, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx); the backfill declarations below were not compiled in this round and their axiom-audit output is not in evidence.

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

## Backfill

`currency_mismatch_witness` applies `critical_rate` by name at `Dx = 4`, revenue `6`, rate `2`, `own_fx_free` by name at share `1 / 2` of revenue `10`, and `investor_fx_risk` by name at rates `2` and `4`. `own_fx_free_without_alpha_le_one_NEGATIVE` drops the named hypothesis `hα1 : α ≤ 1` of `own_fx_free` in the same model (share `2`, revenue `10`). Qualified `#print axioms` lines for both are in the source; they were not compiled in this round and audit output is not in evidence. Label check: the formal header carries no explicit PROVED/PARTIAL label, so the note's Status: PROVED has no header label to align to — mismatch flagged, label retained for the proved headlines.
