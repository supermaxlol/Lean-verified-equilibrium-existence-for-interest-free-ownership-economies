# Stage 1311: Comparative statics — concentration

**Label: PARTIAL.** The sign is proved as stated for the
two-holder return-weighted successor; the many-holder path and
rate formation are Stage 1297's content, not claimed here.

## What is proved

- `lenderShare a Rg g = a * (Rg + g) / (Rg + a * g)`: one-step
  return-weighted lender share, gap `g = Rd - Rg`. Weakly
  increasing in the gap (`lenderShare_mono_gap`), strictly for
  interior initial share (`lenderShare_strict_gap`), unchanged
  at gap zero (`lenderShare_zero_gap` — the gap, not the debt
  contract's existence, concentrates).
- `topShare_mono_gap`: with lender initially at least half, the
  Stage 1309 top-share observable of the successor vector
  equals the lender share and rises with the gap.
- `lenderSharePath_tendsto_one`: constant positive gap, lender
  share tends to one (limit leg). Zero gap: constant path.
- `floor_caps_static`: a maintained share floor caps the
  top-share observable at `1 - (card I - 1) * f` whatever the
  gap (Stage 1262 `floor_bounds_top` cited) — the static is
  truncated by the floor; positive floor and limit leg are
  incompatible regimes, stated not resolved.
- `observable_topShare_mono_gap`, `concentration_prediction`:
  sign, region and observable bundled for Stages 1314/1315.

## NEGATIVE

`concentration_not_debt_signature`: in R0 (pro-rata issuance,
no debt market) unequal patience alone drives the most patient
holder's share monotonically to one and the Herfindahl index
to one (Stage 1259 `limit_no_grant_unique_max`, Stage 1262
`herf_tendsto_one`, transported). A rising top share does not
identify debt as its cause; separators are Stage 1313's.

## Witness

Equal shares `a = 1/2`, `Rg = 3/2`, gaps `0, 1/2, 1` (debt
rates `3/2, 2, 5/2`): top shares `1/2, 4/7, 5/8`, strictly
rising; gap-`1/2` path tends to one; zero-gap path constant.
All headline hypotheses discharged with numbers
(`concentration_witness`).

## Built on

Stage 1309 observable map and top share; Stage 1262 floor
bound and Herfindahl limit; Stage 1259 unequal-patience limit.
Return-weighted successor form follows Stage 1282. Stage 1297
is the intended supplier of the share path: its draft is
complete and it integrates before this stage in stage order,
but no name from it is cited here. No compiled or verified
claim is made for this draft.

## Supplied vs derived

| Item | Supplied / derived | Source / status |
|---|---|---|
| Initial lender share `a`, productive return `Rg`, return gap `g = Rd - Rg` | Supplied parameters | The gap is supplied; no cleared-rate or rate-formation claim |
| `lenderShare` formula, `successorShares`, closed-form `lenderSharePath` | Defined here | Two-holder return-weighted successor form following Stage 1282, stated in prose there; not cited from Stage 1297 |
| Observable map and top share | Supplied, cited | Stage 1309 `ObservableMap` (draft) |
| Floor bound `floor_bounds_top`, Herfindahl limit `herf_tendsto_one`; unequal-patience limit `limit_no_grant_unique_max` | Supplied, cited | Stages 1262 and 1259 |
| `lenderShare_mono_gap`, `lenderShare_strict_gap`, `lenderShare_zero_gap`, `topShare_mono_gap`, `lenderSharePath_tendsto_one`, zero-gap constant path, `floor_caps_static`, `observable_topShare_mono_gap`, `concentration_prediction` | Derived here | Sign, strictness, limit leg, floor truncation and bundled statement proved as stated for the two-holder successor |
| `concentration_not_debt_signature` (NEGATIVE), witness values | Derived here | R0 unequal-patience concentration transported from Stages 1259/1262; numeric witness computed |
| Identification of `lenderShare` with Stage 1297's first-step successor (`transferStep` / `regimeSuccessor`) | Remainder, unproved | Stage 1297's draft is complete and integrates before this stage, but the identification is asserted nowhere in the Lean and no lemma proves it; the many-holder path and issuance feedback remain Stage 1297's content, not claimed here |

## Not claimed

That any observed concentration trend was caused by debt; that
the lender is the patient type in any real economy; any
many-holder or issuance-feedback static; any data statement.

## Composition update: Stage 1297 imported and used

Stage 1297 `OwnershipDynamicsRegimes` is now imported.
`lenderShare_eq_transferStep` proves that at two holders with
equal patience weights, the Stage 1297 `transferStep` lender
share at interest transfer `a * g / Rg` is exactly
`lenderShare a Rg g`. `lenderShare_strict_gap_of_transferStep`
derives the strict gap static there from Stage 1297
`lender_transferStep_strictMono`. Unequal patience, more than
two holders, the issuance step in `regimeSuccessor`, and
derivation of the interest transfer from a debt stock and rate
are not identified. Label remains PARTIAL.
