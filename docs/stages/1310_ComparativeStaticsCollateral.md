# Stage 1310: Comparative statics — collateral

**Label: PARTIAL** (sign proved as stated; one operator, one
date, output and amount sought held fixed).

## What is proved

- `investment_antitone_requirement`: R1 investment weakly
  decreases as the collateral requirement `req = 1 - χ` rises,
  at non-negative land value. Stage 1295
  `investment_r1_mono_chi` cited, not re-derived.
- `binding_formula`: on the binding region
  (`own + χ * land ≤ sought`) investment is exactly
  `own + χ * land`.
- `flat_above_kink`: above the kink investment is exactly the
  amount sought (Stage 1295
  `investment_r1_eq_sought_of_bound` cited).
- `kink_located`: the bound covers the amount sought exactly
  at shares at or above `kinkChi = (sought - own) / land`.
  Kink stated, not smoothed.
- `strict_on_binding`: strictly inside the binding region at
  positive land, investment strictly increases in `χ`.
- `flat_off_binding`: loosening past coverage does nothing.
- `zero_land_flat`: zero-land investment is constant in the
  requirement.
- `observable_rate_antitone`: the Stage 1309 investment-rate
  observable (compute investment = operator R1 investment,
  output fixed) is antitone in the requirement.
- `collateral_prediction`: sign + region + observable bundled,
  the form Stages 1314/1315 consume.

## Correction to the roadmap wording

The roadmap says investment of zero-land (and low-land)
operators decreases in the pledgeability requirement. At
exactly zero land the bound is zero at every share, so
investment is flat, not strictly decreasing (`zero_land_flat`).
The strict decrease holds for low-but-positive land on the
binding region; the weak decrease holds everywhere. Stated in
the module header, not hidden.

## NEGATIVE

`static_not_identification`: R1 investment at shares
`1/4, 1/2, 3/4` (own 0, land 1, sought 1) equals
leakage-adjusted R0 investment at audit rates
`1/16, 1/8, 3/16`, price 1, fine 4 — all below the deterrence
bound `a ≥ 1/4`, false reports pay (Stage 1143
`underaudit_profits` cited). Same signed pattern, two regimes;
sign alone does not identify. Anticipates Stage 1313. The
leakage scaling `subscribed * min 1 (a * F / price)` is a
stated reduced form for this exhibit, not Stage 1301's audit
model; 1301 owns the derived version.

## Witness

Own funds 0, sought 1. Land 2: kink at `χ = 1/2`, investment
at `χ = 1/4, 1/2, 3/4` is `1/2, 1, 1` (strict below kink,
flat above); requirement form `req = 3/4, 1/2, 1/4` same
values. Land 1: `1/4, 1/2, 3/4`, strict throughout. Land 0:
0 at every share. Investment-rate observable at output 4,
land 2, `req = 3/4` is `1/8`. All hypotheses numeric.

## Built on

Stage 1295 `CollateralConstraint`, Stage 1309
`ObservableMap`, Stage 1143
`AdversarialComputeEvidence.underaudit_profits` (landed,
grep-verified; named arguments `price`, `a`, `F` supplied).
Imports beyond the design's {1309, 1295}: 1143, for the
NEGATIVE citation only.

## Supplied vs derived

| Item | Supplied / derived | Source / status |
|---|---|---|
| Own funds, land value, amount sought, pledgeability share `χ` (requirement `req = 1 - χ`), output | Supplied parameters | Hypotheses of each statement; output and amount sought held fixed, one operator, one date |
| `investmentR1At`, `investment_r1_mono_chi`, `investment_r1_eq_sought_of_bound` | Supplied, cited | Stage 1295 `CollateralConstraint`; `investmentAtRequirement` is defined via `investmentR1At`, not restated |
| `ModelQuantities`, `observableMap`; the `quantitiesAt` field values (debt 1, `invG` 0, shares `![1]`, default mass 0, state mass 1, `invC` set to the R1 investment) | Supplied interface, constructed here | Stage 1309 `ObservableMap`. Remainder: no mapping lemma from operator quantities onto `ModelQuantities` beyond the `invC` assignment is proved here; that interface identification is inherited from Stage 1309 and remains open |
| Leakage scaling in `r0AuditedInvestment` (`subscribed * min 1 (a * F / price)`); `underaudit_profits` | Supplied reduced form for the NEGATIVE exhibit; cited result | The scaling is a stated reduced form, not Stage 1301's audit model (1301 owns the derived version); deterrence bound cited from Stage 1143 (landed) |
| `investment_antitone_requirement`, `binding_formula`, `flat_above_kink`, `kink_located`, `strict_on_binding`, `flat_off_binding`, `zero_land_flat` | Derived here | Sign, binding formula, kink location and flat legs proved as stated |
| `observable_rate_antitone`, `collateral_prediction` | Derived here | Observable-level sign and the bundled sign/region/observable statement |
| `static_not_identification` (NEGATIVE), witness values | Derived here | Same signed pattern in R0 at low audit rates; numeric witness computed |

## Not claimed

Aggregation across operators, endogenous land values, response
of the amount sought, that any real economy is on the binding
region, or any real-economy number. Parameter regions are
Stage 1314; data matching is Stage 1315 (documentation).
Checking against data stays outside "proved".

## Risks

Backfill additions not compiled locally; CI compiles the
integrated library and is the verdict. Fix-forward spots: `show` defeq through
`observableMap`/`quantitiesAt` structure projections in
`observable_rate_antitone` and the witness `norm_num`;
`div_le_div_right` name/form; `div_le_iff₀` in `kink_located`;
unused-import lint (all three imports cited by qualified name).

## Backfill pair

`witness_strict_on_binding_backfill` applies
`strict_on_binding` by name at own funds 0, land 1, sought 1,
shares `1/4 < 1/2`. `negative_strict_on_binding_without_hland_backfill`
keeps `hχ`, `hbind` and `hpos` at the same numbers with land 0,
drops only `hland` (`0 < land`), and investment does not
strictly rise. The existing `static_not_identification`
NEGATIVE and `collateral_statics_witness` remain as stated;
label remains PARTIAL, no claim upgraded.
