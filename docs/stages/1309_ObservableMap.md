# Stage 1309 — ObservableMap

Label: **PARTIAL** (definitions + identification legs). Module:
`formal/ObservableMap.lean` (draft at
`drafts/1309/ObservableMap.lean`). Milestone 10, calibration
bridge: this stage freezes the observable definitions before the
comparative statics of Stages 1310–1312. No dataset, estimator,
sampling theory, or country object enters; checking predictions
against data is empirical and stays outside "proved" (Stage 1099
boundary; Stage 1245 exact-fibre identification).

## Deviation from design imports

The design lists imports 1295, 1297, 1298. Those drafts are now
complete and integration proceeds in stage order, but this module
still does not import them and cites no name from them. Instead
`ModelQuantities` remains the supplied interface — pledgeability
`chi`, land value, debt, goods/compute investment, output, share
vector, default mass, state mass — and the identification lemma
mapping the economy quantities of Stages 1295/1297/1298 onto that
interface is still an open remainder: integration in order does
not by itself close it, and nothing here asserts that those
stages' quantities satisfy `QuantitiesValid` or that their landed
form matches the interface fields. This draft has not been
compiled; CI compiles the integrated library. Landed citations only: Stage
1245 (`IdentifiedSet`, `ParameterIdentified`), Stage 1262
(`floor_bounds_top`), `CaptureConcentration.herf` /
`herfindahl_le_one`, Stage 1172 (`theta_endogenous_share`,
`computeDemand`), all grep-verified in `formal/`.

## Declarations

- `ModelQuantities` — supplied input, each field own line/type.
- `ObservableVector` — land share of collateral
  `chi * landValue / debt`, investment rate
  `(invG + invC) / output`, top share, Herfindahl index, default
  rate `defaultMass / stateMass`. Dimensionless shares/rates
  only; levels, prices, splits deliberately absent.
- `MeasurementSpec` / `measurementSpec` — per observable, the
  kind of series that would measure it, unit, and time
  aggregation, as interface fields. Series kinds named, no data.
- `topShare`, `le_topShare`, `topShare_le` — largest share entry
  via `Finset.sup'`.
- `observableMap` — the map itself.
- `QuantitiesValid` — named validity hypotheses (positive
  denominators, pledgeable land value ≤ debt, investment ≤
  output, shares on simplex, default mass ≤ state mass).
- `observable_ranges` — under validity every observable lies in
  `[0, 1]`; Herfindahl leg cited from `herfindahl_le_one`.
- `concentration_observable_bounds` — share floor `f` bounds top
  share and index by `1 - (card I - 1) * f`, index at least
  `1 / card I`; Stage 1262 cited with named argument `(I := I)`.
- `observable_scale_invariant` — common rescaling of land
  value/debt, investment/output, masses leaves the vector
  unchanged: unit of account and economy size not identified.
- `fibrePoint₁`, `fibrePoint₂`, `topShare_fibre₁/₂` — explicit
  fibre pair.
- `observable_not_parameter` — NEGATIVE headline: distinct
  points (pledgeability `1/2` vs `1/4`, land `4` vs `8`,
  investment `1+1`/`4` vs `2+2`/`8`, shares `(3/4,1/4)` vs
  `(1/4,3/4)`, default `1/4` vs `2/8`) give the identical
  observable vector; second point in Stage 1245 identified set of
  the first; first not parameter-identified from this list.
- `share_rationalises` — NEGATIVE companion: Stage 1172
  transported; any interior observed share rationalised by taste
  equal to it; same share `1/2` at `(p,e) = (1,2)` and `(2,2)`
  with distinct quantities `1` vs `1/2`.
- `observable_witness` — non-vacuity: both fibre points valid,
  observable vector `(1/2, 1/2, 3/4, 5/8, 1/4)`, strictly inside
  `[0,1]`, both points in the identified set.

`#print axioms` qualified on every declaration, structure fields
each own line/type.

## Supplied vs derived

Status remains **PARTIAL** (definitions + identification legs):
the observable list is a supplied modelling choice, and the
interface to the economy stages is supplied, not derived, as the
table states.

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| `ModelQuantities` fields: pledgeability `chi`, land value, debt, goods/compute investment, output, share vector, default mass, state mass | Supplied (interface) | Supplied input structure; intended suppliers are Stages 1295 (collateral), 1297 (ownership dynamics) and 1298 (default), none of which this module imports or cites |
| Mapping/identification lemma from Stage 1295 operator quantities, Stage 1297 share paths and Stage 1298 default mass onto `ModelQuantities` | Remainder — supplied, not derived | No such lemma exists in this stage; the drafts being complete and integration proceeding in stage order does not close it. Named interface remainder and first follow-up join |
| Observable list (`ObservableVector`: land-collateral share, investment rate, top share, Herfindahl index, default rate) and `observableMap` ratios | Supplied (modelling choice), defined here | Dimensionless shares/rates only, levels/prices/splits deliberately absent; a richer list has smaller fibres (Stage 1313) |
| `MeasurementSpec` / `measurementSpec` series kinds, units, time aggregations | Supplied (interface) | Names of series kinds only; no series is shown to exist or to measure the model quantity without error, and no data enters |
| `QuantitiesValid` hypotheses: nonnegativity, positive denominators, pledgeable land value at most debt, investment at most output, shares on the simplex, default mass at most state mass | Supplied | Named hypotheses, not derived; supplying quantities that meet them is the economy stages' work (see the mapping remainder above). Discharged at the two fibre points in `observable_witness` |
| Every observable in `[0, 1]` under validity (`observable_ranges`); top-share bounds `le_topShare` / `topShare_le` | Derived | Proved here, with the Herfindahl upper-bound leg cited from `CaptureConcentration.herfindahl_le_one`, not re-derived |
| Share floor `f` with shares nonneg, summing to one, each at least `f` | Supplied | Hypotheses of `concentration_observable_bounds` |
| Top-share and Herfindahl bounds `1 - (card I - 1) * f`, index at least `1 / card I` | Derived (cited) | Stage 1262 `floor_bounds_top` at the observable level; cited, not re-derived |
| Common rescaling factor `t ≠ 0` | Supplied | Hypothesis of `observable_scale_invariant`; invariance of the observable vector under the rescaling is derived here |
| Fibre points `fibrePoint₁`, `fibrePoint₂` at their explicit numbers | Supplied (exhibit) | Chosen distinct points; identical observable vector, identified-set membership and non-identification are derived in `observable_not_parameter` using Stage 1245 `IdentifiedSet` / `ParameterIdentified`, cited not re-derived |
| Interior share `s` and positive price/income `p`, `e` in `share_rationalises` | Supplied | Hypotheses as stated; rationalisation by taste equal to the share is derived here by transport of Stage 1172 `theta_endogenous_share` / `computeDemand`, cited not re-derived |
| Existence/accuracy of named series, regime identification from this list, prediction signs (1310–1312), parameter regions (1314), data checklist (1315) | Remainder | Not derived here; Stage 1313 proves this list does not identify the regime |

## Not claimed

That any named series exists or measures the model quantity
without error; that this observable list identifies the regime
(Stage 1313 proves the opposite); any prediction sign (Stages
1310–1312), parameter region (1314), or data checklist (1315,
documentation). Any number about a real economy.

## Backfill audit (routine, additions only)

The thematic witness/NEGATIVE pair was already present
(`observable_witness`, `observable_not_parameter`,
`share_rationalises`), but no witness applying
`observable_ranges` by name together with a same-model
NEGATIVE dropping one named validity hypothesis was explicit.
Added, additions only, no weakening and no label upgrade
(still PARTIAL): `observable_ranges_witness_1309` applies
`observable_ranges` by name at `fibrePoint₁` using the
validity discharged in `observable_witness`;
`negative_drop_pledgeable_le_debt_1309` drops the named
hypothesis `pledgeable_le_debt` by raising `chi` to `2` on
the same fibre model (debt `4`; land-collateral share is
`2`, outside `[0, 1]`). Each carries a qualified
`#print axioms`. Not compiled locally; CI is the verdict.
