# Stage 1313: Identification limits

**Label: PARTIAL, principal NEGATIVE.** Module:
`IdentificationLimits.lean` (namespace `IdentificationLimits`).

## Results

- `Regime` (R0 debt banned / R1 debt allowed) and `RegimeEconomy`:
  regime tag, Stage 1309 `ModelQuantities`, and the separator
  quantities the Stage 1309 observable list omits — audit rate,
  audit/verification expenditure, interest payments, contractual
  default events, collateral composition of loans, revaluation
  response. Fields each on their own line with their own type.
- `RegimeValid`: named validity fields. R0 pays no interest and
  has no contractual default events; R1's collateral constraint
  binds exactly (`debt = chi * landValue`).
- `binding_share_one`: binding collateral forces the
  land-collateral-share observable to `1` — visible in one
  coordinate, still not regime-identifying.
- `regime_not_identified_from_observables` (NEGATIVE, headline):
  explicit valid pair, R0 with audit rate `1/10` and R1 with
  binding collateral, identical observable vector
  `(1, 1/2, 3/4, 5/8, 1/4)`, each in the other's Stage 1245
  identified set, neither parameter-identified from the list.
- `separators_differ`: separating data computed for both —
  audit expenditure `1/10` vs `0`, interest payments `0` vs the
  Stage 1291 witness premium `1/2`, contractual default events
  `0` vs `1`, collateral composition `0` vs `1`, revaluation
  response `0` vs `1/2`; enriched observable separates the pair.
- `more_of_same_data_no_help` (NEGATIVE): every function of the
  observable vector agrees on the pair; replicated samples of
  any size are identical. Exact fibre, not sampling noise.
- `identification_not_estimation` (NEGATIVE): no estimator
  reading only the observable vector returns the correct regime
  for both economies.
- `identification_witness`: non-vacuity witness, all validity
  hypotheses discharged at numbers, observables and separators
  computed, identified-set membership both ways.

## Built on

Stage 1309 (`ObservableMap.ModelQuantities`, `ObservableVector`,
`observableMap`, `QuantitiesValid`, `topShare`, `le_topShare`,
`topShare_le`), Stage 1245
(`ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet`,
`ParameterIdentified`), Stage 1291
(`DebtContractPrimitive.premium`, `witnessContract`,
`debt_contract_witness`). All citations grep-verified against
`formal/`. The regime conditions of Stages 1295, 1301 and
1310–1312 (binding collateral, low audits, revaluation
response) still enter here as named validity/separator fields
and no name from those stages is cited in this module; tying
the fields to those stages is a named remainder below.

## Supplied vs derived

| Item | Supplied / derived | Source / status |
|---|---|---|
| The observable list (`ModelQuantities`, `ObservableVector`, `observableMap`) | Supplied, cited | Stage 1309 `ObservableMap` |
| Both economies' quantities and separator values (the explicit R0/R1 pair) | Supplied, constructed here | Values stated in `r0Quantities` / `r1Quantities` and the economy fields; not derived from equilibrium |
| Regime validity conditions in `RegimeValid` (R0 no interest / no contractual default events; R1 `debt = chi * landValue`) | Supplied named fields | Remainder: the fields are not tied to Stage 1295's binding condition or Stage 1301's derived `auditBound`; no name from 1295/1301/1310–1312 is cited,  |
| The `1/2` benchmark against which `1/10` counts as a low audit rate | Supplied benchmark | The derived audit bound is Stage 1301's; it is not used or reproduced here |
| `IdentifiedSet`, `ParameterIdentified`; `premium`, `witnessContract` | Supplied, cited | Stage 1245 (landed) and Stage 1291 `DebtContractPrimitive` |
| Observable equality, identified-set membership both ways, `regime_not_identified_from_observables`, `binding_share_one` | Derived here | Non-identification at the explicit valid pair, proved as stated |
| Separator differences (`separators_differ`), `more_of_same_data_no_help`, `identification_not_estimation`, witness values | Derived here | Separators break this fibre; no estimator on the observable list returns both regimes. That separators exist, are measurable, or identify the regime in general is not derived |

## Not claimed

That any real economy is either member of the pair; that
separator series exist or are measurable without error; that low
audits cause the R0 quantities; that the separators identify the
regime in general (proved only to break this fibre); any
estimate, test, or number about a real economy. The observable
default rate is a failure/default mass ratio in both regimes;
contractual default events exist only in R1 and are a separator.

## Risks

Backfill additions not compiled locally; CI is the integrated
library build and the verdict. Fix-forward spots: `simp only [r0Quantities, …]`
followed by `rw [topShare_r0]` matching in `observables_pair`;
anonymous-constructor
flattening in the nested validity proofs; `simp [r0Economy] at h`
closing the impossible-regime fields; structure-equality closing
in `separators_differ`; unused-import lint (all three imports
cited by qualified name).

## Backfill pair

`witness_binding_share_one_backfill` applies `binding_share_one`
by name at `r1Economy` (debt 2, `chi * landValue = 2`).
`negative_binding_share_one_without_hbind_backfill` uses the
same regime-economy form with debt 4 in place of 2, keeps
`hdebt`, drops only `hbind` (exact binding), and the
land-collateral share is not 1. The headline
`regime_not_identified_from_observables` NEGATIVE and
`identification_witness` remain as stated; label remains
PARTIAL, principal NEGATIVE, no claim upgraded.
