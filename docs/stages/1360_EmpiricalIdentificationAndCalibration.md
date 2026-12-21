# Stage 1360: Empirical identification and calibration

**Label: PARTIAL.** Module:
`EmpiricalIdentificationAndCalibration.lean` (namespace
`EmpiricalIdentificationAndCalibration`). Milestone 9 (robustness
and empirical), row 1360 of `CLOSURE_1317_1366_MAP.md`: base
drafts 1309/1313/1315; gap is real data; consistent ≠ confirmed
discipline retained.

## Nothing in hand, plainly

No series is confirmed in hand (Stage 1315 checklist: every
candidate series to-confirm, binding-status and separator data
missing), Stage 1316's bridge table stands at `untested` on all
three rows, and no target vector in this module is data — every
target is a supplied hypothetical. No dataset, estimate, standard
error, or country value is stated anywhere in the stage.

## Results

- `IdentificationFibre` / `mem_fibre_iff`: exact fibre of an
  observable map over a target; calibration to a target is
  selection from its fibre.
- `ApproxConsistent` (five coordinate fields, each on its own
  line) / `approxFibre`: tolerance version on the Stage 1309
  observables. `exact_fibre_subset_approx`: exact ⊆ approximate at
  any nonnegative tolerance. `approx_fibre_mono`: widening
  tolerance only widens the fibre — tolerance cannot manufacture
  identification.
- `calibration_bounds`: a valid economy approximately consistent
  at tolerance `ε` forces every target coordinate into
  `[-ε, 1 + ε]` (Stage 1309 `observable_ranges`).
  `approx_fibre_empty_outside_band`: land-share target above
  `1 + ε` ⇒ empty approximate fibre among valid economies; such a
  target rejects validity/measurement, no parameter repairs it.
- `chi_calibration_bounds`: share in `[sLo, sHi]` with positive
  land value and debt ⇒ `chi` in
  `[sLo * debt / landValue, sHi * debt / landValue]` — an
  interval whose width scales with the share interval, not a
  point.
- `ConsistentWith` / `ConfirmsRegime` /
  `consistent_not_confirmed`: consistency is fibre membership;
  confirmation would require every valid economy in the fibre to
  carry the regime. At the witness target
  `(1, 1/2, 3/4, 5/8, 1/4)` neither R0 nor R1 is confirmed, both
  having a valid economy in the fibre. A future `consistent`
  status may never be read as regime confirmation from this list.
- `regime_not_identified_from_observables` (NEGATIVE, headline,
  cited from Stage 1313): R0 low-audit and R1 binding-collateral
  economies, identical observable vector, regimes distinct, no
  estimator on the observable vector alone returns the right
  regime for both, more of the same data does not help.
  Separators break this fibre (`separators_differ`); whether
  separator series exist is to-confirm (Stage 1315).
- `nothing_in_hand_status`: Stage 1316 table cited — rows
  1310/1311/1312, all `untested`.
- `calibration_witness`: non-vacuity — pair valid, both in exact
  fibre and `ε = 1/10` approximate fibre over the witness target,
  separators `(1/10,0,0,0,0)` vs `(0,1/2,1,1,1/2)`, neither
  regime confirmed.

## Built on

Stage 1309 (`ObservableMap.ModelQuantities`, `ObservableVector`,
`observableMap`, `QuantitiesValid`, `observable_ranges`), Stage
1313 (`IdentificationLimits.Regime`, `RegimeEconomy`,
`RegimeValid`, `regimeObservables`, `r0Economy`, `r1Economy`,
`r0_valid`, `r1_valid`, `observables_pair`,
`regime_not_identified_from_observables`, `separators_differ`,
`more_of_same_data_no_help`, `identification_not_estimation`),
Stage 1316 (`BridgeCapstone.bridgeTable`, `PredictionRow`,
`Status`, `bridge_table_shape`), Stage 1315 checklist
(documentation only). All cited names grep-verified against the
1309/1313/1316 drafts; identification results cited, not
re-derived.

## Assumptions supplied vs derived

Supplied: the observable list (1309), both witness economies and
separator values (1313), every target and tolerance (hypothetical,
none measured), the share bounds in `chi_calibration_bounds`.
Derived: fibre/tolerance monotonicity, calibration band and
emptiness outside it, the `chi` interval, non-confirmation of
either regime at the witness target.

## Not claimed

That any target is observed; that any series exists or has
coverage; that the witness pair resembles any real economy; any
estimate, test, or sampling statement; that separators identify
the regime in general. The gap to calibration is real data plus
separator series, not more theorems on this observable list.

## Risks

Not compiled locally (no oleans for the import chain, which now
runs through BridgeCapstone); CI compiles the integrated library.
Fix-forward spots: `simp [hε]` closing the five exact-subset
goals after `rw [hobs]`; defeq type ascription converting
`observable_ranges` to `regimeObservables` form in
`calibration_bounds`; anonymous-constructor flattening in the
`obtain` patterns over the 12-component Stage 1313 bundle;
`simp [r1Economy] at h` closing the regime-mismatch fields;
`div_le_iff₀`/`le_div_iff₀` argument order in
`chi_calibration_bounds`; unused-variable lint on `I` in
declarations quantified over `Fin 2` only.

## Priority 1 and 3 audit

`calibration_bounds_witness` now applies `calibration_bounds` to the first witness economy. `outside_band_NEGATIVE` moves the same target outside the band. The same valid economy then leaves the approximate fibre. No data claim is added. The stage stays PARTIAL. Declaration count is 17, with 17 qualified `#print axioms` lines. The appended pair was not compiled in this backfill round; CI is the compiler verdict, and no simulation or data number is proved.
