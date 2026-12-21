# Stage 1411: Out-of-sample economic validation

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 19
(1407–1411), Stage 1411, **Milestone 19 capstone**:
predictions and robustness tested against evidence not used
for calibration. Landed base: settlement reads reports
alone, enough yes reports accepted whatever happened
(`EvidenceInterface.reads_only_reports`,
`false_reports_settle`, 532); capital income in proportion
to ownership, total wealth = labour income + profit
(`OwnershipDistribution.capital_income_share`,
`total_wealth`, 250); par claims above assets leave a
holder short, NAV payment pays exactly assets, units at a
stated value recover the amount raised
(`FinancingClaims.par_trilemma`, `nav_total`,
`units_value`) — grep-verified in `formal/`. Separate
draft only; integrated in v2.32.
Neighbours 1407–1410 prose-cited only, not imported.
**No data in hand and none claimed**; counts, predictions
and actual values are supplied numbers at one stated
calibration/test split.

## Model

One stated split (calibration/test/overlap counts) +
tolerance. Predicted/actual/benchmark values for output,
investment, broad share, downside loss. Interval bounds +
hits + nominal coverage. Within-tolerance count. Squared
error totals (model/benchmark) + in-sample MSE.
Alternative-sample and worst-case errors. Predicted/actual
architecture gaps. No estimation, no sampling model, no
causal attribution of any error to a model feature. Zero
stated overlap is arithmetic on counts, not a proof real
record sets are disjoint or leak-free.

## Results

- `split_accounting`: unique = calibration + test −
  overlap; zero overlap ⇒ split adds up; test share =
  test/unique; overlap rate zero iff overlap zero
  (positive unique).
- `output_prediction_error`: error = actual − predicted,
  sign/zero forms; |error| ≤ tol iff band form; outside
  iff below −tol or above tol (`abs_le`/`lt_abs`).
- `benchmark_comparison`: benchmark error likewise;
  improvement = benchmark error − model error
  (= predicted − benchmark prediction); |model|/|bench|
  < 1 iff |model| < positive |bench| (`div_lt_one`).
- `investment_and_share_prediction`: investment/broad
  share errors, sign/zero forms; complement error
  reverses broad share error; benchmark investment split.
- `downside_loss_prediction`: loss error negative iff
  actual loss < predicted loss; benchmark loss split.
- `interval_coverage`: width = upper − lower; misses =
  test − hits; coverage = hits/test; residual zero iff
  coverage = nominal; coverage·test = hits.
- `tolerance_hit_rate`: rate = within/test; rate = 1 iff
  within = test (positive test); within ≤ test ⇒ rate
  ≤ 1 (`div_le_one`).
- `squared_error_accounting`: MSE = total/test, benchmark
  MSE likewise; difference = total difference/test
  (`sub_div`); MSE·test = total.
- `in_vs_out_sample_degradation`: degradation = out MSE
  − in MSE, positive iff out > in; ratio > 1 iff in <
  out at positive in (`one_lt_div`).
- `robustness_and_shift`: shift = alternative − test
  error; worst-case margin; worst case within tolerance
  + non-negative margin ⇒ test error within tolerance.
- `sign_and_gap_prediction`: gap error = actual gap −
  predicted gap; same strict signs ⇒ positive product,
  opposite ⇒ negative product; zero error ⇒ equality.
- `joint_out_of_sample_conditions`: zero overlap +
  nominal coverage + full tolerance hits ⇒ split adds
  up, residual zero, rate one, output error form.
- `scale_and_units_validation`: common scaling scales
  error, leaves predicted/actual ratio unchanged
  (`mul_div_mul_left`); MSE·test = total.
- `out_of_sample_economic_validation` (headline,
  Milestone 19 capstone): under zero overlap / nominal
  coverage / full hits — split adds up, coverage at
  nominal, rate one, output error + benchmark improvement
  forms, degradation form, gap error form.

## NEGATIVE

- `calibration_test_overlap_NEGATIVE`: same headline record,
  overlap 15 ⇒ zero-overlap hypothesis fails, unique 185,
  split-adds-up leg fails.
- `benchmark_beats_model_NEGATIVE`: same record, benchmark
  prediction 990 ⇒ model-error criterion fails, improvement
  −10, positive improvement leg fails.
- `interval_miss_and_coverage_shortfall_NEGATIVE`: same
  record, hits 40 ⇒ nominal-coverage hypothesis fails,
  coverage 1/2, zero residual leg fails.
- `in_sample_perfection_NEGATIVE`: in-sample MSE 0, out
  MSE 400 ⇒ degradation 400; ratio form has no positive
  in-sample denominator. Perfect calibration fit says
  nothing alone about held-out records.

## Witness (concrete)

Calibration 120, test 80, overlap 0, unique 200, test
share 2/5, tolerance 25. Output predicted 980, actual
1000, error 20; benchmark 940, error 60, improvement 40.
Investment 240/250, error 10. Broad share 3/5 vs 11/20,
error −1/20. Downside loss 70/60, error −10. Interval
950–1050, width 100, hits 72, misses 8, coverage 9/10 =
nominal. Within tolerance 68, rate 17/20. Squared total
32000, MSE 400; benchmark total 288000, MSE 3600.
In-sample MSE 100, degradation 300, ratio 4. Alternative
error 24, shift 4; worst case 30, margin 10. Predicted
gap 50, actual 40, gap error −10. 22 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Calibration/test/overlap counts | Unique records, test share, overlap rate |
| Tolerance | Error band position |
| Predicted/actual/benchmark values | Errors, benchmark improvement |
| Interval bounds, hits, nominal coverage | Width, misses, coverage rate/residual |
| Within-tolerance count | Within-tolerance rate |
| Squared totals, in-sample MSE | MSEs, degradation, ratio |
| Alternative/worst-case errors | Shift, worst-case margin |
| Predicted/actual gaps | Gap error, sign products |

No dataset supplied or claimed; supplied = counts,
predictions and actual values a validation would report.

## Built on / not claimed / honest gaps

Built on `EvidenceInterface` (532),
`OwnershipDistribution` (250), `FinancingClaims`, cited
as proved there. Not claimed / gaps: no data in hand;
supplied numbers ≠ predictions/outcomes of any real model
or economy; small stated error ≠ model predicts well;
zero stated overlap ≠ disjoint/leak-free real records
(feature construction, tuning, repeated testing not
modelled); nominal coverage at supplied counts ≠
calibrated uncertainty; beating stated benchmark ≠
superiority over conventional models; dataset (1409);
observables (1407); identification/calibration (1408);
matched comparison (1410); sampling variation/standard
errors/probability model; multiple splits, rolling
origins, regime change; causal attribution; join to
landed GE; no real numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain claim — first full check is integration build +
axiom harvest. Main risks: `EvidenceInterface` citations
with implicit `{A}`/`[Fintype A]`/`{W}`/`{w₁ w₂}` and
`@`-explicit instance arguments; `OwnershipDistribution`
citations with omitted `[Fintype H]` instance assumed as
transcribed from 1409; `div_eq_zero_iff`/`div_lt_one`/
`div_le_one`/`one_lt_div`/`sub_div`/`add_div`/`abs_le`/
`lt_abs`/`mul_div_mul_left` forms; `norm_num` on
`|outputError|` witness conjunct and ratio NEGATIVEs;
tuple indices in joint/headline projections; import
weight of `EvidenceInterface`. Audit: 1033 lines, 36
declarations, 36 qualified `#print axioms` in declaration
order, fields one per line, clean token audit (no
sorry/admit, no lambda, no tool mentions).

## Headline witness fix

- `headline_witness`: headlineWitnessRecord satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
- Changed: `in_sample_perfection_NEGATIVE` old arithmetic legs with a zero denominator ratio. New same record form. In-sample error is zero. Degradation is `400`. Zero degradation fails.
- Changed: headline witness record sets within tolerance count to `80`. It equals test count `80`.
- Changed: overlap, benchmark and coverage NEGATIVEs. Old arithmetic legs. New same headline record forms. One named criterion fails in each. The matching conclusion leg fails.
- Not compiled in this round: no local compile verdict; CI is the verdict.
Composition OPEN: `cited_validation_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.
