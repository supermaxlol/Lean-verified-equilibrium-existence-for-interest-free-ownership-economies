# Stage 1408: Structural identification and calibration

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 19
(1407–1411), Stage 1408: identification of parameters,
estimation and calibration methodology. Landed base: reserve
cover iff capacity reaches largest claim, largest-payout
covering capacity unique (`ReserveChoice.covers_iff`,
`best_worst_case`, 829); units recover amount raised, NAV
payment pays exactly assets (`FinancingClaims.units_value`,
`nav_total`); money's price return and real wealth identity
(`EndogenousMoney.price_return`, `cons_id`) — grep-verified
in `formal/`. stage integrated in v2.32 only; integrated in v2.32, no repo
edits or commits. Neighbours 1407, 1409–1411 prose-cited
only, not imported. **No data in hand and none claimed**;
moments are supplied numbers under stated equations.

## Model

Two parameters + candidate pair, scale, observed/target
moments, tolerance, weight, prior value, sum/difference/
third moments, bounds, normalisation factor. Identification
= stated equations determine parameters uniquely as
arithmetic; calibration = candidate vs target through
residual/loss. No estimator, no sampling, no fitted values.

## Results

- `moment_mapping_and_residual`: moment = parameter · scale;
  calibration residual = candidate moment − observed moment,
  zero iff agree; extra candidate moves it by scale · extra.
- `single_parameter_identification`: scale ≠ 0 ⇒ same moment
  ⇒ same parameter (`mul_right_cancel₀`); recovery =
  observed/scale iff moment = observed; sign forms at
  positive scale.
- `two_parameter_identification`: sum/difference moments
  recover parameters as half-sum/half-difference; same sum +
  difference ⇒ equal pair by pair.
- `observational_equivalence_boundary`: rescaling product
  pair (factor·α, β/factor) leaves product moment unchanged;
  product alone does not separate the pair.
- `calibration_loss`: squared loss ≥ 0, zero iff residual
  zero, positive iff not; loss(−r) = loss(r); monotone at
  non-negative residuals.
- `weighted_moments_and_ordering`: weighted loss = weight ·
  squared loss; positive weight: zero iff loss zero, ordering
  preserved; weight 1 = loss, weight 0 = 0.
- `sensitivity_finite_difference`: moment change = scale ·
  parameter change; sign by scale sign; zero scale ⇒ no move.
- `target_and_tolerance_calibration`: target residual within
  tolerance iff in [−tol, tol]; outside iff below/above
  (`abs_le`/`lt_abs`).
- `parameter_bounds_and_moments`: parameter in [0,1],
  scale > 0 ⇒ moment in [0, scale]; moment > scale ⇒
  parameter > 1.
- `overidentification_consistency`: third-moment residual =
  third moment − (α + β); zero iff third = sum, and = sum
  moment when sum moment holds.
- `prior_deviation_and_candidate_distance`: prior deviation
  zero iff at prior; candidate−parameter moment = scale ·
  candidate distance.
- `candidate_pair_and_moments`: candidate sum/difference
  moment gaps = sums/differences of candidate distances;
  matching both moments ⇒ candidate pair = parameter pair.
- `joint_identification_conditions`: scale ≠ 0 + candidate
  and parameter moments at observed + sum/difference match +
  target in tolerance ⇒ candidate = parameter, recovery,
  band, zero calibration residual.
- `normalisation_and_scale`: normalised parameter at rescaled
  scale gives same moment; normalised · factor = parameter.
- `structural_identification_and_calibration` (headline):
  under non-zero-scale/matching/tolerance/positive-weight
  conditions — candidate = parameter, both recovered, loss
  zero at zero residual, target in tolerance, weighted
  ordering; plus product-equivalence and third-moment forms.

## NEGATIVE

- `product_equivalence_NEGATIVE`: pairs (2,6), (3,4) both
  product 12, neither parameter equal across pairs.
- `one_moment_two_parameters_NEGATIVE`: pairs (1,4), (2,3)
  both sum 5; difference moments −3 vs −1 separate them.
- `zero_scale_NEGATIVE`: scale 0: parameters 2/5 and 3/5
  both moment 0. Unmoving moment identifies nothing.
- `calibration_miss_NEGATIVE`: candidate moment 55 vs target
  40 ⇒ residual 15, outside tolerance 5 by 10, loss 225.

## Witness (concrete)

Parameters/candidates 2/5, 1/5; scale 100; moments 40;
residual/loss/weighted loss 0 (weight 2). Sum moment 3/5,
difference 1/5, recovered 2/5, 1/5. Target 40, tolerance 5,
target residual 0. Prior 1/2, deviation −1/10. Third moment
3/5, residual 0. Product 2/25. Bounds 0, 1. Normalisation
factor 2, normalised 1/5, moment at rescaled scale 40.
21 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Parameters, candidate pair | Candidate/parameter moments, distances |
| Scale, observed moment | Calibration residual, recovered parameter |
| Sum/difference moments | Recovered pair |
| Target moment, tolerance | Target residual, band position |
| Weight | Squared/weighted losses, ordering |
| Prior value | Prior deviation |
| Third moment | Third-moment residual |
| Bounds, normalisation factor | Bound moments, normalised parameter/moment |

No dataset supplied or claimed; supplied = objects an
identification/calibration argument would have to state.

## Built on / not claimed / honest gaps

Built on `ReserveChoice` (829), `FinancingClaims`,
`EndogenousMoney`, cited as proved there. Not claimed /
gaps: no data in hand; supplied numbers ≠ estimates or
calibrated values for any economy; uniqueness from stated
equations ≠ identification from real observations; zero loss
at supplied numbers ≠ successful calibration; prior deviation
≠ posterior; dataset/measurement (1409); observables behind
moments (1407); estimation with sampling variation/standard
errors/likelihood; identification in full landed model;
matched comparison at calibrated parameters (1410);
out-of-sample validation (1411); join to landed GE; no real
numbers.

CI risk: stage integrated, integrated in v2.32; no local Lean
toolchain claim — first full check is integration build +
axiom harvest. Main risks: `ReserveChoice.covers`/
`covers_iff`/`best_worst_case` implicit-binder transcription;
`mul_right_cancel₀`, `mul_self_eq_zero`/`mul_self_pos`,
`abs_le`/`lt_abs`, `mul_le_mul_of_neg_right` forms; calc
`ring` steps with `factor / factor` then `div_self` in
product/normalisation; `nlinarith` loss-monotonicity hint;
tuple indices in joint/headline/candidate-pair projections;
`norm_num` on `|residual|` NEGATIVE/witness conjuncts;
import weight of `ReserveChoice`; `noncomputable section`
placement.
Audit: 1042 lines, 35 declarations, 35 qualified
`#print axioms` in declaration order, fields one per line,
clean token audit (no sorry/admit, no lambda, no tool
mentions).

## Headline witness fix

- `headline_witness`: the concrete witness record satisfies every headline
  hypothesis. Each hypothesis is a stated conjunct.
  The last leg applies the headline theorem at that
  record. Evaluating a definition at numbers does not
  count as this witness.
- Label stays PARTIAL. OPEN gaps stay as stated above.
Composition OPEN: `cited_identification_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

## Backfill check (witness/NEGATIVE pair)

- Pair already present, no formal edit this round: `witness_concrete`
  plus `headline_witness`, which states all seven hypotheses of the
  headline's first leg (scale nonzero, candidate and stated parameters
  both matching the observed moment, sum/difference moments, target
  residual within tolerance, positive weight) as conjuncts at
  `witnessSystem` and applies
  `structural_identification_and_calibration` by name for the last
  leg. Four NEGATIVEs present: `product_equivalence_NEGATIVE`,
  `one_moment_two_parameters_NEGATIVE`, `zero_scale_NEGATIVE`,
  `calibration_miss_NEGATIVE`.
- Label stays PARTIAL, not upgraded. This is an empirical-facing
  stage: parameter/moment numbers are supplied concrete values, never
  proved identification or calibration on real data; the NEGATIVEs
  mark exactly where identification fails without the named
  conditions.
- Audit count corrected above to the current formal file
  (1042 lines, 35 declarations, 35 qualified `#print axioms`).
- Not compiled in this round: no local compile was run; compile/CI
  verdict remains with the integration build and axiom harvest.
