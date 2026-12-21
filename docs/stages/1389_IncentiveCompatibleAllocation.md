# Stage 1389: Incentive-compatible allocation

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 15
(1387–1391), Stage 1389: allocation mechanisms that account
for private information and strategic behaviour. Landed
base: general Clarke-pivot efficiency, dominant-strategy
truth and ex-post individual rationality, plus zero payments
destroying truth with ≥2 agents/outcomes
(`StrategyProofAllocationVCG.clarke_project_allocation_dsic_and_ir`,
`QuasilinearCore.not_isDSIC_zero_of_maximizesWelfare`,
Stage 864); weighted-median vote strategy-proofness
(`MedianStrategyProof.rmed_strategyproof`, Stage 755);
profit sharing not selecting on risk among equal-mean types
(`Screening.ps_no_selection`, Stage 314) — all cited whole
in `cited_mechanism_legs_beside_headline`. Neighbours 1387, 1388, 1390,
1391 and 1383/1384 prose-cited only, not imported.
stage integrated in v2.32 only; integrated in v2.32.

## Model

`AllocationProblem`: true values v, w (private), reports
x, y, audit probability q, audit penalty, reserve need.
One indivisible unit of productive capital, quasilinear
utilities, tie to applicant one. Allocation: higher report
wins. Clarke payment: winner pays loser's report, loser
pays 0. Plus a general two-agent revelation lemma over
arbitrary type/message/outcome spaces.

## Results

- `revelation_principle_restricted`: dominant strategies in
  an indirect mechanism induce a direct mechanism where
  truthful type reporting is dominant for both, outcomes
  identical, participation inherited. Direct mechanisms
  lose no implementable outcome in this class.
- `allocation_exhaustion_and_exclusivity`: shares
  non-negative, sum to 1, product 0, one share equals 1 at
  every report profile.
- `threshold_and_own_report_independence`: one wins iff
  y ≤ x, two wins iff x < y; winner's payment is the
  opponent's report, independent of own report conditional
  on winning. Payment prices the externality, not the claim.
- `truthful_efficiency`: truthful welfare = max(v, w),
  unit to a highest-value applicant.
- `dsic_clarke`: truth is dominant for both, every opponent
  report, every deviation, no sign restrictions.
- `individual_rationality_and_rent`: truthful utilities
  ≥ 0, loser 0, total truthful utility (information rent)
  = max − min exactly.
- `budget_surplus_and_balance`: surplus = min(x, y);
  payments ≥ 0 at non-negative reports; utilities + surplus
  = welfare at every profile; reserve funded iff
  reserve ≤ min(x, y).
- `audit_deterrence`: expected penalty deters iff penalty
  ≥ gain/q; threshold attained exactly. Verification
  substitutes for payments only at/above the threshold.
- `incentive_compatible_allocation` (headline): efficiency
  + dominant truth + IR + rent identity + surplus identity
  + reserve funding, on the problem's own fields.

## NEGATIVE

- `zero_payment_manipulation_NEGATIVE`: efficient rule,
  no payments — lower-value applicant overstating past the
  opponent takes the unit, gains their whole value; truth
  is not dominant. The payment is load-bearing.
- `first_price_shading_NEGATIVE`: winner pays own report —
  truth yields 0, shading to midpoint yields (v−w)/2 > 0.
- `collusion_NEGATIVE`: DSIC is not coalition-proof. Joint
  zero reports: joint utility v vs truthful v−w, gain w,
  surplus falls w → 0. Individual IC ≠ group stability
  (hands to Stage 1390).
- `capped_report_NEGATIVE`: both report the cap ⇒ tie rule
  allocates to one regardless of values; if w > v welfare
  short by exactly w−v, surplus stuck at cap. Caps pool
  types the mechanism needed to separate.
- `exact_balance_NEGATIVE`: positive reports ⇒ Clarke
  surplus strictly positive, exact balance fails; deleting
  payments to force balance is the manipulable zero-payment
  rule. Efficiency + truth leaves a surplus to assign,
  rebate own-report-independently, or hold as reserve.

## Witness (concrete)

v=90, w=60, truthful reports, q=1/4, penalty 240, reserve
need 50. Allocation 1/0, payments 60/0, utilities 30/0,
welfare 90, surplus 60 (reserve funded, 10 spare), rent 30,
deterring penalty for gain 60 exactly 240 = penalty field,
collusive joint utility 90 vs 30, first-price truth 0 /
shade-to-75 utility 15, zero-payment overstatement to 91
utility 60 vs truthful 0. 25 conjuncts.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| True values v, w; reports x, y | Efficiency, DSIC, IR, rent = gap |
| Audit probability/penalty, reserve need | Deterrence threshold gain/q, reserve funding iff ≤ min report |
| One unit, two applicants, quasilinearity, tie rule | Exhaustion/exclusivity, surplus = min report |
| Type/message spaces, utilities, dominant strategies (revelation lemma) | Direct mechanism truth-dominant, same outcomes |
| Landed Clarke/median/screening legs | Cited whole, not re-derived |

## Built on / not claimed / honest gaps

Built on `StrategyProofAllocationVCG` (864),
`MedianStrategyProof` (755), `Screening` (314), cited as
proved there. Not claimed / gaps: Clarke not optimal, fair
or preferable in general; efficiency is total value at
supplied values, not risk-averse or distribution-weighted
welfare; DSIC is individual only (collusion NEGATIVE);
surplus assigned to no one — institutional question left
open; audit assumes stated detection probability and
collectible penalty; many applicants/units inside this
object (landed 864 is general, its budget/rent/collusion
analysis not carried here); divisible capital, diminishing
returns; Bayesian IC under type distributions; wealth caps
on payments; coalition stability beyond two agents (1390);
screening technology behind q (1383); hidden effort after
allocation (1384); repeated allocation/reputation; join to
landed GE; no real-economy numbers.

CI risk: stage integrated, integrated in v2.32; integration build
+ axiom harvest are first full compiler check with landed
imports. A local Mathlib-only stripped-copy check (landed
imports have no local oleans for these modules, cited
theorem removed for that check only) timed out at 540s in
Mathlib loading with no verdict and no errors emitted — no
compile claim for the module as written. Main risks: cited
restatements matching sources exactly (especially the
`let`-bound Clarke statement and `RetentionVote.rmed`
qualification); `simp`/`linarith` case splits in
DSIC/IR/budget; `field_simp` in `audit_deterrence`;
`norm_num` witness (25 conjuncts).
Audit: 737 lines, 34 declarations, 34 qualified
`#print axioms`, fields one per line, clean token audit.

Fix note. `headline_witness` applies `incentive_compatible_allocation` at the witness problem. `headline_NEGATIVE` drops truthful reports. Status stays PARTIAL. OPEN: collusion and multi unit demand.
Composition OPEN: `cited_mechanism_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

## Backfill audit (1385–1389 round)

Witness + NEGATIVE pair already present in formal, so no Lean
change and no separate `Witness1389` module: `headline_witness`
applies `incentive_compatible_allocation` by name at
`witnessProblem`. Flag: the headline takes no hypothesis
beyond the problem itself, so `headline_NEGATIVE` drops
truthful reports in the conclusion on the same model (swapped
reports 60/90 against values 90/60), where welfare no longer
reaches `max valueOne valueTwo`. That is the load-bearing
named condition, recorded here rather than relabelled.
`witness_concrete` has 25 conjuncts. Count checked against
formal: 737 lines, 34 declarations, 34 qualified
`#print axioms` lines, names matching in order (stale audit
count 689/32/32 corrected above). Label remains PARTIAL in
formal and note (collusion/multi-unit demand and the
cited-legs composition OPEN, as above); not upgraded. Not
compiled in this round — note-only alignment; CI is the
verdict.
