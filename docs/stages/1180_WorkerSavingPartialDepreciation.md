# Stage 1180: Worker saving under partial depreciation

Module: `formal/WorkerSavingPartialDepreciation.lean`
Namespace: `WorkerSavingPartialDepreciation`
Status: **PARTIAL**. Worker saving amount is a free real in the feedback headline. Finance identities are conditional. Optimal worker saving feedback is not derived.

Stage 1124 derived the worker's saving rule for supplied wage and return
paths and never fed the saving back; Stage 1128 showed hand-to-mouth is
optimal when the wage grows at least at `β * R`. This stage closes the
1124 gap: the wage is Stage 1167's `wageC` read off the state path, the
return is Stage 1177's `grossReturn` (`1 - δ + rentC`) read off the same
path, and worker saving is a named part of the saving term in Stage
1173's funding identity, so it moves next date's goods capital and
therefore next date's wage. No wage path is supplied.

**Supplied:** `A α γ δ β`, labour and compute paths `L C`, initial worker
wealth/shares, operator budgets. **Derived:** wage path, return path,
worker policy, accumulation threshold, saving feedback.

## Results

- `wagePath`, `retPath`: wage at date `t` is `wageC` at the date-`t`
  state; `retPath (t + 1)` is `grossReturn` at the date-`t` state,
  matching the `R (t + 1)` indexing of Stages 1124/1128.
- `worker_policy`: no-borrowing KKT form: a plan satisfying the
  constrained Euler inequality with equality wherever saving is positive
  is optimal (`ConstrainedEuler.kkt_optimal`); consumption grows at
  least at `β * R` everywhere, exactly at `β * R` where the worker
  saves.
- `saving_feedback` (headline): aggregate saving split as owner saving
  plus worker saving enters Stage 1173's `funding_identity`; goods plus
  compute investment equals owner saving plus worker saving plus
  retained operator cash, `K (t + 1) = (1 - δ) * K t` plus the goods
  investment so funded (equivalently surviving capital plus total saving
  and retained cash less the compute bill), the wage bill is the labour
  share `(1 - α - γ) * Y` (Stage 1167 `factor_shares`), and next date's
  wage is `wageC` at next date's capital.
- `accumulation_threshold`: at a constant state, `Rc > 1`, a worker
  holding only the wage carries a positive amount iff `1 < β * Rc`,
  nothing iff `β * Rc = 1`, and would borrow iff `β * Rc < 1` (Stage
  1124 `constant_saves_iff`); Stage 1128's hand-to-mouth condition is
  exactly `β * Rc ≤ 1` (`constant_case`).
- `hand_to_mouth_optimal_path`: if `β * retPath (t + 1) * wagePath t ≤
  wagePath (t + 1)` at every date, consuming the wage is optimal among
  no-borrowing plans (Stage 1128 `hand_to_mouth_optimal`, wage and
  return now state-derived).
- `worker_share_positive`: above the threshold, `(1 - β) * H t < β *
  w t`, the optimal rule carries a positive amount, next date's wealth
  exceeds next date's wage, and the carried share of next date's capital
  is positive: accumulation in one date. Contrast Stage 1130
  `worker_owns_nothing` (no saving margin) and Stage A2
  `no_wage_only_type` (issuance excludes the wage-only type): three
  distinct mechanisms, here the worker buys in by saving.
- `stationary_worker_state`: constant wage, `β * R ≤ 1`: stationary
  state explicit (wealth `wc`, consumption `wc`, saving nothing), no
  feasible plan beats it on any finite horizon
  (`ConstrainedEuler.constant_grant_hand_to_mouth`); at `β * R = 1` the
  unconstrained rule also carries exactly nothing. Binding to Stage
  1184's stationary state is left to that stage, per the design's
  forward-reference interface.
- `ownership_not_insurance` (NEGATIVE): hand-to-mouth consumption is the
  wage, so it moves one-for-one when the wage moves; below the threshold
  the unconstrained optimum consumes `(1 - β) * (w + H) > w` financed by
  debt the economy does not supply (Stage 1124 `borrowing_needed`), and
  constrained consumption falls short by the signed gap `(1 - β) * H -
  β * w > 0`. Stochastic form is Stage 1193.

- `saving_feedback_witness`: headline applied by name at one operator,
  owner saving `3`, worker saving `2`, goods investment `2`, compute
  investment `6`, constant capital `4`, depreciation `1 / 2`.
- `saving_feedback_NEGATIVE_dropping_hfin` (NEGATIVE): same model with
  owner saving `4`; every other headline hypothesis is retained and
  only `hfin` fails, and the funding conclusion fails.

## Not claimed

Labour and compute paths supplied (Stages 1179, 1174: 1179 had not
integrated when this was written, so the wage is read directly from Stage
1167's `wageC` rather than through a Stage 1179 wage path). The KKT
policy is at a constant return `R`; the dated return enters through
`hand_to_mouth_optimal_path` and the threshold. Initial worker wealth
and shares supplied; the distribution is Stages 1181–1182. Above the
threshold worker wealth grows, so no finite stationary worker state is
claimed there; the stationary state proved is the hand-to-mouth one.

## Verification

Integrated in v2.31, compiled in the library: no oleans for `WorkerSaving`, `HandToMouth`,
`ConstrainedEuler`, `PartialDepreciationHouseholdSaving`,
`FirmComputeInvestmentFunding` or `ComputeAugmentedProduction` in the
local build tree, and a stub-compile against the exact cited signatures
was abandoned under local CPU contention, so CI compiles the integrated library.
Cited names and signatures were verified by reading the source modules;
named arguments are supplied explicitly on citations with
section-implicit parameters (`constant_saves_iff`, `constant_case`,
`hand_to_mouth_optimal`, `borrowing_needed`, `funding_identity`).
Manifest, lakefile and axiom-log entries follow CI confirmation.

Backfill witness/NEGATIVE added in this pass, not compiled locally; CI is the verdict. Audited `#print axioms` count for this module: 9 → 11. Status remains PARTIAL.
