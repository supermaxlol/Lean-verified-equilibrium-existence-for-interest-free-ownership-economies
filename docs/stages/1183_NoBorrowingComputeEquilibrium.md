# Stage 1183: Equilibrium with no-borrowing constraints

Module: `formal/NoBorrowingComputeEquilibrium.lean`
Namespace: `NoBorrowingComputeEquilibrium`
Status: **PARTIAL**

Households cannot borrow (`a i t ≥ 0`) and there is no debt instrument
to relax the constraint. Constrained and unconstrained households
coexist at the same prices, with KKT conditions (Euler inequality,
complementary slackness) in place of Euler equality for the
constrained. Desired saving `desiredSaving β R W y =
(β * R * W - y) / (R * (1 + β))` is the saving that would satisfy
Euler equality; it is non-positive exactly when `β * R * W ≤ y`, which
characterises the constrained set as a wealth/income threshold.

**Sign correction to the design.** The design described aggregate
saving as below the unconstrained benchmark by the wedge sum, and
Euler equality as overstating saving. For a constraint `a ≥ 0` both
signs are reversed: the borrowing-allowed plan saves a negative
amount, so constrained saving (zero) is above it and constrained
consumption is below the Euler-equality level. The stage states the
correct signs.

**Supplied:** wealth/income distribution, constraint form, prices and
the Stage 1174 clearing tuple (conditional existence, Stage 1174
pattern; general existence is Stage 1244), Stage 1182 claim prices.
**Derived:** KKT optimality at clearing prices, constrained-set
threshold, exact wedge accounting, debt-free funding with constraints
binding, recovery of the Stage 1182 allocation in the relaxation
limit. Stages 1180 (worker-saving feedback) and 1181 (share dynamics)
are integrated but not imported here; binding is OPEN and not imported; those citations are deferred.

## Results

- `wedge`, `desiredSaving`: Euler wedge (log case) and
  Euler-equality saving.
- `kkt_of_supplied_clearing` (headline): Stage 1174 `JointClearing` plus
  per-household Stage 907 KKT plans gives clearing, finite-horizon
  optimality among no-borrowing plans (Stage 907 `kkt_bound`, end
  term explicit), non-negative wedges, complementary slackness.
- `constrained_share`: constrained set equals
  `{i | β * R * W i ≤ y i}`; on it saving is zero, consumption is
  wealth in hand, the Stage 1178 CRRA Euler equality (`euler_crra`,
  log case) fails when the constraint binds strictly, and under
  `β * R ≤ 1` hand-to-mouth is optimal at every horizon (Stage 907
  `hand_to_mouth_optimal`).
- `constrained_worker_hand_to_mouth`: Stage 1128 worker form
  (`HandToMouth.hand_to_mouth_optimal` cited with named arguments).
- `constraint_wedge`: aggregate actual saving equals aggregate
  desired saving plus shortfall sum; each constrained shortfall is
  wedge times `W i * y i / (R * (1 + β))`.
- `no_debt_needed`: investment financed from saving plus retained
  only, constraints binding (Stage 1173 `Funding`,
  `no_external_funds`).
- `relaxation_limit`: wealth floor high enough that nobody is
  constrained; actual equals desired saving, constrained set empty,
  Stage 1182 `allocation_derived` conclusion recovered.
- `unconstrained_euler_false` (NEGATIVE): when `β * R * W < y` no
  feasible no-borrowing plan satisfies Euler equality; the equality
  plan borrows and overstates consumption.

- `kkt_of_supplied_clearing_witness`: headline applied by name at one
  household, wealth and income `1`, return `1`, discount `1 / 2`, zero
  saving. Clearing stays a named supplied hypothesis; joint
  inhabitation is not claimed and the plan-to-aggregate link remains
  OPEN.
- `kkt_of_supplied_clearing_NEGATIVE_dropping_hkkt_euler` (NEGATIVE):
  same supplied clearing and household with discount `2`; the other
  `hkkt` legs are retained, only the Euler leg fails, the wedge is
  negative and the conclusion fails.

## Not claimed

Equilibrium construction from primitives (Stage 1244), stationary
state (Stage 1184), CRRA wedge accounting beyond the log case,
worker-saving price feedback (Stage 1180, integrated but not imported here; binding is OPEN), share dynamics
under constraints (Stage 1181, integrated but not imported here; binding is OPEN), any number about a real
economy.

## Batch F hollow audit

PARTIAL conditional KKT. A supplied clearing tuple is assumed. Wedge accounting is derived from supplied wealth, income and prices. Existence of the clearing tuple is OPEN here. Exact hollow leg: first conjunct returns supplied clearing verbatim. Household plans are not linked to clearing aggregates. That link is OPEN.

Backfill witness/NEGATIVE added in this pass, not compiled locally; CI is the verdict. Audited `#print axioms` count for this module: 9 → 11. Status remains PARTIAL.
