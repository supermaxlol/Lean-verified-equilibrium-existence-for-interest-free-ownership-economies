# Stage 1316: Bridge capstone

**Status: PARTIAL.** Assembly plus table. Milestone 10 closes:
Stages 1309–1314 stated the predictions with sign and region,
Stage 1315 (DOC) recorded the data series, and this stage puts
prediction, stage, sign, series, and status in one table with
the identification caveat attached. Release after 1316, M1
checklist form.

## The table

| Prediction | Stage | Sign | Data series (1315) | Status |
|---|---|---|---|---|
| P1 collateral: low-land operator investment against the pledgeability requirement | 1310 | negative in requirement; strict on binding region, flat off it, kink at boundary | operator investment/output split by land holding; loan collateral composition and required ratio; separator alongside | untested |
| P2 concentration: top ownership share against the lender–borrower return gap | 1311 | positive in return gap; strict for interior shares, flat at boundaries, capped by share floor | holder-level shareholding history; lender and borrower returns; interest payments as separator | untested |
| P3 revaluation: investment response to land revaluation | 1312 | positive where pledgeability binds; exactly zero where it does not | dated land values/revaluation events; borrowing and investment split by pre-revaluation binding status; collateral limits applied | untested |

Status is documentation state, not a theorem: on Stage 1315's
confirmations nothing is in hand and binding-status/separator
data are missing, so every row is `untested`. Series entries
name kinds of series required, marked to-confirm in 1315; no
series is asserted to exist or take any value. A status change
is a visible edit to `bridgeTable`, never a reinterpretation.

## Assembly

- `bridge_table_shape`: three rows, stages 1310/1311/1312,
  all statuses `untested`.
- `bridge_predictions`: each row restated as its stage's bundled
  statement (sign, region, observable), Stage 1314 sign regions
  beside the three legs plus the elasticity region, and the
  Stage 1313 caveat attached to the whole table — the observable
  vector alone does not identify the regime, so no row is
  testable without a separator series.
- `acceptance_tests_m10`: the three bundles applied at witness
  numbers (collateral land 2/sought 1/output 4; concentration
  equal shares, return 3/2; revaluation share 1/2, sought 1/2,
  output 2), identification pair, region witness legs.
- `bridge_witness`: table shape beside every stage's numeric
  witness — observables (1/2, 1/2, 3/4, 5/8, 1/4), investment
  1/2, 1, 1 across the kink, top shares 1/2, 4/7, 5/8 across
  the gap, binding response 1/4 and non-binding 0, identical
  cross-regime observable vectors, regions inside/boundary/
  outside. No row is vacuous; exhibiting the model side settles
  nothing on the data side.

## NEGATIVE

`boundaries_m10`: consistent is not confirmed. Null revaluation
response four ways (1312 `null_not_confirmation` whole); regime
not identified, more of the same data does not help, no estimator
on the observable list returns both regimes right (1313);
observable is not the parameter (1309); inside the elasticity
region a strict sign still needs binding or interior share
(1314 `strict_sign_needs_binding_NEGATIVE`). No
estimator, sampling theory, or country claim is proved anywhere
in the milestone; the Dhaka null is consistent with non-binding
pledgeability and equally with its rivals, and consistency
selects among none of them.

## Supplied vs derived

| Item | Supplied / derived | Source / status |
|---|---|---|
| Prediction bundles (1310–1312), sign regions (1314), identification caveat (1313), observable map (1309) | Supplied, cited | Stages 1309–1314, cited from source; every prediction, region and NEGATIVE is cited from its stage, not re-derived here |
| Data-series kinds and status confirmations (nothing in hand; binding-status and separator data missing) | Supplied documentation | Stage 1315 (DOC). Series entries name kinds required, marked to-confirm; no series is asserted to exist, have coverage, or take any value |
| `bridgeTable` rows and every `untested` status | Supplied documentation state, recorded here | Status is documentation state, not a theorem about data; a status change is a visible edit to `bridgeTable` |
| `bridge_table_shape` | Derived here | Three rows, stages 1310/1311/1312, all statuses `untested` |
| `bridge_predictions`, `acceptance_tests_m10`, `boundaries_m10` (NEGATIVE), `bridge_witness` | Derived here as assembly | Cited bundles, regions and caveat restated together and exhibited at the stages' witness numbers; assembling them proves nothing on the data side |
| Interface identifications the table sits on: Stage 1311 `lenderShare` with Stage 1297's successor step; Stage 1313 validity fields against Stage 1295 binding / Stage 1301 `auditBound`; Stage 1314 reduced forms against Stages 1295/1310–1312 | Remainder, unproved | Named remainders carried from those stages (the 1314 equivalence only under the `own = 0` restriction); this assembly does not close them, and no row's status moves because of it |
| Series existence, real parameters lying in any region, any status beyond `untested` | Not derived | Empirical/documentation matters outside "proved"; consistent is not confirmed |

## Built on / not claimed

Built on Stages 1309–1314 (cited from source) and
Stage 1315 for series/status columns. Elasticity and expenditure
share (1314) enter as region legs, not table rows: 1315 supplies
series only for P1–P3. Not claimed: any series exists, real
parameters lie in any region, any row's status beyond untested,
regime identification at any sample size, any estimate.

## Priority 1 and 3 fix

Boundary leg updated. `boundaries_m10` now cites the in-region strict-sign failures from Stage 1314. The gamma two leg is removed. The witness remains panel-form. Status remains PARTIAL.

## Backfill audit (routine, note only)

Label before and after: PARTIAL, matching the formal header.
Witness/NEGATIVE pair already present, so no formal addition:
`acceptance_tests_m10` applies the three prediction bundles by
name (`collateral_prediction`, `concentration_prediction`,
`revaluation_prediction`) at explicit witness numbers, beside
panel-form `bridge_witness`; NEGATIVE `boundaries_m10` drops,
in its final leg, the binding/interior-share hypothesis for a
strict sign inside the elasticity region. Caveat: `bridge_witness`
is panel-form and does not itself apply `bridge_predictions` by
name. Count: 8 declarations, each with a qualified
`#print axioms`. Not compiled in this backfill round; any CI
verdict is the parent's to record.
