# Stage 1259 — UnequalPatienceLimit

**Label: PARTIAL.** 19 declarations, `#print axioms` on each. Milestone 2 (who owns what). Module:
`formal/UnequalPatienceLimit.lean` (integrated; CI compiles the library).

## Objective

Unequal patience on the joined Stage 1257 share map: the limit
set by patience ranking and issuance rule, including the two
regimes the base does not cover in joined form — tied maximum
and CRRA weights.

## Results

- `patientSetOfW` / `patientSetOf`: maximal-patience types,
  identified with Stage 1228 `patientSet`
  (`patientSetOf_eq_patientSet`), nonempty.
- `ratio_step_joined`: share ratio to a positive holder shrinks
  by the weight ratio each date. Division form of Stage 903
  `ratio_identity`. Correction to the design note: Stage 903
  already exports the cross-multiplied identity; it is not
  proof-internal only.
- `sharePath_one_explicit`: no-grant path in closed form
  `w i ^ t * x0 i / ∑ k, w k ^ t * x0 k`.
- `limit_no_grant_unique_max`: full pro rata, unique maximiser —
  monotone concentration to one, others to zero (Stage 1181
  `patient_concentration` at joined weights), ratio attached.
- `limit_no_grant_tied_max` (new regime): tied argmax set `P`
  with positive initial mass — limit `x0 i / ∑ j ∈ P, x0 j` on
  `P`, zero off `P`, for arbitrary sub-maximal weights. Tie
  modules 919/940/941/993 were checked first: equal-on-a-set /
  zero-elsewhere weights or stationary tie splits, not this
  form, so this is not a demoted assembly.
- `limit_grant_interior`: constant issuance rate, constant rule
  `lam < 1` — unique interior stationary split, global
  convergence, patience order, explicit floor (Stages 885/992).
  Date-varying issuance rate or rule is named open, not assumed;
  the joined economy does not give constancy for free.
- `no_floor_no_interior` (NEGATIVE): full pro rata with unequal
  patience admits no interior stationary division (Stage 1181);
  above-average patience strictly gains. Interior limits need a
  grant floor, levy or floor instrument (Stages 1261, 1285).
- `crra_limit`: CRRA weights preserve ranking; concentration
  with ratio base `(par.βi j / par.βi i) ^ (1 / par.σ)`;
  curvature one recovers log weights.
- `joinedPath`, `joinedPath_simplex_pos`,
  `endogenous_rule_dichotomy`: dichotomy proved directly on the
  joined path at capped vote weights — eventually full pro rata
  concentrates; eventually bounded away from full pro rata with
  positive issuance floors every share and nobody vanishes. No
  cap non-binding hypothesis needed; Stage 1228 is the
  share-weighted form. Which regime the vote reaches is not
  claimed.
- `limit_not_identified_from_aggregates` (NEGATIVE): same
  patient mass and same aggregate patience, limits `2/3` against
  `1/3` at type `0`. Aggregates do not identify the limit
  (compare Stage 1131 `distribution_free`, Stage 1245 fibres).
- `unequal_patience_witness` (non-vacuity): unique maximum at
  patience `(1/2, 5/6)`, ratio `3/5` evaluated; tied maximum
  `(5/6, 5/6, 1/2)` from `(1/2, 1/4, 1/4)`, sub-maximal type
  vanishing (limit `(2/3, 1/3, 0)` with the NEGATIVE above);
  grant regime issuance `1/4`, rule `1/2`, floor `1/20`,
  patience order in the limit. All hypotheses of the three
  limit theorems verified at these instances.

## Built on

Stages 882 (`issue`, `equal_part_floor`), 885 (`jointPath`,
`stationary_exists`), 903 (`ratio_identity`), 904 (`floor_pos`),
909 (`saveStep`, `stepK`, `unconstrained_is_special`), 992
(`joint_converges`, `patience_order`), 1181 (`sharePath`,
`share_dynamics`, `patient_concentration`,
`stationary_distribution`, `no_interior_stationary_unequal`,
`aggPatience`), 1228 (`patientSet`,
`concentration_under_retaken_vote`), 1253 (`lamUsed`), 1257
(`weightsOf`, `weightsCRRA`, `shareSuccessor`,
`lamUsed_mem_Icc`, witness parameters). All citations
grep-verified against `formal/`; section-implicit citations
carry named arguments.

## Supplied / not claimed

Constitution and vote cap, agenda and payoff channels behind
`lamUsed`, identity assignment behind the cap, the issuance
rate path, and the `par.κ = par.βi` identification where
`StepWith` is meant. Not claimed: date-varying grant-regime
convergence; that the vote reaches either dichotomy regime;
levy/floor design (1261, 1285); concentration bounds (1262);
governance inside the loop (Milestone 3).

## Verification

Draft only. `#print axioms` on every declaration; no
sorry/admit. Manifest, lakefile and axiom-log entries follow CI
confirmation.

## Stricter audit fix

Witness already present: `unequal_patience_witness` applies
`limit_no_grant_unique_max`, `limit_no_grant_tied_max` and
`limit_grant_interior` by name at explicit instances. The
same-model NEGATIVE was missing and is added:
`hl1_necessary_same_witness` drops the single named
hypothesis `hl1 : lam < 1` at the grant witness model
(patience `(1 / 2, 5 / 6)`, issuance `1 / 4`, rule
non-negative); at full pro rata `lam = 1` no interior
stationary split exists, by `no_floor_no_interior`.
Qualified `#print axioms` added. Status remains PARTIAL;
date-varying grant-regime convergence remains OPEN.
