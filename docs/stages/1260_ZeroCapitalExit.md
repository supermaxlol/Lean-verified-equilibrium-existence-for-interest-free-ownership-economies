# Stage 1260 — ZeroCapitalExit

**Label: PARTIAL.** Milestone 2 (who owns what). Draft, not yet
compiled; CI is the first compiler. Manifest, lakefile and
axiom-log entries follow CI confirmation.

## Objective

Workers starting at zero: stay at zero without a grant; any
positive grant or persistent floor gives a positive share and
positive capital holdings — proved in GE capital with clearing,
not only in share space. Fixed type `I`; zero is a holdings
value, not an entrant type. Population entry/exit named open.

## Declarations (11)

- `holdings` — share times aggregate capital.
- `zero_absorbing_no_grant` (NEGATIVE) — full pro rata keeps a
  zero share zero forever on the joined path; GE zero holding
  stays zero (1129/1130 cited).
- `positivity_preserved` — positive share persists under full
  pro rata.
- `grant_exit_shares` — one grant date (`γi > 0`, `lam < 1`)
  makes every share positive at the explicit floor, preserved
  thereafter.
- `grant_share_can_vanish` — positive ≠ bounded away from zero:
  against a uniquely most patient type the share tends to zero
  (1181 cited).
- `floor_exit_limit` (headline) — persistent floor: share ≥
  `(1-lam)*γi/card I/(1+γi)` from date one, does not tend to
  zero, Stage 1248 dividend income positive; saving nothing,
  exactly the floor (909 cited).
- `grant_exit_capital` — recipient holdings positive, aggregate
  holdings clear exactly at capital, others' aggregate =
  capital − recipient holdings (signed incidence, aggregate
  unchanged).
- `threshold_exit_partial_depreciation` — Stage 1180 threshold
  iterated from any date; hypothesis named, not derived from
  state (recorded in header).
- `below_threshold_stays_zero` — hand-to-mouth optimal path +
  trichotomy at `β*Rc = 1`, cited from 1180.
- `exit_not_insurance` (NEGATIVE) — Stage 1180 transported.
- `grant_dilutes_incumbents` — exact signed share movement
  `(1-lam)*γi*(1/card I − s j)/(1+γi)`; price dilution = grant
  value (1144 cited).
- `zero_exit_witness` — non-vacuity: `Fin 2`, `![0,1]`, weights
  `![1/2,5/6]`, `γi = 1/4`, `lam = 0` ⇒ worker share exactly
  `1/10`, holdings `1` at capital `10`; `lam = 1` ⇒ zero at
  every date.

## Corrections / deviations from design

- Grant form fixed as one date with `γi > 0 ∧ lam < 1` (equal-part
  floor); explicit transfer `g i` pre-issuance not separately
  modelled — positivity conclusion equivalence stated via floor.
- `floor_exit_limit` floor is the per-date floor form; design's
  `(1-L)*γmin/card/(1+γi)` eventual form is the same bound at
  constant parameters, stated exactly.
- Threshold derivation from state not attempted; hypothesis
  named per design fallback.
- 1259 ratio-identity lower bound replaced by
  `grant_share_can_vanish` (1181 concentration): the decay side
  stated as a limit, not a geometric bound.

## Risks for CI

- `Finset.sum_sdiff` argument shape in `grant_exit_capital`.
- Witness `norm_num` evaluation of matrix sums / saveStep.
- `field_simp; ring` in dilution identity.
- Unused-import lint (HandToMouth, EndogenousStationaryGE,
  OwnershipShareMap are provenance/interface imports).
- `patient_concentration` component indices `.2.1`.
