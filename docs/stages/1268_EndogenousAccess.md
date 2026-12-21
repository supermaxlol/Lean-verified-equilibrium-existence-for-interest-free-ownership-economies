# Stage 1268 — EndogenousAccess

**Label: PARTIAL** (menu, agenda, regime values, shares and discount
supplied; successor, absorption and incidence derived). 24 declarations
(7 definitions, 4 equation lemmas, 8 theorems, 5 witness definitions),
`#print axioms` on each. Not compiled at drafting; CI compiles the integrated library. Imports `VotingRulesOnMenu` (1265),
`ComputeParticipationAccessGovernance` (1233) and
`GovernanceFeedbackAndAmendment` (1253), all landed in `formal/`.

## Deviation from design

The design imports Stage 1266 `AmendmentBackwardInduction`, which has
not landed (grep-verified absent from `formal/` and `drafts/`). The
access-margin continuation recursion is therefore defined here
(`accessValue`, recursion on remaining dates, supplied discount,
`β = 1` allowed on a finite horizon; `accessPath` steps against
continuation values with decreasing remaining horizon). When 1266
lands, its value function and this one must be identified, not left as
rivals. Shares are a fixed interface `x : I → ℝ`, not a path;
Milestone 2's share map generates the path in Stage 1270.

## What binds voting

Stage 1233 `AdmitsVote w r S` is decisiveness at supplied weights;
exclusion from `auth` does not itself zero a weight there. The
successor's weights are defined explicitly as `gatedWeights r x`
(share weight inside `auth`, zero outside), so closure binds voting by
construction of the successor, stated rather than read into Stage 1233.
Excluded holders keep shares and cash-flow (1233
`exclusion_without_expropriation`, cited boundary); they lose the
reopening vote.

## What is proved

- `access_successor_preference_based`: adoption iff agenda regime
  in-menu and a coalition decisive at gated weights/regime quota
  strictly prefers its continuation payoff; status quo otherwise and
  on indifference (non-negative quota/shares) — tie rule as theorem.
- `preference_blind_superseded`: where an `AdmitsVote` coalition exists
  but no decisive coalition strictly prefers the agenda regime, Stage
  1253 `ruleSuccessor` adopts it and this successor keeps the status
  quo. The preference-blind form is a correction target, explicitly not
  recovered as a special case.
- `closed_no_reopening`: regime closed to complement of incumbent set
  `S` (`ClosedRegime`: `auth ⊆ S`, `subscribers ⊆ S`), no incumbent
  strictly preferring the agenda proposal ⇒ successor keeps it. Any
  decisive coalition must meet `S` (gated weight outside `auth` is
  zero), contradiction.
- NEGATIVE `access_closure_absorbing` (principal): incumbent condition
  at every remaining horizon ⇒ access path stays at the closed regime
  every date. Closure is self-enforcing.
- `closure_incidence`: both regimes absorbing ⇒ holder's continuation
  payoff difference = per-date regime-value difference ×
  `∑ j ∈ range (k+1), β^j`. Who pays, through the channel.
- NEGATIVE `openness_not_self_enforcing`: in-menu agenda proposal
  strictly preferred by a decisive coalition ⇒ open regime not
  `AccessUnbeaten` and replaced next step. Openness needs safeguards
  (1269) or an agenda that never proposes closure (agenda power named).
- `access_regressions`: `AdmitsVote` = decisiveness at regime quota;
  Stage 1233 `access_control_is_control` transported verbatim;
  subscription rationing leg of Stage 1253 `access_gates_activity`
  transported (excluded allocation zero, unrestricted positive).

## Non-vacuity witness

`endogenous_access_witness`: Fin 3, shares `(2/5, 2/5, 1/5)` on the
simplex, incumbents `{0,1}` decisive at majority from the open regime
(auth = univ), closed regime auth/subscribers `{0,1}`, agenda always
proposes closure, regime values incumbents 2 closed vs 1 open,
excluded 0 vs 1, `β = 1`, horizon 2. Computed: closure adopted against
0 and 1 remaining dates; continuation values at 1 remaining date
incumbent 3 open vs 4 closed, excluded 1 vs 0; path from open closes
at step 1, no reopening at step 2; open not unbeaten; closed path
absorbing at every date via `access_closure_absorbing` at verified
hypotheses.

## Supplied vs derived

Supplied: menu incl. access regimes, agenda (`menu.agendaAccess`),
regime values (regime-indexed companion of 1253's constitution-indexed
`accessValue`, flagged extension), shares, discount. Derived:
successor, continuation values, path, absorption, incidence.

## Not claimed

That a decisive coalition forms, closure is aggregate-welfare-reducing,
safeguards work (1269), auth-gating describes any real system, agenda
legitimacy, or anything about a real economy. Manifest/lakefile/
axiom-log entries follow CI confirmation.

## Composition update: Stage 1266 imported and used

The deviation section above is superseded in part. Stage 1266
`AmendmentBackwardInduction` is now imported.
`access_successor_is_backward_induction_component` proves the
access component of Stage 1266 `govSuccessor` equals
`accessSuccessor` under named identification hypotheses: rule
weights at current shares equal auth-gated weights, rule quota
equals regime quota, and Stage 1266 continuation payoff at the
fixed constitution equals the payoff function tested here.
`backward_induction_access_path` applies Stage 1266
`backward_induction_exists`. Identification of `accessValue`
with Stage 1266 `govValue` is OPEN: `accessValue` counts current
regime value at zero remaining dates and recurses at fixed
shares, while `govValue` is zero at zero remaining dates, is
dated, moves constitution and access together, and pays the
Stage 1253 constitution channel. Label remains PARTIAL.

## Backfill NEGATIVE

The witness was already present: `endogenous_access_witness`
applies `access_closure_absorbing` by name on the witness model.
Added `closed_no_reopening_hq_drop_NEGATIVE`, same menu, regime
values and shares, at a regime closed to `{0, 1}` as the witness
closed regime (`hclosed`, `hx` and `hinc` still hold), dropping
only the named hypothesis `hq : 0 ≤ r.quota` at quota `-1`: the
empty coalition is decisive at the gated weights and the
successor adopts the agenda regime instead of keeping the closed
regime. Corrected count: 27 declarations (12 definitions, 15
theorems), superseding the 24 recorded above, which predates the
Stage 1266 composition theorems. Status remains PARTIAL; no
label upgrade. Not compiled in this round; CI is the verdict.
