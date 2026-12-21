# Stage 1269 — ConstitutionalSafeguards

**Label: PARTIAL** (safeguards, menu, agenda, shares, regime values and
discount supplied; floor preservation, closure exclusion, the unanimity
condition and the appeal/separation join derived). 20 declarations
(3 definitions, 1 structure, 9 theorems, 7 witness definitions),
`#print axioms` on each. Not compiled at drafting — the import chain's
oleans are not built locally, so CI compiles the integrated library. Imports
`EndogenousAccess` (1268), `ComputeGovernanceAppeals` (1234),
`SeparationOfComputePowers` (1236), `ComputeConstitutionalAmendments`
(1230), `AmendmentCycles` (1267), plus `VotingRulesOnMenu` (1265) for
the `Unbeaten`/`Beats` names in statements; all landed in `formal/`
(grep-verified).

## Design form chosen

- `Safeguards I`: `entryFloor`, `appealThreshold`, `amendFloor`,
  `powers`, `separated` — each field own line/type, separation carried
  as a field proof.
- `Safeguarded sg x c r`: floor authorised, floor holders have
  `Standing` at the threshold, `amendFloor ≤ c.amendQuota`. Shares `x`
  are an interface, as in 1268.
- `safeguardedMenu menu sg`: constitutions filtered to
  `amendFloor ≤ amendQuota`, regimes filtered to
  `entryFloor ⊆ auth`; agenda and channels unchanged. The safeguard
  works by removing closure from the reachable set — stated plainly in
  the module, not dressed as emergence. Nonemptiness is a hypothesis
  where used, witnessed.

## What is proved

- `safeguardedMenu_mem`: membership is exactly membership plus the
  safeguard condition, both margins.
- `safeguarded_successor_preserves_floor`: the 1268 access path on the
  safeguarded menu stays in-menu and keeps `entryFloor ⊆ auth` at
  every date (induction on the successor dichotomy).
- `closure_not_sustainable_under_floor`: a `ClosedRegime` excluding a
  floor holder is not in the safeguarded menu — 1268's absorbing
  closure is unreachable there.
- `floor_weight_intact`: floor holders' gated weight is their full
  share in safeguarded regimes; singleton decisiveness transports at
  non-negative shares/quota. Weight intactness is proved, decisiveness
  is not manufactured.
- `safeguard_amendment_needs_unanimity`: at an amendment-quota floor
  satisfying 1267's stabilising condition
  (`∀ i, ¬ Decisive x amendFloor (univ \ {i})`), any coalition
  decisive at a safeguarded constitution's amendment quota is the
  whole electorate.
- `safeguards_stable_choice`: nonempty safeguarded constitution menu
  has an unbeaten element at the floor supermajority rule (1267
  `supermajority_stable_choice` transported; status-quo-bias price
  named).
- `appeal_overturns_exclusion`: `CanAppeal` gates (standing, bond,
  window) for a floor-holder appellant, geometric residual-error form
  and antitonicity in rounds (1234 `appeal_error_governance`), appeal
  holder outside evidence and distinct from payment/audit, no
  single-actor capture, no unilateral entrenched amendment (1236
  `separated_assignment_consequences_and_gate_legs`). Scope stated in-module: landed
  content is error decay plus capture bounds, not a proved overturn by
  any arbiter.
- NEGATIVE `safeguards_amendable`: any coalition decisive at the
  amendment quota lowers that quota to any value by entrenched
  amendment, version incrementing (1230 `entrenchment_not_protection`
  transported); bribery cost is the exact leg-cost sum and at least
  each leg at non-negative costs. Neither free nor self-entrenching.
- `safeguards_regressions`: 1234 `appeal_theatre` and 1267
  quota-one paralysis transported — threshold/bond exclusion and
  paralysis are the degenerate ends.

## Non-vacuity witness

`Fin 4`, equal shares `1/4` (fourth holder so evidence `{3}` is
nonempty while payment `0`, audit `1`, appeal `2` are pairwise
distinct and outside it; on `Fin 3` separation forces empty evidence).
Entry floor `{2}`, appeal threshold `1/4` met exactly, amendment-quota
floor `3/4` satisfying the stabilising condition (three-holder
coalitions weigh exactly `3/4`; strict decisiveness fails).
Safeguarded menu nonempty, closed regime `{0,1}` filtered out, agenda
proposes closure and the successor keeps the open regime, floor
authorised at every path date, amendment needs unanimity. All computed
in `constitutional_safeguards_witness`.

## Supplied vs derived

Supplied: safeguards (floor, threshold, quota floor, powers), menu,
agenda, shares, regime values, discount, appeal bond/window/liquid
wealth, error process. Derived: menu restriction effect, floor
preservation, closure exclusion, weight intactness, unanimity
condition, stable choice, appeal/separation join, amendability bound.

## Not claimed

Safeguards self-entrenching below the stabilising quota (NEGATIVE
proves the opposite); appeal rights overturning real decisions;
legitimacy of any floor or agenda; anything about a real economy.

## Risks for CI

- `decide` for the witness `Separated` field after unfolding.
- Filter membership simp forms in `safeguardedMenu_mem`
  (`open scoped Classical` for the real-inequality predicate;
  `safeguardedMenu` marked noncomputable).
- `Finset.sum_sdiff` named-argument shape and the weight computation
  in the witness stabilising leg.
- Anonymous-constructor flattening in witness bundles; defeq
  projections (`witnessOpen.auth = univ`, `witnessShares i = 1/4`).
- Component indices into `Separated`, `separated_assignment_consequences_and_gate_legs`
  and `appeal_error_governance` conjunctions — checked against source.
- Unused-import lint if any import resolves only transitively (all six
  used by qualified name).

## Stricter audit fix

`safeguards_amendable_witness` instantiates the NEGATIVE.
It uses the witness safeguarded menu.
The whole electorate lowers the quota to zero.
Zero is below the safeguard floor.
The amended constitution leaves the safeguarded menu.
Status remains PARTIAL.

## Backfill NEGATIVE

The witness was already present:
`constitutional_safeguards_witness` applies
`safeguard_amendment_needs_unanimity` by name on the witness
model. Added
`safeguard_amendment_needs_unanimity_hc_drop_NEGATIVE`, same
safeguards and equal shares (`hx` and `hstab` still hold at the
floor `3 / 4`), dropping only the named hypothesis
`hc : sg.amendFloor ≤ c.amendQuota` at amendment quota `1 / 2`:
the three-holder coalition `{0, 1, 2}` is decisive there and is
not the whole electorate, so unanimity fails. Corrected count:
22 declarations (10 definitions including the structure, 12
theorems), superseding the 20 recorded above, which predates
`safeguards_amendable_witness`. Status remains PARTIAL; no label
upgrade. Not compiled in this round; CI is the verdict.
