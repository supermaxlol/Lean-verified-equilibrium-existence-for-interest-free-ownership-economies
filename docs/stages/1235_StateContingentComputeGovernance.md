# Stage 1235: StateContingentComputeGovernance — rules chosen before the state is known

**Status: PARTIAL.** The contingent constitution is a typed,
amendable, priced object with proved validity, nonanticipation,
value comparison and declaration costs. The state space, state
prices, declaration process and objective are supplied; truth of
the declared state is not claimed; there is no general
contingent-rule equilibrium — who proposes the contingent menu,
and whether the ex ante vote selects the statewise-optimal rule,
are supplied, not modelled. Integrated in v2.31, compiled in the library; CI is the
integrated library build.

## What is proved

Stages 1227–1234 endogenised rule-setting across dates, but the
Stage 1230 constitution is one tuple in every circumstance. This
stage makes it a function of the state, chosen ex ante: the join
of Stage 427 state-dependent governance (`closed_interface`,
`closed_nonanticipating`) with Stage 1197/1222 state-contingent
pricing. Quota, cap, audit budget, attestation quorum and the
issuance low rule become functions of a demand/technology state
of the Stage 1187/1188 kind.

- `ContingentConstitution` / `contingentLam` / `datedRule`: new
  definitions, fields each on their own line with their own type.
  `rule : S → Constitution`, `declaredBy : S → Finset ι` (the
  declaring coalition typed over the holders — state declaration
  is an evidence act), `version`. `datedRule c σ t` is the
  realised constitution under a declared-state path.
- `contingent_rule_validity`: ex ante amendment state by state
  (Stage 1230 `Amends` with the realised constitution as target,
  entrenched) holds exactly when the amending coalition is
  decisive at the base amendment quota, at any delay; realised
  rule and version accounted at every date; the dated rule is
  nonanticipating — agreement of declared states up to `t` gives
  agreement of realised constitutions up to `t` — with Stage 427
  `closed_nonanticipating` carried in its own quantified form; a
  blocking minority at the amendment quota vetoes the ex ante
  amendment by its complement (Stage 1230 `entrenchment_binds`).
- `value_of_contingency`: at a supplied objective `u`, a
  statewise-optimal contingent constitution weakly dominates
  every constant constitution at non-negative state prices
  (Stage 1197 `priceOf`), strictly when the optimal rule differs
  from the constant at a positive-price state. The contingent
  payoff is a claim: priced by portfolio cost when spanned
  (`span_characterisation`), and equal to the Stage 1222
  `rightPrice` of a full-share right on it. Under incompleteness
  the value is an interval, not a point: perturbations pricing
  every traded claim at zero leave traded prices unchanged, and
  the exhibited untraded low-state payoff prices at `1 / 2`
  versus `1 / 4` (`state_prices_not_unique_incomplete`).
- `emergency_powers_form`: contingent relaxation is
  decisive-coalition arithmetic per state — decisive at the
  bad-state quota but not the good-state quota exactly when
  coalition weight lies in the band between the two quota
  thresholds; blocking characterised at the bad-state quota
  (Stage 1229 `blocking_characterisation`); cap relaxation opens
  a non-empty cap band; a bad state declared at every date never
  sunsets — the realised constitution is the bad-state
  constitution at every date, beneficiary in the declaring
  coalition named; a sunset restores the good-state constitution
  from the sunset date; priced phase-in precedent Stage 835
  `phase_in` (`k * (L1 - L0) ≤ T`).
- `state_declaration_is_evidence`: declaring the state inherits
  the Wave 8 gate costs per state — attestation floor at every
  attester count (Stage 1221 `attestation_floor`), bribery bound
  `k * (reward + slash)` for a declaring quorum with its converse
  (Stage 1221 `bribery_bound`), exact audit deterrence threshold
  with scalable cheating below it (Stage 1220
  `deterrence_budget_exact`, `short_budget_someone_cheats`). A
  declaring coalition not decisive at the amendment quota is
  blocked by its complement.
- `contingent_capture_avoidance`: contingency selects the regime
  per declared state — grant rule in every state realises the
  grant rule at every date; pro rata in the declared state
  realises pro rata whenever that state is declared. Inside each
  regime the dynamics are Stage 1228's, carried exact:
  `grant_floor_protects_rule` (vote is the grant rule at every
  date, capture never occurs, under its spread/threshold/region
  conditions) and `eventual_rule_capture` (crossing one half
  makes the vote pro rata forever, share tending to one).
  Contingency chooses which regime the declared state invokes;
  it does not change the dynamics inside either — a weapon both
  ways.
- `constant_regression`: constant contingent constitution
  recovers the Stage 1230 constitution at every state and date
  with its amendment form; one-state space is constant; a
  spanned contingent payoff has a point value, unchanged by
  every state-price perturbation pricing traded claims at zero.
- `contingency_not_commitment` (NEGATIVE): exhibited contingent
  constitution, validly amended ex ante by the weight-`3 / 5`
  holder alone at amendment quota `1 / 2`, bad-state rule
  declared by that same holder lowering the quota to `1 / 2`:
  the holder decides alone in the bad state and the minority
  cannot block, while at the good-state quota `2 / 3` the holder
  cannot decide and the minority blocks. Contingency without
  entrenchment of the declaration process is discretion with
  extra steps.
- `unspanned_governance_risk` (NEGATIVE): governance payoff
  differing across states of equal aggregate output is outside
  the span of linear claims, signed residual exactly the
  shortfall (Stage 1197 `unspanned_wage_risk` form), exhibited
  price the `1 / 2` versus `1 / 4` interval: contingent rules
  allocate uninsurable political risk to named holders.

## Assumptions and supplied objects

State space `S` abstract finite with supplied state prices (the
Stage 1197 form — the Stage 427 canonical state type does not
compose with the Stage 1230 constitution type, so
nonanticipation is proved directly for the dated rule and the
Stage 427 form carried as its own leg; flagged per the design).
Supplied: contingent rule menu, declaration process and
declaring coalitions, objective `u`, ballot, weights, attestation
and audit parameters. Derived: validity/versioning,
nonanticipation, value comparison and interval, emergency
arithmetic, declaration gate costs, capture conditions in
contingent form.

## Imports

`ComputeConstitutionalAmendments` (1230; through it 1229, 1228,
1220, 1221, 835), `StateContingentComputeClaims` (1197),
`ContingentComputePaymentRights` (1222),
`RepeatedComputeIssuanceVoting` (1227 `lamAt` form),
`VotingPower` (1081), `UncertainRun` (427). Section-implicit
citations supplied by name (`S`/`J` for 1197, `ι` for 1220/1230,
`I` for 1228, `A`/`Ω` for 1221, `H`/`J`/`S`/`N` for 427).

## Limits

PARTIAL: no contingent-rule equilibrium; agenda/menu power
supplied; declared-state truth priced, not proved; solvency
quantifiers (pathwise/expected/law, Stage 1192) not restated —
the value comparison is at state prices and the three
quantifiers remain distinct; identity uniqueness behind the
declaring coalition not claimed. Manifest/lakefile/axiom-log
entries follow CI confirmation at the wave boundary.

## Backfill witness/NEGATIVE (not compiled)

Added `witness_constant_regression_backfill`, applying
`constant_regression` by name at a concrete constant contingent
constitution over `Fin 2` states, and
`negative_constant_regression_without_hconst_backfill`, the same
two-state model with the low rule differing across states, dropping
the single named hypothesis `hconst` so the constant-regression
conclusion fails. Additions only, no weakening and no label
upgrade: status remains PARTIAL. Corrected declaration count: 13
(11 before this backfill). Not compiled locally; CI is the
verdict.
