# Stage 1230: ComputeConstitutionalAmendments — the constitution as a state

**Status: PARTIAL.** The constitution is a versioned state amended by
decisive coalitions at dated weights, with entrenchment, delay and
priced amendment incidence. Agenda-setting and strategic proposal
are supplied, not modelled; there is no amendment equilibrium, and
the target-function form of an amendment makes "changes only field
X" a hypothesis per theorem rather than a type. Priority order and
access rule are supplied predicates, typed in Stage 1233 if
needed. Integrated in v2.31, compiled in the library; CI compiles the integrated library.

## What is proved

Stages 1227/1228 retook the issuance vote and showed where unequal
patience drives it; the rest of the rule tuple (quota, vote cap,
audit budget, attestation quorum/window) was still supplied. This
stage makes that tuple a state — `Constitution` with fields `lo`
(1227 ballot), `quota`, `amendQuota`, `voteCap` (1231 parameter),
`auditBudget` (1220), `attestK`/`attestWindow` (1221), `version` —
amended by `Amends`: decisiveness at `amendQuota` if the amendment
is entrenched, at `quota` otherwise. This is
`ContractLifecycle.amend` (both-party consent, version + 1)
generalised, consent predicate replaced by `Decisive`.

- `Constitution` / `Amendment` / `Amends` / `applyAmendment`: new
  definitions, fields each on their own line with their own type.
  Application increments the version by one whatever the target
  says; versioning is not itself amendable in one step.
- `amendment_validity`: version + 1 exactly; every field the target
  preserves is preserved (field-by-field, plus a version-invariant
  function form); no amendment without decisiveness at the
  applicable quota, with the entrenched/unentrenched readings
  separated; version along any list of amendments is initial
  version plus the number applied; the Stage 1066 contract
  template (`terms_change_consent`, `step_version`) as regression.
- `entrenchment_binds`: decisive at `quota` but not at
  `amendQuota` passes unentrenched, fails entrenched; a blocking
  minority at `amendQuota` (weight at least `1 - amendQuota` of
  total, 1229 `blocking_characterisation`) vetoes its complement's
  entrenched amendments, at this constitution and at any later one
  with the same amendment quota — entrenching the amendment rule
  itself makes the veto permanent against that coalition, at
  unchanged weights; decisiveness at the higher quota implies
  decisiveness at the lower. Exhibited at weights `![2, 2, 3]`,
  quota `2 / 3` (1229 `blocking_minority_veto`).
- `amendment_under_concentration`: along the 1229 full-sale path
  the most patient type eventually amends alone at any quota below
  one, entrenched or not (`coalition_dynamics` capture leg);
  entrenchment delays capture, it does not prevent it. At
  `amendQuota = 1` no coalition amends at any date — decisiveness
  is strict and shares sum to one. Under the equal-grant floor no
  singleton amends at or above the floor bound
  `1 - (n - 1) * ((1 - lam) * γ / n / (1 + γ))` after the first
  issuance (1229 floor leg plus quota antitonicity at total weight
  one). Stage 1228 form: crossing one half on the retaken-vote
  path, the most patient share tends to one
  (`eventual_rule_capture`) and it eventually amends alone at any
  `amendQuota < 1`. Constitutional stability is a property of the
  share dynamics, not of the parchment.
- `amendment_cost_incidence`: amending `auditBudget` below the
  Stage 1220 threshold `unitCost * (∑ i, gain i) / penalty`
  re-opens false-job profit — some job below its deterring rate,
  positive scalable gain (`short_budget_someone_cheats` at the
  amended budget); the threshold iff is exact
  (`deterrence_budget_exact`). Amending `attestK` down weakly
  raises `jointError` and never below the common-mode floor
  (1221 `attestation_floor`). The amendment's own spend on the
  Stage 1149 maintenance line cuts `Budget.net` by exactly the
  spend each date and `Budget.cash (t + 1)` by `(t + 1) * spend`,
  distributions line untouched, with `budget_identity` carried:
  amending the gate is priced like setting it.
- `delay_protects_minority`: delay does not enter validity at
  passage (same coalition, same amendment, any delay), so an
  amendment passed at weights `![3 / 5, 1 / 5, 1 / 5]`, quota
  `1 / 2`, delay 1, takes effect — version increments, field
  changes — under weights `![1 / 5, 2 / 5, 2 / 5]` that would not
  pass it. A re-vote requirement at the effect date restores
  contemporaneous consent and the exhibited amendment lapses:
  consistency against liveness. Priced phase-in precedent: Stage
  835 `phase_in`, covers exactly when `k * (L1 - L0) ≤ T`.
- `median_amendment_regression`: weighted-median amendment exists
  and is undefeated under single-peaked preferences (526
  `median_exists`, `median_undefeated`; finite amendment menu);
  concave form 494 `condorcet`; constitution numbers at amended
  parameters recover the Stage 806 existence form
  (`constitution_exists`: payout share and claims cap in `(0, 1)`,
  fund and pay identities exact); equal weights at quota `1 / 2`
  decisive exactly above half the head count; grant-mix identity
  1088 `mix_tradeoff`.
- `amendment_capture` (NEGATIVE): exhibited path — every amendment
  entrenched, passing by supermajority `2 / 3` at current weights
  `![(n + 3) / (n + 4), 1 / (n + 4)]`, version incrementing
  validly — halves the audit budget each date from 1 to a limit of
  zero, the concentrating holder's preferred tuple, version to
  infinity. Procedural validity does not imply constitutional
  stability.
- `entrenchment_not_protection` (NEGATIVE): entrenched passage is
  exactly decisiveness at `amendQuota`, no more. Exhibited: at
  weights `![2, 2, 3]` the complement of the weight-3 holder
  cannot amend the entrenched amendment rule at quota `2 / 3`; at
  weights `![5, 1, 1]` the same complement amends `amendQuota`
  itself down to `1 / 2`, version incrementing validly.
  Entrenchment binds only coalitions that stay minorities.

## Assumptions and imports

Imports: `ContractLifecycle` (1066), `VotingPower` (1081),
`ComputeGovernanceCoalitions` (1229),
`UnequalPatienceComputeVoting` (1228),
`ComputeAuditBudgetEquilibrium` (1220),
`ComputeCommonModeAttestationEquilibrium` (1221),
`ComputeFirmBudgetPath` (1149), `ConstitutionEquilibrium` (806),
`ConstitutionTransition` (835), `GovernanceComparison` (1088),
`DesignRule` (526), `PoolVote` (494). Stages 1227–1229 and 1231
are in `formal/`; 1227 is reached through 1228 (`votePath`,
`toRepeated`), 1181 through 1229/1228 (`sharePath`,
`share_dynamics`). Section-implicit citations supply named
arguments (`coalition_dynamics` / `share_dynamics` with
`(γ := γ) (lam := …) (β := β) (x0 := x0)` and `(i := i)`;
`blocking_characterisation` with `(w := w) (q := …) (S := B)`;
`blocking_minority_veto` with `(ι := Fin 3)`;
`eventual_rule_capture` / `patience_path` with `(I := ι)` and
`(i := i)`; audit legs with `(ι := ι)` at the budget-updated
market; `attestation_floor` with `(A := A) (Ω := Fin 1)` and
`(shock := ∅) (wrong := ∅)`; `budget_identity` with `(b := b)`;
`constitution_exists` with `(H := H) (τ := τ) (D := D) (E := E)
(T := T)`; `median_exists` / `median_undefeated` with `(D := D)
(V := V)`; `condorcet` / `mix_tradeoff` with `(ι := V)`).

Supplied: constitution fields and amendment menu (target
function, delay, entrenchment mark), quotas, entrenchment
assignment, dated weights, agenda — who proposes is named as a
supplied power, not modelled. Derived: validity/versioning,
entrenchment arithmetic, capture under concentration, amendment
cost incidence, delay effects.

## Design corrections and limits

- Priority order and access rule are not typed as constitution
  fields; they remain supplied predicates until Stage 1233 needs
  them typed, per the design's decide-at-implementation flag.
- `target` is kept as a function (the design's first form), so
  "amendment changes only field X" is a hypothesis per theorem,
  stated field by field in `amendment_validity`. The
  arbitrary-function preservation leg needs the added
  version-invariance hypothesis — without it the leg is false,
  since application overrides the version.
- `ConstitutionUnique.numbers_unique` is not restated: its
  signature carries the full unified-constitution hypothesis
  bundle and adds nothing to the amendment procedure; the Stage
  806 existence form is carried instead. `GovernanceComparison`
  enters through `mix_tradeoff` only.
- The median leg carries `[Fintype D] [Nonempty D]`: Stage 526
  `median_exists` needs a finite amendment menu (`low_median`
  form); `median_undefeated` itself needs neither.
- Attestation incidence is stated exactly: lowering `attestK`
  weakly raises `jointError`; the common-mode floor itself does
  not move with the quorum — that is the 1221 point, not a
  weakening.
- Not claimed: any quota/entrenchment/delay is right, blocking is
  illegitimate, a decisive coalition forms or proposes, identity
  uniqueness behind weights, or procedural validity tracks
  welfare. Manifest/lakefile/axiom-log entries follow CI
  confirmation at the wave boundary.
