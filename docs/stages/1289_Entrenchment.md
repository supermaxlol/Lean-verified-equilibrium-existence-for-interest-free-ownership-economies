# Stage 1289 — Entrenchment

Label: **PARTIAL**. 13 declarations, each with `#print axioms`.
Module: `Entrenchment.lean` (integrated; CI compiles the library).

## Question and decomposition

Which constitutional locks make the governed economy stable
forever? "Stable" is decomposed first, because the base contains
stable-but-bad states (closure absorbing, Stage 1268; capture
valid, Stage 1230; quota one paralysis, Stage 1267). Senses
distinguished: absorption (eventually constant path),
non-paralysis (whole electorate decisive), invariance
(safeguarded set forward-invariant), viability (Stage 1275
cumulative criterion). Headline is absorption + non-paralysis;
invariance and viability are separate legs.

## Results

- `potential_eventually_constant` — finite menu, every adoption
  strictly increases a potential ⇒ path eventually constant.
  Stated here as its single home (design sequencing choice);
  Stage 1288's channel-acyclicity leg should cite it.
- `Absorbing`, `NonParalysing` — named stability senses.
- `stabilising_iff_quota` — on the simplex, no coalition missing
  one holder decisive at `q` iff `1 - x i ≤ q` ∀i (strict
  decisiveness, so equality stabilises).
- `floor_quota_lock` — share floor `f` + quota in `[1 - f, 1)`
  ⇒ stabilising and non-paralysing. The interval is the lock;
  price is status-quo bias (1267).
- `supermajority_absorption` — stabilising quota, decisive
  adopting coalition ⇒ eventually constant, any agenda
  (payoff-sum potential; path form of 1267
  `supermajority_stable_choice`).
- `entrenchment_headline` — maintained floor (named hypothesis,
  1285/1286 interface) + fixed quota in `[1 - f, 1)` ⇒
  absorption, non-paralysis every date, stabilising every date.
- NEGATIVE `no_floor_fixed_quota_fails` — every `q ∈ [0, 1)`
  admits simplex shares (Fin 2) with a singleton already
  decisive and the other holder below `(1 - q)/2`. Dynamic form
  is Stage 1230 `amendment_under_concentration` (cited in doc;
  not restated).
- NEGATIVE `floor_not_stability` — Stage 1267 cycle constitutions
  all safeguarded at amendment floor `1/2` (empty entry floor),
  majority cycle intact. Safeguarded menu = invariance, not
  absorption.
- NEGATIVE `self_entrenchment_impossible` (principal) — decisive
  coalition lowers `amendQuota` itself to any value in one valid
  entrenched step (1269 `safeguards_amendable` transported).
  Menu removal is the supplied primitive.
- NEGATIVE `stable_not_viable` — cumulative governance cost above
  viability slack ⇒ governed budget not viable forever
  (contrapositive of 1275 `governance_cost_preserves_forever`,
  named arguments supplied for its section implicits).
- `entrenchment_regressions` — quota-one paralysis (1267), appeal
  standing failure (1234 `appeal_theatre`), vote-cap veto player
  (1231 `cap_not_decentralisation`).
- `entrenchment_witness` — non-vacuity, below.

## Non-vacuity witness

Fin 3 equal shares `1/3`, floor `f = 1/3` maintained, quota
`q = 3/4 ∈ [2/3, 1)`: floor, simplex sum, stabilising condition
and non-paralysis computed via `floor_quota_lock`; headline
applied to constant path at cycle constitution A under cycle
payoff, all hypotheses discharged. Boundary `q = 2/3` already
stabilises (strictness). Fin 2 concentration counterexample at
`q = 2/3` from `no_floor_fixed_quota_fails` shows the floor
hypothesis does real work.

## Supplied vs derived

Supplied: menu/agenda/payoff channels, safeguards, share-floor
maintenance (1285/1286 interface hypothesis), governance cost
path, identity behind vote caps. Derived: potential absorption,
quota arithmetic, floor–quota interval, classification verdicts,
impossibility and viability legs.

## Deviations from design

- Stage 1288 not landed at drafting time (no draft in
  `drafts/1288`); cycle leg uses Stage 1267 majority cycle, not
  a Markov successor cycle. Recorded in module header.
- `amendment_under_concentration` cited in documentation rather
  than transported (its statement is a five-leg bundle over the
  Stage 1181 path; the Fin 2 exhibit proves the static content
  the classification needs).
- Delay/version lock verdict (design item 6) is in header +
  regressions doc via `delay_protects_minority` citation, not a
  separate declaration.
- No joint headline conjunction with viability/appeal legs
  (third-capstone avoidance per design); legs are separate
  theorems matched to NEGATIVE exhibits.

## Risks for CI

Not compiled. Main fix-forward spots: `Nat.le_induction`
induction syntax/binder names in `potential_eventually_constant`;
`Finset.exists_max_image` argument shape and
`Set.Finite.mem_toFinset` simp membership; anonymous-constructor
unfolding of `Safeguarded` and structure projections in
`floor_not_stability` (`decide` on Fin inequalities in the
separated-powers tuple); matrix-entry simp sets in
`no_floor_fixed_quota_fails` and witness sum; named-argument
names on `governance_cost_preserves_forever` section implicits
(`b/Kc/I/δw/δr/δo/Clearing/B` transcribed from source);
component indices into `majority_cycle`, `appeal_theatre`,
`cap_not_decentralisation` conjunctions (checked against
statements). All cited names grep-verified in `formal/`.
Manifest/lakefile/axiom-log entries follow CI confirmation.

## Stricter audit fix

New path: `safeguardedCyclePath`. It visits A, B, C in turn.
New NEGATIVE: `floor_not_stability_nonabsorbing_NEGATIVE`.
It bundles safeguarded cycle legs with non-absorption. Path stays in safeguarded set.
`floor_not_stability` statement is unchanged. A downstream file spells that exact type.
Witness now has a nonconstant absorbing path. It moves A to B, then stays at B.
Headline theorem is applied to that path. Non-paralysis and stabilising legs are exported.
Status remains PARTIAL. Floor maintenance remains supplied.

## Check-first backfill

Witness+NEGATIVE pair already present
(`entrenchment_witness` applying `entrenchment_headline` by
name at Fin 3 equal shares, floor `1/3`, quota `3/4`, and
again on the nonconstant absorbing path;
`no_floor_fixed_quota_fails` dropping the maintained-floor
hypothesis `hf` at the same boundary quota `2/3`, bundled
inside the witness itself). No formal change this round.
Corrected count: 15 declarations (3 definitions, 12
theorems), superseding the 13 recorded above; each carries a
qualified `#print axioms`. Label remains PARTIAL, floor
maintenance remains supplied, no upgrade.
