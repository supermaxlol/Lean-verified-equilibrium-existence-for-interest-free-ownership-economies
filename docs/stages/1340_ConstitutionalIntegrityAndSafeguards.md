# Stage 1340: ConstitutionalIntegrityAndSafeguards

**Status: PARTIAL.** Present in `formal/` and listed as a
`lakefile.toml` root (integrated in v2.32). This backfill round
verified the existing witness+NEGATIVE pair by reading only, made
no formal change, and did not compile locally; CI (the integrated
library build) is the compile verdict.

## Target

Closure 1317–1366 map, Milestone 5: join Stages 1230–1236,
1269 safeguards, 1289 entrenchment and the lock-in material at
one package; state the exact identity/Sybil boundary (assumed,
not derived) and infinite-horizon lock-in.

## Built on (landed, citations verified by grep)

- Stage 1269 `ConstitutionalSafeguards`: `Safeguards`,
  `Safeguarded`, `safeguardedMenu`,
  `safeguarded_successor_preserves_floor`,
  `closure_not_sustainable_under_floor`, `floor_weight_intact`,
  `safeguard_amendment_needs_unanimity`,
  `safeguards_stable_choice`, `safeguards_amendable`,
  `safeguards_regressions`, witness objects.
- Stage 1289 `Entrenchment`: `Absorbing`, `NonParalysing`,
  `floor_quota_lock`, `entrenchment_headline`,
  `no_floor_fixed_quota_fails`, `floor_not_stability`,
  `self_entrenchment_impossible`.
- Stage 1231 `DynamicOwnershipVoteCaps`: `cappedWeights`,
  `splitHolding`, `splitting_evades_cap`,
  `identity_cost_deters_splitting`, `cap_evasion_free_lunch`.
- Stage 1288 `InfiniteAmendmentCycles`:
  `cycle_is_stationary_equilibrium`, `cyclePath`.
- Stages 1268/1253/1233/1230/1081/1080 primitives via the
  above imports (`import Entrenchment`,
  `import InfiniteAmendmentCycles`).
- Draft Stages 1303–1308 (lock-in channels) deliberately not
  imported: not landed. Exit-cost channel joins as a supplied
  field when 1307/1308 land.

## Headline

`constitutional_integrity_headline`: at one
`IntegrityPackage` satisfying `IntegrityHypotheses` (safeguarded
at date zero; constitution/regime in the safeguarded menu;
simplex share path with positive floor `f` maintained at every
date; amendment-quota floor and quota in `[1 - f, 1)`), five
legs at the same tuple: entry floor authorised at every date
of the safeguarded access path; amendment needs unanimity at
every date; decisive-adoption constitution paths absorb with
non-paralysis at every date; safeguarded menu has a stable
choice; identity splitting over `n > 1` identities is
unprofitable exactly at the Stage 1231 identity-cost threshold.

## Supplied vs derived

| Supplied (interface / remainder) | Derived here |
|---|---|
| Menu, agenda, payoff channels | Five-leg join at one package |
| Safeguards record (floor, threshold, quota floor, separated powers) | Unanimity at every date from floor maintenance |
| Constitution (incl. vote cap), access regime | Stable-choice non-emptiness from package hypotheses |
| Share path and floor maintenance at every date (1285/1286 interface) | Cap-alone Sybil NEGATIVE at every cap level |
| Floor level `f` | Below-threshold splitting profitability |
| Identity assignment behind the index type | Exact deterrence threshold at package cap/cost/value (1231 transported) |
| Per-identity cost, weight value | Floor-forever / closure exclusion / floor weight at package tuple (1269 transported) |
| Appeal outcomes in any real system | Absorption + non-paralysis at package quota (1289 transported) |
| Exit-cost lock-in channel (1303–1308 drafts) | Boundary atlas joining 1288/1289/1231/1269 NEGATIVEs |

## NEGATIVEs

- `cap_alone_not_sybil_resistance` (principal): at every
  positive cap, splitting over enough identities recovers the
  full uncapped weight; honest identity stays capped. Identity
  uniqueness is an interface, not derivable from cap arithmetic.
- `integrity_not_self_enforcing`: whole electorate can lower
  the amendment quota below the safeguard floor in one valid
  entrenched step; separated-powers capture priced exactly.
- `identity_cost_below_threshold_profitable`: below threshold,
  splitting gain strictly positive.
- `integrity_boundaries`: no floor → every fixed quota fails;
  floor alone → cycling inside safeguarded set; infinite
  horizon majority cycle never settles (1288, discount `1/2`);
  zero identity cost → free-lunch asymmetric evasion; quota one
  paralysis; appeal theatre.

## Non-vacuity witness

`constitutional_integrity_witness`: `Fin 4`, equal shares `1/4`
maintained, floor `1/4`, entry floor `{2}`, appeal threshold
`1/4` met exactly, amendment-quota floor and quota `3/4`,
vote cap `1/8`, identity cost `1` at weight value `1`
(threshold `1/8` for holder `2` splitting over two identities,
recovering `1/4`). All `IntegrityHypotheses` fields discharged;
headline applied; closed regime filtered out; cap-alone
NEGATIVE exhibited at the witness cap.

## Not claimed

Caps alone give decentralisation; safeguards self-entrenching;
floor legitimate / economy-maintained / welfare-improving;
stability implies viability or clearing; any identity system
exists at the supplied cost; anything about a real economy.

## Counts

940 lines; 19 declarations (2 structures, 3 defs, 14 theorems);
19 namespace-qualified `#print axioms`, one per declaration.
No `sorry`/`admit`; no variable named with the lambda glyph.

## CI risks (integrated library build)

- `integrity_boundaries` anonymous-constructor flattening over
  five conjuncts with a final pair; component projections of
  `cap_evasion_free_lunch` / `safeguards_regressions` /
  `cycle_is_stationary_equilibrium` counted by hand.
- Witness definitional unfolding: `show` forms rely on
  projection reduction through `integrityWitnessPackage` and
  Stage 1269 witness defs; `le_refl` floor field and
  `Finset.mem_singleton_self` / `mem_insert_self` rely on
  defeq of menu fields; `decide` for entry-floor membership.
- `IntegrityHypotheses` structure with section-variable
  implicit `I`; instance arguments on `IntegrityPackage`
  fields (`GovernanceMenu`, `Safeguards`) must unify at
  `Fin 4` in the witness.
- `NonParalysing` unfolding to `Decisive` in
  `integrity_not_self_enforcing`; `Safeguarded` anonymous
  constructor in the witness.
- Heavy import chain via `InfiniteAmendmentCycles`
  (Markov governance); compile time, not correctness.

## Priority 1 and 3 audit

Label before and after: PARTIAL.

Witness. `constitutional_integrity_witness` already applies `constitutional_integrity_headline` at the concrete package.

NEGATIVE. `integrity_not_self_enforcing` and `cap_alone_not_sybil_resistance` are the negatives.

OPEN remainder. Floor maintenance and identity cost conditions remain supplied.
