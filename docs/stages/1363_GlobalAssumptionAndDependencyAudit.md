# Stage 1363: Global assumption and dependency audit

Status: PARTIAL. Integrated in v2.32. Compiler verification is by CI;
no local compile was available when this draft was written (no oleans
for the import chain), so CI compiles the integrated library and the risks listed
below are live until it runs. The ledger logic was additionally
mirrored and checked numerically outside Lean (witness pass, hidden
assumption, stale manifest, orphans, impact sets, transitive
assumption order `[4, 3, 1, 2]`); that checks the intended semantics,
not Lean elaboration.

## What this stage does

The closure map records Stage 1363 as partial: an audit system already
exists outside the theorem library (forbidden proof terms, forbidden
variable names, joint structure fields, unqualified axiom audits,
labels, witnesses, duplicates, orphans), with a stage map and change
log; the gap is a per-final-theorem assumption audit and manifest
synchronisation. This draft states that audit inside Lean: the ledger
format, the checks, what a pass means, and where weaker checks are
fooled. It does not extract a real ledger from the programme's modules
and does not audit the landed library; no count in the module
describes the programme.

## Headline results

- Abstract dependency core: `Reach` (transitive reachability),
  `reach_trans`, `rank_lt_of_reach`, `no_self_reach_of_rank`,
  `no_cycle_of_rank`, `cycle_no_rank_NEGATIVE` (a two-cycle admits no
  ranking certificate), `AllReachableClean` with
  `allReachableClean_of_step` (cleanliness is a closure property),
  `Impacted` with backward propagation along dependency paths.
- `vacuous_implication` (NEGATIVE reason): unsatisfiable hypotheses
  imply every conclusion, so an implication-shaped check cannot
  distinguish a theorem about an economy from a theorem about no
  economy. `stage1244_package_vacuous_audit_exhibit` cites the landed
  precedent: Stage 1247
  `SuppliedConsistencyAudit.finite_horizon_hypotheses_contradictory`
  (Stage 1244's horizon hypothesis package is contradictory), with
  section-implicit type parameters `I`, `κ`, `J`, `P`, `ι` supplied by
  name. This is why the ledger carries a satisfiability flag.
- Ledger format: `AssumptionKind` (supplied / derived / open gap /
  NEGATIVE boundary), `StageLabel` (proved / partial / open /
  NEGATIVE), `AssumptionEntry`, `TheoremEntry`, `Ledger`, fields each
  on their own line. `assumptionClean`: derived requires discharged
  plus named deriving theorems; supplied requires discharged; open gap
  is never clean; NEGATIVE boundary requires discharged.
- Checks: fuel-bounded closure (`closureIds`,
  `transitiveTheoremIds`, `transitiveAssumptionIds`, deduplicated),
  `directAssumptionsClean` (one hop) versus
  `allTransitiveAssumptionsClean` (closure), `assumptionsListed`,
  `dependenciesListed`, `labelHonest`, `theoremAuditPass` (label,
  listing, `axiomsClean` against the three standard axioms, witness /
  NEGATIVE / satisfiability flags), `manifestSync` (both directions),
  duplicate-id checks, `ledgerAuditPass`, `orphanIds`, `impactedIds`,
  `rankRespects`, and supplied/derived/open/NEGATIVE counts.
- Meaning of a pass: `proved_label_transitive_clean` (a passing proved
  entry has every reachable assumption listed and clean),
  `manifest_sync_of_ledger_pass`, `flags_of_theorem_pass`.

## NEGATIVE legs

- `hidden_assumption_NEGATIVE` (headline): theorem 201 labelled proved,
  direct assumptions all clean, resting two hops down (through 202) on
  an open gap. Direct check passes; transitive check, label honesty,
  per-theorem audit and whole-ledger audit all fail. A one-hop audit
  certifies this ledger; the closure audit does not.
- `audit_failure_modes_NEGATIVE`: stale manifest (theorems pass,
  manifest missing the capstone) fails sync and ledger audit; unlisted
  assumption (id 99) and unlisted dependency (id 999) fail listing;
  derived-without-derivation and supplied-not-discharged are not clean;
  a non-standard axiom name fails `axiomsClean`; duplicate theorem ids
  fail; theorems 102 and 103 are orphans relative to final theorem 101.
- `cycle_no_rank_NEGATIVE` and `vacuous_implication` above.

## Non-vacuity witness

`audit_witness`: three-theorem ledger at concrete numbers, supplied
assumption 1 discharged, derived assumption 2 naming theorem 101,
NEGATIVE boundary 3, recorded open gap 4; proved lemma 101, NEGATIVE
theorem 102 depending on it, partial capstone 103 depending on both
and resting on the open gap. Whole ledger passes at fuel 10, manifest
synchronised, capstone transitive assumptions exactly `[4, 3, 1, 2]`,
counts one of each kind, no orphans relative to the capstone, changing
101 impacts `[101, 102, 103]`, changing 103 impacts `[103]`, and the
ranking 103 ↦ 3, 102 ↦ 2, 101 ↦ 1 respects every recorded edge. All
headline hypotheses (flags, listing, cleanliness, sync) are discharged
at these numbers.

## Built on

Stage 1247 (`SuppliedConsistencyAudit`, the sole import):
`finite_horizon_hypotheses_contradictory`, grep-verified in
`formal/SuppliedConsistencyAudit.lean`, statement copied exactly,
named arguments for its section-implicit type parameters. Stage 1244
named through that statement. Closure-map row 1363 for the target and
gap. Boundary-atlas index practice (Stage 1039) and the programme's
supplied-versus-derived labelling discipline govern the entry format
(prose only). No Stage (1317–1366, 1291–1316) is imported.

## Assumptions supplied vs derived

| Item | Supplied | Derived in this stage |
|---|---|---|
| Ledger entries, ids, labels, flags | Yes, recorded data, checked not generated | n/a |
| Axiom allowlist (three standard axioms) | Yes, programme standard, stated as a check | n/a |
| Fuel bound for closure | Yes, witness fuel 10 exhibited; production fuel must bound ledger size | n/a |
| Reachability composition, ranking acyclicity, no-cycle | n/a | Proved abstractly |
| Cleanliness as closure property | n/a | Proved abstractly |
| Impact propagation | n/a | Proved abstractly; computed form on ledger |
| Proved label ⇒ clean listed closure; pass ⇒ manifest sync, flags | n/a | Proved from check definitions |
| Hidden-assumption, failure-mode, cycle, vacuity NEGATIVEs | Concrete ledgers supplied | Check outcomes proved by `decide` |
| Stage 1244 vacuity | Cited from Stage 1247 | Not re-derived |
| Witness ledger pass, counts, orphans, impact sets | Concrete ledger supplied | Proved by `decide`, semantics mirrored outside Lean |

## Gaps and open items (honest PARTIAL)

- Ledger extraction is not built: reading declarations, hypotheses,
  dependencies and axiom lists out of compiled modules is tooling
  outside the theorem library. A ledger omitting a dependency edge is
  not detected by any check here; recorded-graph completeness against
  compiled modules is the extraction step's burden.
- The real manifest is not synchronised by this stage, and no real
  per-final-theorem audit of the landed library is run or claimed.
- Fuel-bounded closure under-reports reachability at insufficient
  fuel, which only makes the audit more permissive; a production run
  must take fuel at least the ledger size (not enforced in-module).
- Passing the audit does not show a theorem true or economically
  meaningful; a proved label over discharged supplied assumptions is a
  theorem about economies meeting those assumptions.
- Stage map, change log and manifest revision themselves are outside
  the module. Integration, manifest/axiom-log sync and release
  machinery belong to Stages 1364–1366 (prose reference only).

## Not claimed

That any ledger here describes the programme; that the landed library
passes this audit; that labels in existing stage notes are honest
under these checks (that is the extraction audit still to run); any
empirical content.

## CI risks

- integrated library build is CI. Fix-forward spots: the `suffices key` induction
  in `allReachableClean_of_step` (motive shape over the indexed `Reach`
  family, underscore types in the step-case lambda);
  `Bool.and_eq_true_iff`, `List.all_eq_true` and
  `List.contains_iff_mem` names/forms in the three extraction theorems;
  `unfold theoremAuditPass labelHonest` plus `rw [hlabel]` reducing the
  label match in `proved_label_transitive_clean`; nested-`∧` projection
  indices in `flags_of_theorem_pass` (assumes right-associative `&&`);
  `decide` over string equality in `allowedAxiom`/`axiomsClean` and
  over structure-update ledgers in the NEGATIVE bundles (kernel
  reduction of `String` equality, small inputs); named-argument
  application of the Stage 1247 theorem (instance-implicit arguments
  left to inference, as in landed call sites); unused-variable lint on
  instance binders in the citation exhibit.
- The string literal naming the forbidden axiom in
  `audit_failure_modes_NEGATIVE` is data the audit rejects; a naive
  text grep for forbidden proof terms will flag the literal itself.
  It is not a proof term and introduces no axiom; the axiom audit
  (`#print axioms`, one per declaration, 55 of each) is the check
  that decides.
- Import weight: `SuppliedConsistencyAudit` pulls its landed chain;
  no other import is used, and the ledger core needs only core Lean
  plus that chain's tactics (`omega`).

## Priority 1 and 3 audit

`audit_headline_witness` now applies manifest synchronisation and the proved label closure to the witness ledger. The existing NEGATIVE results use the same ledger model. The stage stays PARTIAL. Declaration count is 55, with 55 qualified `#print axioms` lines. The appended witness was not compiled in this backfill round; CI is the compiler verdict.
