# Stage 1258 — EqualPatienceFrozen

**Label: PARTIAL** (assembly). 21 declarations, `#print axioms` on each. Milestone 2, who owns what.
Module: `formal/EqualPatienceFrozen.lean` (integrated). Manifest, lakefile and
axiom-log entries follow CI confirmation.

## Objective

Equal patience (`par.βi i = c` for all types, `0 < c`) on the
Stage 1257 joined share successor, regime by regime: what is
frozen, what moves, what converges. Equal weights make the
saving step the identity, so issuance alone decides.

## Results

- `sharePathOf`: iteration of the Stage 1257 successor at fixed
  constitution and issuance rate. Constant-rule identification
  with Stage 893 `jointPath` proved
  (`sharePathOf_eq_jointPath`); no new dynamics.
- `successor_eq_issue`: successor is bare issuance at the used
  rule (Stage 1127 `equal_weights_keep`).
- `frozen_no_grant` (headline): used rule `1` at every date
  gives a constant path at any `γi ≥ 0` and any initial split.
  `frozen_lo_one`: constitution low rule `lo = 1` suffices,
  vote irrelevant (`lamUsed_lo_one`).
- `frozen_iff`: one-step constancy at every simplex split at
  constant rule `lam` iff `lam = 1 ∨ γi = 0` (at least two
  types). The trivial `γi = 0` regime is explicit.
- `grant_moves_shares` (NEGATIVE): `γi > 0`, constant used
  rule `lam < 1`: shares are not frozen; deviation from
  uniform decays exactly by `rho γi lam ^ t`, convergence to
  uniform (Stage 893), non-uniform start moved by date one.
  Only the vote is frozen (`vote_frozen`, Stage 1181;
  `vote_frozen_retaken`, Stage 1228 first leg).
- `grant_rule_attainable`: used rule `0` computed at capped
  shares `(3/5, 1/5, 1/5)`, cap `1/4`, low rule `0`. The grant
  regime needs the cap, a winning low rule, or a supplied
  constant rule; an uncapped share-weighted vote always
  returns `1` (Stage 882).
- `indeterminacy_dynamic` (NEGATIVE): at `lo = 1` the
  stationary share set is the whole simplex, against Stage 893
  `stationary_unique` singleton uniform under grant.
- `ge_regression`: Stage 1131 `distribution_free` cited in
  exact form and identified with the frozen path at common
  patience, full depreciation. Partial depreciation
  (Stages 1180/1184) is the boundary, not claimed.
- `crra_equal_frozen`: CRRA weights constant at equal
  patience; successor bare issuance; no-grant fixed point and
  iterates frozen. Curvature does not thaw equal patience.
- `equal_patience_witness`: non-vacuity, below.

## Non-vacuity witness

Two types, patience `(2/3, 2/3)`, masses `(1/2, 1/2)`, unequal
split `(3/4, 1/4)`, constitution low rule `1`, cap `1`,
issuance rate `1/4`. Proved: parameter validity field by
field, equal patience, simplex, computed used rule `1`,
successor and whole path equal to the split — frozen does not
mean uniform. Grant companion at constant rule `lam = 0`:
date-one joint shares `(7/10, 3/10)`, deviation formula
evaluated at date one, movement exhibited. Every hypothesis
of `frozen_no_grant`/`frozen_lo_one` holds at the instance.

## Assumptions supplied vs derived

Derived: saving-step identity at equal weights, path freeze,
`frozen_iff` characterisation, deviation/convergence transport
to the joined path, stationary-set equality, CRRA transport,
witness computations. Supplied: constitution and menu,
agenda and payoff channels (Stage 1253), identity assignment
behind the vote cap (Stage 1231), issuance-rate path, the
constant-rule hypothesis in the grant regime (attainability
exhibited for one date; persistence of a below-one used rule
along the path is a hypothesis, not derived), and the
`par.κ = par.βi` identification where Stage 1257 uses it.

## Imports

`OwnershipShareMap`, `EqualPatienceN`, `GovernedEconomy`,
`EndogenousStationaryGE`, `UnequalPatienceComputeGE`,
`UnequalPatienceComputeVoting`, `ConstrainedShares`,
`VotedOwnership`. Citations grep-verified against `formal/`:
`equal_weights_keep`, `issue_one`, `jointPath_dev`,
`jointPath_converges`, `stationary_unique`, `jointPath_simplex`,
`patience_equal`, `distribution_free`, `vote_weights_follow`,
`equal_patience_regression`, `lamUsed`, `shareSuccessor`,
`weightsOf`, `weightsCRRA`, `shareSuccessorCRRA`, `stepK`.

## Limits / not claimed

Share constancy under grant (refuted); that an uncapped
share-weighted vote delivers a grant regime; persistence of a
below-one used rule; unequal-patience limits (Stage 1259);
partial-depreciation constancy; governance inside the loop
(Milestone 3); any number about a real economy.

## Risks for CI

Not compiled locally (no oleans for the import chain); CI is
the integrated library build. Main fix-forward spots: `Pi.single`
simplex sum and evaluation in `frozen_iff`; `field_simp` in
the vertex-split step; `Tendsto.congr` direction in
`grant_moves_shares`; capped-weight and above/below simp in
`grant_rule_attainable`; witness validity anonymous-constructor
flattening (pattern copied from Stage 1257 witness);
`jointPath` equation-lemma unfolding in the grant companion;
unused-import lint if any import resolves only transitively
(all used by qualified name).

## Stricter audit fix

`frozen_no_grant_witness` applies the headline
`frozen_no_grant` by name at the witness instance (the earlier
`equal_patience_witness` reached the path only through
`frozen_lo_one`). `hlam_necessary_same_model` is the
same-model NEGATIVE dropping the single named hypothesis
`hlam` (used rule `1` at every date): equal patience
`(2 / 3, 2 / 3, 2 / 3)`, simplex split `(3 / 5, 1 / 5, 1 / 5)`
and issuance `1 / 4` hold, the capped constitution uses rule
`0` at the initial split, and the path has moved by date one.
Qualified `#print axioms` on both. Status remains PARTIAL
(assembly); persistence of a below-one used rule along a path
remains supplied, not derived.
