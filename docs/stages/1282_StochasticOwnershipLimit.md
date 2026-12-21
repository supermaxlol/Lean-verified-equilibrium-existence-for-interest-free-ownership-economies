# Stage 1282 — StochasticOwnershipLimit: luck concentrates at equal patience

**Label: PARTIAL** (join stage). Milestone 6.

## Name collision

The roadmap name `StochasticOwnership` collides with the existing
share-space module `formal/StochasticOwnership.lean` (Stage 436 exhibits
`equal_rule`, `deconcentrates`, `entrant`, `pro_rata_rule`). Per the design
(`STAGE_1277_1284_DESIGN.md` §1282) this stage is
`StochasticOwnershipLimit.lean`, cites the existing module, and does not
create a second `StochasticOwnership` module.

## What is proved

Stage 1258: equal patience + pro-rata issuance + no grant freezes
deterministic shares. This stage adds state-dependent realised returns
differing by type. The stochastic share map is return-weighted
renormalisation `x i ↦ x i * R i / ∑ j, x j * R j`.

- `share_map_stochastic_simplex` — positive returns preserve the simplex.
- `equal_returns_frozen` — equal realised returns give the identity:
  stochasticity alone does not concentrate; return dispersion does.
- `luck_concentrates` (**headline NEGATIVE**) — two types, two states,
  identical ex-ante shares `(1/2, 1/2)`, returns `(2,1)` / `(1,2)`. In each of the two states, after one step, top share `2/3`, Herfindahl (`CaptureConcentration.herf`,
  single lineage) `1/2 → 5/9`. Deterministic counterpart frozen.
- `expected_share_frozen` — expected share vector is exactly the initial
  split, expected concentration `5/9 > 1/2`. Expectation frozen, pathwise
  concentrated (Stage 1192 quantifier discipline).
- `concentration_probability_positive` — probability concentration exceeds
  initial by `1/36` is exactly `1`, not a tail event.
- `floor_blocks_luck` (**boundary NEGATIVE**) — any floor `> 1/3` is
  violated by the luck step in every state; a binding floor must change
  the map. Floor existence is Stage 1285, not claimed.
- `deterministic_regression` — equal returns identity, Stage 436 pro-rata
  freeze, Stage 1258 witness path constant.
- `luck_witness` — **non-vacuity**: equal patience `(2/3, 2/3)` and
  validity at Stage 1258 witness parameters, Stage 1279 stochastic
  context witness (returns arise in a clearing economy), simplex,
  positivity, and all exhibit numbers checked.

## Supplied vs derived

Supplied: the realised return profile `R` as the state-dependent object,
equal patience, pro-rata/no-grant regime. Derived: simplex preservation,
freeze under equal returns, one-step concentration in both states, expectation contrast,
probability, floor boundary. The headline covers one step only.

## Not claimed

Deriving the return distribution from portfolio choice inside Stage 1279;
any long-run/invariant share law under repeated luck (one-step exhibit;
Stage 1281 is the capital law); floor existence or optimality; welfare
ranking; that luck concentrates in every economy (equal returns freeze,
grant rules deconcentrate per Stage 436).

## Imports / citations (grep-verified)

`StochasticOwnership` (`two`, `pro_rata_rule`), `EqualPatienceFrozen`
(`sharePathOf`, `witnessParams`, `witnessConstitution`, `witness_valid`,
`equal_patience_witness`), `CaptureConcentration` (`herf`),
`StochasticContextFromChoices` (`StochasticDerivedSelection`,
`ctxOfStochastic`, `PathwiseConsistent`, `stochastic_context_witness`),
plus transitively `VotedOwnership.Simplex`,
`DynamicComputeEquilibriumState` (`ComputeEquilibriumParams`,
`ParamsValid`, opened), `GovernanceFeedbackAndAmendment.GovernanceMenu`,
`InvariantDomainAndTruncation` (`DomainBounds`, `InvariantStates`),
`EndogenousDateConsistency.DerivedRegime`, `StochasticFiniteCRRA`
(`Valid`, `witnessEconomy`).

## Risks

Not compiled locally (no oleans); CI compiles the integrated library. Main fix-forward
spots: matrix-entry `norm_num` evaluation in `luck_step_values` /
`luck_witness`; `Finset.sum_congr` rewrite shape in
`concentration_probability_positive`; anonymous-constructor flattening of
the `Simplex` witness; transitive name resolution for the Stage 1279
witness type ascription; unused-import lint if any import resolves only
transitively. Proofs are otherwise elementary arithmetic and direct
citations. Manifest/lakefile/axiom-log entries follow CI confirmation.

## Stricter audit fix

New theorem: `floor_mechanism_dampens_luck`.
Luck returns are the saving profile in `ConstrainedShares.stepK`. Issuance floor then applies.
General floor bound is `(1 - lam) * gamma / 2 / (1 + gamma)`.
At `gamma = 1`, `lam = 0`, split is `![7 / 12, 5 / 12]` or swap.
Herfindahl is `37 / 72`. No-floor value is `5 / 9`. Initial value is `1 / 2`.
One step dampens luck. It does not erase luck. Long-run floor design stays later work.
`luck_witness` spelled type now matches distinct-state Stage 1279 witness.
Status remains PARTIAL.

## Backfill check

Witness pair check: `luck_witness` already applies the
headline `luck_concentrates` by name, so no new witness was
added. The existing NEGATIVEs did not drop a single named
hypothesis with the remaining hypotheses checked on the
same model. New `hR_necessary_same_model` drops only `hR`
of `share_map_stochastic_simplex` at the luck start split:
the split is on the simplex and aggregate growth for
returns `![-1, 2]` is `1 / 2`, so `hx` and `hden` hold,
return positivity fails, and the renormalised split is not
on the simplex. Qualified `#print axioms` on the new
theorem; 14 declarations. Status remains PARTIAL; the
headline remains a one-step exhibit and no long-run share
law is claimed.
