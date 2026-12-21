# Stage 1283: CRRA scalar excess demand — two zeros; GE multiplicity OPEN

**Label: PARTIAL** (scalar exhibit class); **OPEN** for
general-equilibrium price multiplicity at `σ > 1`. Module:
`formal/CRRAMultiplicity.lean`. Milestone 6 boundary stage; depends
on 1278, 1245, 1178.

## Correction

An earlier version claimed two clearing prices `16 ± 6√7` and
genuine equilibrium multiplicity. That was wrong twice over: those
numbers are not roots of the defined excess-demand function (the
quadratic is `t² − 3t + 1` in `t = √p`, not `t² − 6t + 2`), and the
fixed supply `3/2` is not the endowment of the stated households
(type B owns 2 units), so the goods market does not clear at the
zeros. The claim is downgraded to scalar excess-demand zeros;
equilibrium multiplicity is OPEN until a Walras-consistent exhibit
(three goods, or state-contingent goods) exists.

## What is proved

Scalar exhibit: price `p`, curvature `σ = 2`, taste `θ = 1/2`; type
A income `1/2`, type B income `2p`; fixed supply `3/2` supplied, not
derived from endowments. Aggregate demand uses Stage 1178's derived
share, `√p/(1+√p)` at these parameters (`share_two_half`).

- `clearing_iff` (name retained for downstream citations): at
  positive prices the scalar excess demand vanishes exactly at
  `p = (7 − 3√5)/2 ≈ 0.146` and `p = (7 + 3√5)/2 ≈ 6.854`
  (with `t = √p`, the zero condition is `t² − 3t + 1 = 0`).
- `walras_gap` (NEGATIVE): at either zero, goods excess demand
  against the stated endowments (A: goods `1/2`; B: compute `2`) is
  exactly `p/2 > 0`. The zeros are not equilibria of the stated
  economy.
- `multiplicity_exhibit` (main NEGATIVE, downgraded): two distinct
  positive zeros; normalised state-price vectors `(1/(1+p), p/(1+p))`
  distinct, inside Stage 1278's truncated domain at floor `1/50`,
  floor binding at neither. Domain check is normalisation only; the
  exhibit is not an instance of Stage 1278's economy.
- `sigma_threshold`: Stage 1178 share sign cited (rising in price for
  `σ > 1`, invariant at `σ = 1`); sign pattern `+ − +` at
  `p = 1/16, 1, 16`, hence non-monotone scalar excess demand.
- `uniqueness_regression`: `σ = 1` share invariance retained; scalar
  function still has two zeros at `σ = 2`. No equilibrium uniqueness
  or multiplicity claim either way.
- `multiplicity_not_identification_failure` (NEGATIVE): both zeros
  identified at identity observables (Stage 1245 `IdentifiedSet`
  singleton). About zeros, not equilibria.
- `selection_not_canonical` (NEGATIVE): no unique zero; selection
  needs data beyond the zero predicate.
- `multiplicity_witness` (non-vacuity): Stage 1278 witness economy
  valid (cited `crra_witness`), both zeros strictly inside the
  truncated domain.

## Supplied vs derived

Supplied: exhibit parameters (`σ = 2`, `θ = 1/2`, incomes, fixed
supply `3/2`, floor `1/50`). Derived: share closed form, both zeros
and their exhaustiveness, Walras gap `p/2`, sign pattern, domain
membership. General `σ > 1` enters only via the Stage 1178 sign
lemma. Setting supply equal to endowment destroys the two zeros in
this class, so no parameter fix restores the equilibrium claim.

## Not claimed

Equilibrium price multiplicity (OPEN); general multiplicity for all
`σ > 1` economies; uniqueness for `σ ≤ 1`; welfare
ranking/selection; multiplicity in the Stage 1279 derived-context
economy. `CRRAUnique` scope checked (ownership-form uniqueness
lineage), not imported.

## Verification

Citations grep-verified in `formal/`: `share`, `denom`,
`compute_share_price_response` (1178); `StatePriceDomain`,
`witnessEconomy`, `crra_witness`, `Valid` (1278); `IdentifiedSet`
(1245). CI compiles the integrated library. Manifest/axiom entries follow CI
confirmation.

## Stricter audit fix

Old `multiplicity_witness` first leg: unrelated witness economy validity.
New first leg: exhibit curvature equals witness curvature `2`. Taste differs, `1 / 2` against `1 / 4`.
New first leg also exports Walras gap at every zero. Goods excess is `p / 2` and positive.
Zeros leg is unchanged in second position. Downstream projection `.2` still gives zeros.
General equilibrium multiplicity stays OPEN. Zeros are not equilibria.

## Backfill check

Witness pair check: `multiplicity_witness` already applies
the headline `multiplicity_exhibit` by name, so no new
witness was added. The existing NEGATIVEs did not drop a
single named hypothesis with the remaining hypothesis
checked on the same exhibit. New
`zero_necessary_same_model` drops only `h` of `walras_gap`
at `p = 1`: `hp` holds, `exhibitExcess 1` is negative and
not zero, and goods excess is `3 / 4`, not `p / 2 = 1 / 2`.
Qualified `#print axioms` on the new theorem; 13
declarations. Status remains PARTIAL for the scalar exhibit
class; general-equilibrium price multiplicity stays OPEN
and the zeros are not equilibria.
