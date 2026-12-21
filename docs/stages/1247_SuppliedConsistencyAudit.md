# Stage 1247: SuppliedConsistencyAudit — vacuity and degeneracy on record

**Status: PARTIAL.** Audit stage opening Wave 11 (eliminating
Stage 1244's supplied `DateConsistency`): the two defects in
Stage 1244 as landed stated as theorems, the exact aggregate
supply interval, and the crossing-price boundary that forces
the slack-regime route. No existence claim. Draft, not yet
compiled; CI compiles the integrated library. Manifest, lakefile and
axiom-log entries follow CI confirmation.

## The two findings

1. **The horizon hypothesis is unsatisfiable.**
   `finite_horizon_equilibrium_of_unsatisfiable_consistency` assumes, at every
   feasible state with the initial constitution and access,
   `0 < s.K` together with `DateConsistency`. Stage 1238
   `FeasibleStates` allows `K = 0` and does not constrain hours
   at all. `{s0 with K := 0}` is feasible with the initial rule
   and violates `0 < s.K`; `{s0 with ℓ := 0}` admits no
   `DateConsistency` at all, since `labour_eq` forces aggregate
   labour to zero against `labour_pos`. The principal theorem's
   hypothesis package is contradictory; as landed it proves
   nothing about any economy. The per-date lemma is not
   impugned. Repair is domain restriction — consistency on an
   invariant subset closed under the successor construction,
   context defined from parameters, state and selections —
   Stages 1254–1255, not a cleverer supplied context.
2. **The boundary signs force a degenerate price box.** Firm
   compute spending `p * Cstar p` is strictly decreasing in
   price (`demand_derived`: spending is the share `γ` of
   output; `output_strictAntiOn_price`: optimal output strictly
   antitone). `boundary_low ∧ boundary_high ∧ pmin ≤ pmax`
   therefore imply `pmin = pmax` with expenditure pinned to
   `γ * Y / θ` at every date. The intermediate-value step is
   not a wide-box argument. The wave's replacement: price fixed
   by the slack equation `p = unitCost par.q par.a` (the only
   regime compatible with Stage 1174 identification and supply
   attainability at predetermined capacity), expenditure the
   derived quantity meeting `θ * expenditure = γ * Y` through
   the distribution margin.

## What is proved

- `supplyInterval`: `[∑_{c j < p} cap j, ∑_{c j ≤ p} cap j]` at
  unit costs `c`. Filter predicates elaborate under
  `open scoped Classical`, matching the instance form of the
  cited correspondence modules (the Stage 1221/1229 trap).
- `hcons_unsatisfiable` (NEGATIVE, headline): both witnesses
  above, at every feasible initial state.
- `finite_horizon_hypotheses_contradictory` (NEGATIVE): no
  context path and feasible initial state meet the package.
- `spending_strictAntiOn`: firm spending strictly antitone on
  positive prices; new lemma, for reuse in Stage 1255.
- `boundary_signs_degenerate` (NEGATIVE): Finding 2 as a
  theorem, from the landed `DateConsistency` fields directly
  (quantity form; multiplied through by the positive box
  endpoints).
- `supply_aggregate_interval`: aggregate profit-maximal supply
  is exactly `supplyInterval`. Necessity from Stage 1239
  `supplyBR_characterisation`; sufficiency by proportional
  fill in the tied group at a common fill rate
  `r = (t - lo) / T` (zero when the tied capacity `T` is zero)
  — new lemma, consumed by Stage 1250. Corollaries below all
  costs `{0}` and above all costs `{∑ cap}` recover Stage 1242
  `boundary_price_not_clearing` legs as special cases, cited
  in the header rather than restated.
- `attainability_characterised`: attainable supply leg at
  price `p` iff firm demand lies in the interval; identical
  technology at the slack price iff firm demand does not
  exceed total capacity. Capacity adequacy is thereby isolated
  as the domain condition it is — false at `Kc = 0`, preserved
  (Stage 1254) or not at all.
- `crossing_price_unique`: unique positive crossing price for
  positive household compute spending, by divergence at low
  price, vanishing at high price, continuity on the box
  (Stage 1239) and strict antitonicity. The explicit form
  `(γ * base / (θe)^(1-γ))^(1/γ)` from the design sketch is
  not stated; the limit/IVT form is what later stages consume,
  and the closed form adds rpow algebra with no downstream
  use.
- `crossing_price_supply_boundary` (NEGATIVE): crossing price
  different from unit cost plus identical-technology
  attainability force price above unit cost and total capacity
  exactly firm demand. Below unit cost supply is zero against
  positive firm demand. The rejected route, priced.
- `consistency_domain_necessary` (NEGATIVE bundle): zero
  compute capital feasible with capacity adequacy failing;
  all-idle aggregate labour exactly zero
  (`fixed_labour_overstates` at unit wage/income/disutility);
  `θ < γ` required allocation `(1 - γ / θ) * Y` negative.
  Each would-be derivation has a feasible counterexample;
  the invariant domain is necessary.

## Supplied, derived, not claimed

Supplied, as objects of audit: parameters and validity,
truncation, context path, capacities, labour and spending
levels in the boundary theorems. Derived: vacuity,
degeneracy, spending antitonicity, the supply interval and
its sufficiency fill, attainability characterisation,
crossing uniqueness, the domain-necessity exhibits. No clause
of `DateConsistency` is derived for arbitrary context or
state anywhere in this stage, and none is claimed.

Not claimed: any repair of Stage 1244 here, existence,
uniqueness, identification or viability, heterogeneous
operator technology or vector input-price formation (named
opens for the wave), metering truth, identity uniqueness in
the world, any number about a real economy.

## Imports and risks

Imports: Stage 1244 (hypothesis shape), Stage 1238
(feasibility), Stage 1242 (`ClearingContext`), Stage 1237
(state/parameters), Stage 1239 (`supplyBR_characterisation`,
firm-demand continuity), Stage 1169 (demand, spending,
limits), Stage 1167 (`Y` unfolding in the spending form),
Stage 1153 (`unitCostOp`), Stage 1137 (`unitCost`), Stage
1179 (`fixed_labour_overstates`). Named arguments on
section-implicit citations (`fixed_labour_overstates` type and
parameter implicits supplied by name).

Integrated in the library. Main fix-forward
spots: anonymous-constructor flattening through the
`FeasibleStates` definition and `supplyInterval` membership;
structure-update projection reduction in the two witnesses;
`set`-folded interval endpoints in the fill construction;
filter-sum rewrites in the interval sufficiency calc;
`Tendsto` congruence forms in the crossing limits;
instance-binder handling for the classical filter predicates.
Proofs are otherwise direct citations, elementary sum
arithmetic and `linarith`. No statement gaps known beyond
the named hypotheses.

## Priority 1 and 3 fix

Witnesses added. `crossing_price_unique_witness` applies the crossing lemma at concrete numbers. `attainability_characterised_witness` applies the attainability headline in the shared one-type economy. Status remains PARTIAL.

## Stricter audit fix

`consistency_domain_hs0_necessary` drops `hs0`. Validity holds. Goods capital is minus one. Zeroing compute capital stays infeasible. Status remains PARTIAL.

## Backfill check

Pair already present, checked by reading: witnesses
`crossing_price_unique_witness` and
`attainability_characterised_witness` apply their headlines by
name, and `consistency_domain_hs0_necessary` is the same-model
NEGATIVE dropping the named hypothesis `hs0`. No formal change
in this round. Corrected count: thirteen declarations (one
definition, twelve theorems), unchanged. Status remains
PARTIAL; no label upgrade. Not compiled in this round; CI is
the verdict.
