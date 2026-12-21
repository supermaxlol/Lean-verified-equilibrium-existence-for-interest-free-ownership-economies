# Stage 1276 — InfiniteCapstone

**Label: PARTIAL.** Milestones 2 + 5 assembly: ownership limit
on the infinite derived-context path in one named regime, every
remaining assumption listed. Integrated in v2.31, compiled in the library; CI is the
integrated library build (no local oleans for the formal modules).
Manifest, lakefile and axiom-log entries follow CI
confirmation.

## Regime choice

Grant regime: constant issuance `γ > 0`, constant rule
`lam < 1` along the path, identification
`par.κ = weightsOf par` (Stage 1249/1257 modelling choice).
Shares converge to the unique interior stationary split with
floor `(1 - lam) * γ / card I / (1 + γ)` (Stage 1259
`limit_grant_interior`), identified with the Stage 1273
stationary shares by uniqueness of limits against the Stage
1274 share convergence. The incompatible `lam = 1`
concentration limit is a boundary leg, not conjoined.

The two regime hypotheses are leg hypotheses, not
`InfiniteAssumptions` fields: the landed stationary witness
selection has zero issuance and the existential witness form
does not expose `κ` values, so the ownership leg cannot be
instantiated at the witness economy. It is evaluated in
`acceptance_tests_m5` at the Stage 1259 numbers (floor
`1/20`). This is the one place the witness table is incomplete
by construction, and it is named in the module header rather
than hidden.

## Declarations (8)

- `InfiniteAssumptions` — supplied primitives: parameters,
  validity, menu, domain bounds with positive floors, Stage
  1273 stationary point, Stage 1274 basin. Basin clauses
  (monotonicity, crossing, continuity, gap clauses, eventual
  governance constancy) are supplied, unproved at general
  parameters. Good-set closure does not enter: the basin path
  is already a derived-step path in the domain.
- `basinEquilibrium` — basin path as Stage 1271
  `InfiniteEndogenousEquilibrium`; clearing per date by Stage
  1255 `derived_clearing` at unit cost.
- `basin_shares_eq_sharePath` — regime matching: path shares
  equal the Stage 1181/1259 share path under constant
  `(γ, lam)` and the `κ` identification, by induction on the
  share component of the derived step. The one new proof step;
  assembly otherwise.
- `infinite_capstone` (headline) — per-date `DateConsistency`
  and clearing (1271), derived TVC and fundamental claim value
  under the named pricing hypothesis (1272), projection
  convergence with eventually constant constitution/access
  (1274), grant-regime ownership limit identified with
  stationary shares (1259), forever-viability iff cumulative
  criterion and exact reserve quantified over budgets (1275;
  budget-to-stocks joining not asserted), finite restriction
  (1271).
- `acceptance_tests_m5` — evaluated witness leg per stage
  1271–1275 plus M2 floor leg, each cited from that stage's
  witness.
- `boundaries_m5` (NEGATIVE) — not uniform (1271), bubble
  without TVC at `β = 1/2` (1272), clearing ≠ convergence
  two-cycle (1274), upkeep shock kills forever (1275),
  `lam = 1` concentration (1259), viability ≠ welfare (1204),
  vote cap ≠ share bound (1263 exhibit).
- `capstone_regressions` — finite restriction to Stage 1256
  object; Stage 1021 existence/uniqueness as separate-economy
  leg (no identification map asserted, per Stage 1271 gap);
  constant rent/upkeep witness viable forever (1275).
- `infinite_capstone_witness` — non-vacuity, below.

## Hypothesis table (witness)

| Hypothesis | Witness value | Verification |
|---|---|---|
| `par`, `V : ParamsValid par` | Stage 1273 witness economy (`Fin 1` types) | `stationary_witness` |
| `menu`, `b` | witness menu/bounds | `stationary_witness` |
| `hbK : 0 < b.Kmin`, `hbKc : 0 ≤ b.Kcmin` | as landed | `stationary_witness` components |
| `st : StationaryIntegrated` | `L = 1/4`, `K = Kc = 1`, compute qty `1`, output `4` | `stationary_witness` |
| `B : Basin` | constant path at `st.sStar`, `alloc ≡ δ`, `q = 1 - δ` | constructed as in Stage 1274 `convergence_witness` |
| constant `γ > 0`, `lam < 1` along path | **not instantiated** (witness issuance zero) | evaluated separately: `acceptance_tests_m5` floor leg (1259) |
| `par.κ = weightsOf par` | **not exposed** by existential witness | named leg hypothesis; Stage 1263 assumption form |

Evaluated headline legs at the witness: `K → 1`, `Kc → 1`,
household TVC every type, price identically unit cost, finite
restriction every horizon.

## Risks for CI

- `basin_shares_eq_sharePath`: `rw [hx, ih]` then `rfl` —
  share projection defeq (`toDynamicState.x` vs `.x`) and
  `pathK`/`sharePath` definitional unfolding at `t + 1`.
- Anonymous-constructor flattening in the headline `refine`
  (21-component conjunction) and witness destructuring.
- `Tendsto.congr` direction in the ownership limit transfer.
- Simplex extraction `(A.B.inDomain 0).2.2.2.2.2.1` component
  index into `InvariantStates`.
- Named arguments: `viable_forever_iff_cumulative (I := I')`,
  `bubble_without_tvc (β :=) (p0 :=)`,
  `clearing_not_convergence_integrated (δc :=) (Kcstar :=)
  (Kc0 :=) (M :=)`, `exists_unique` full named set,
  `boundaries_m2 (I := Fin 3) (κ := Fin 1) (J := Fin 1)`.
- Witness basin construction copied from Stage 1274
  `convergence_witness` proof pattern; `show` defeq forms for
  `reducedMap` at constant allocation.
- Unused-import lint: all eight imports cited by qualified
  name (`OwnershipCapstone.boundaries_m2`,
  `InfiniteEquilibrium.exists_unique`/`InfEq` included).

## Priority 1 and 3 fix

Nonconstant component witness added. `infinite_capstone_nonconstant_component_witness` cites the Stage 1274 gap witness. A nonconstant full basin path remains OPEN. The capstone witness still uses a constant basin. Status remains PARTIAL.

## Stricter audit fix

The capstone witness uses the nonconstant basin.
Cash varies there. The allocation rule varies there.
Goods capital stays constant.
`infinite_capstone_nonconstant_basin_witness` exports this.
Ownership is OPEN at the witness.
The grant regime is not instantiated there.
Status remains PARTIAL.

## Backfill pair

Check-first: the existing witness applied `infinite_capstone`
by name, but `boundaries_m5` is a bundle of cited boundaries,
not a same-model NEGATIVE dropping one named hypothesis.
Added `infinite_capstone_backfill_witness` (headline applied
by name at the nonconstant-basin package; capital and cash
convergence exported; ownership still OPEN at the witness,
grant regime not instantiated there) and
`infinite_capstone_NEGATIVE_dropping_hlam1` (same issuance
`γ = 1 / 4`, weights and initial shares as the Stage 1259
witness leg; only the named hypothesis `hlam1 : lam < 1`
dropped, at `lam = 1` ownership concentrates, share `0` tends
to zero, and no limit split carries the interior floor
`1 / 20`). Additions only; label remains PARTIAL.
