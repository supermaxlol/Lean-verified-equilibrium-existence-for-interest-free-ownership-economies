# Stage 1278 — StochasticFiniteCRRA

**Label: PARTIAL.** Finite states, finite types, general CRRA curvature,
existence of clearing state prices from choices, on a truncated domain
with the floor regime named in the conclusion.

## Walras sign check (on paper, before drafting)

Per-type demand is the argmax over `MaximumTheorem.budget M (ω i) q`, so
every selection satisfies `val q (c i) ≤ val q (ω i)`. Aggregate excess
demand `x = ∑ i, c i − ∑ i, ω i` therefore satisfies
`∑ s, q s * x s = ∑ i, (val q (c i) − val q (ω i)) ≤ 0` at simplex
prices — exactly the form the Gale–Nikaido–Debreu argument consumes, no
`(1, p, p, −1)` mismatch. Route: correspondence + Kakutani via the
auctioneer correspondence `priceAdjust x ×ˢ aggregateExcessDemand q` on
`priceSimplex ×ˢ excessBox`, using `FixedPointToolkit.kakutani_interface`
(Stage 1277) and `SetValuedGND.priceAdjust` nonempty/convex lemmas.
`SetValuedGND.setValued_gnd` is not applied directly: it needs the
correspondence on all prices, and extending aggregate demand off the
simplex breaks closed graph at `q = 0` (nearby budgets cut the box by a
fixed halfspace; lower hemicontinuity fails there). Brouwer on a
selection and Negishi weights were rejected at design time (selection
continuity fails at corners; Negishi proves efficiency of a supplied
allocation, not existence from choices).

## Declarations (23, each with `#print axioms`)

- `Economy`, `Valid`: kernel (Stage 1040 `StochasticEconomy.Stochastic`
  language), curvature `σ`, taste `θ`, endowments, utility, cap `M`,
  floor `qmin`; validity = positive curvature, interior taste, positive
  endowments, nonnegative cap, positive floor, utility continuous and
  quasiconcave on capped budgets. Structure fields each own line/type.
- `StatePriceDomain`, `statePriceDomain_geometry`: truncated simplex
  convex, compact, nonempty when `qmin ≤ 1 / card S`.
- `demandOf`, `demand_package`: per-type demand closed graph / nonempty
  / convex via `FixedPointToolkit.argmax_package`, budget legs from
  `MaximumTheorem.budget_closedGraph / budget_lhc / budget_compact /
  budget_nonempty`.
- `aggregateExcessDemand`, `excessBox`, `excessDemand_values`:
  nonempty, convex, contained in the compact convex box.
- `excessDemand_closedGraph`: product-box compactness across types plus
  per-type closed graph (sequential argument).
- `walras_inequality`: the sign check, proved.
- `stochastic_crra_equilibrium_exists` (main): clearing prices and
  selection `x s ≤ 0` everywhere, floor regime split in the conclusion
  (all prices above `qmin`, or some price at most `qmin`).
- `floor_not_binding_of_adequacy`: under the named supplied boundary
  adequacy condition, clearing prices exceed `qmin` everywhere.
- `complementary_slackness`: exact Walras value zero implies
  `q s * x s = 0` statewise. Budget exhaustion not claimed.
- `crraUtility`, `crraUtility_continuous`,
  `crraUtility_quasiconcaveOn_budget`, `concaveOn_sum`: expected shifted
  CRRA utility `∑ s, w s * utility σ (max (c s + 1) (1/2))` from
  `OwnershipCRRA.utility`, continuous everywhere and concave on the
  budget box at general `σ > 0` (log included). This discharges the
  utility fields of `Valid`; existence itself consumes only continuity
  and quasiconcavity, stated plainly.
- NEGATIVE `zero_price_no_extension`: Stage 1240
  `household_demand_no_zero_price_extension` +
  `demandBR_empty_full_taste` transported; floor and taste interiority
  are essential.
- NEGATIVE `existence_not_uniqueness`: two identical types, aggregate
  excess demand zero at uniform prices under two distinct splits
  `(4,0)/(0,4)` vs `(0,4)/(4,0)`. Aggregates pinned, splits free.
- `degenerate_kernel_regression`: identity kernel stochastic,
  expectation is evaluation. Log case is Stage 1196's, not re-proved.
- `witnessEconomy`, `crra_witness`: non-vacuity (below).

## Non-vacuity witness (numbers frozen at design time)

`S = Fin 2`, `I = Fin 1`, kernel constantly `1/2`
(`![![1/2,1/2],![1/2,1/2]]`), `σ = 2`, `θ = 1/4`, endowment `2` both
states, cap `M = 5`, floor `qmin = 1/4`, utility
`crraUtility 2 (fun _ => 1/2)`. `Valid` discharged field by field; main
theorem applied; uniform prices `(1/2, 1/2)` shown in
`StatePriceDomain (1/4)` (floor not binding); endowment bundle proved
demanded at uniform prices (utility `−(1/2)(1/(c₀+1) + 1/(c₁+1))`,
budget `c₀ + c₁ ≤ 4`, fraction bound `1/(c₀+1) + 1/(c₁+1) ≥ 2/3`), so
aggregate excess demand exactly `0` is exhibited.

## Supplied vs derived

Supplied: kernel, curvature/taste interiority, endowment positivity,
cap, price floor, utility continuity/quasiconcavity (CRRA instance
proved), boundary adequacy (floor-inessentiality leg only).
Derived: domain geometry, demand package, aggregate values/closed
graph, Walras, existence, slackness, NEGATIVEs, witness.

## Duplication check

Versus `StochasticExistence` (Negishi, supplied allocation) and Stage
1196 (restricted log core): existence here is from choices at general
curvature; neither existence theorem is cited as a leg. One lineage
only: `SetValuedGND` + `MaximumTheorem` through Stage 1277 interface;
duplicate GND copies (`ArrowDebreuGeneral`, `ArrowDebreuCapstone`,
`ConvexValuedProduction`, `ExactClearing`) not imported.

## Not claimed

Uniqueness; existence without cap `M` or floor `qmin`; infinite horizon
(Stage 1280); stationary-law pricing; welfare optimality; adequacy in
any economy beyond the exhibited witness prices; budget exhaustion.

## Risks (not compiled locally; CI compiles the integrated library)

Import oleans for the chain are not built in the local tree, so no local
compile was run. Main fix-forward spots: defeq between
`GEOverlap.priceSimplex` and `MaximumTheorem.simplex` membership in the
auctioneer subtype (`⟨z.1.1, z.2.1⟩`); `argmax_package` conclusion
matching `demandOf` by delta unfolding; sequential closed-graph
subsequence/tendsto plumbing (`tendsto_pi_nhds`, `Tendsto.congr`);
`Continuous.subtype_mk` form in the auctioneer closed graph; set-equality
`tauto` step; `decide +kernel` Fin 2 case splits; witness utility
algebra (`Real.rpow_neg_one`, fraction bound `nlinarith`);
unused-import lint if any import resolves only transitively (all seven
imports are used by qualified name). Manifest/lakefile/axiom-log entries
follow CI confirmation.

## Stricter audit fix

Old witness leg: uniform prices only. Symmetric bundle only.
New witness leg: distinct prices `![4 / 5, 1 / 5]`. Distinct demanded bundle `![3 / 2, 4]`.
The symmetric zero excess leg remains. It is labelled symmetric in the theorem doc.
Demand proof uses tangent bounds for `1 / (y + 1)`. Budget is `4 * y 0 + y 1 <= 10`.
Status remains PARTIAL. Truncated domain only. Adequacy remains supplied.

## Backfill pair

Check-first: `crra_witness` applied the headline by name, but
the existing NEGATIVEs are not on the witness economy dropping
one named validity hypothesis. Added
`stochastic_crra_equilibrium_exists_witness` (headline applied
by name at `witnessEconomy`) and
`stochastic_crra_NEGATIVE_dropping_hM` (same witness economy
with only the cap changed to `M = -1`, dropping the single
named hypothesis `hM : 0 ≤ E.M`; every other validity field
still holds, but capped budgets and demand are empty and the
headline conclusion fails). Additions only; label remains
PARTIAL, truncated domain only, adequacy remains supplied.
