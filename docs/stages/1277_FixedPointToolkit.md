# Stage 1277: FixedPointToolkit

**Label: PARTIAL** (interface, not new mathematics). 9 declarations:
`brouwer_interface`, `kakutani_interface`, `gnd_interface`,
`closedGraph_prod`, `closedGraph_sum`, `argmax_package`, `escapeCorr`,
NEGATIVE `closedGraph_not_hemicontinuity`, `toolkit_witness`.
`#print axioms` on each. Shehzad header, Results / Built on / Status /
Not claimed doc, no sorry/admit, no variable named λ, no AI/tool
mentions. Not compiled -- CI compiles the integrated library; per design this
stage should be pushed alone first to verify dependency imports in a
fresh file before Stage 1278 is drafted against it.

## What it does

The toolkit audit settled the roadmap's question: no prerequisite
fixed-point stage is needed. Brouwer and Kakutani exist via the pinned
external dependency (not Mathlib, which has none of Brouwer / Kakutani /
Schauder), already in routine repo use with wrappers
`GEOverlap.simplex_kakutani`, `SetValuedGND.setValued_gnd`,
`MaximumTheorem.argmax_closedGraph / nonempty / convex`. This stage is
the thin interface: single citation point for Stages 1278 and 1285.

- `brouwer_interface` / `kakutani_interface`: restatements with domain
  hypotheses named `hcvx hcmpct hne`, one-line citations. Signatures
  transcribed from the dependency source in `.lake/packages` and
  cross-checked against landed call sites (e.g. `ConsumptionFloor`
  `brouwer_fixed_point B hB hBc hBn f`, `SetValuedGND`
  `kakutani_fixed_point D hDcvx hDcmp hDne Φ hΦcg hΦval`).
- `gnd_interface`: `SetValuedGND.setValued_gnd` restated so the Walras
  form Stage 1278 must match is visible beside the raw theorems (Wave
  10 lesson: Stage 1243 weights `(1, p, p, -1)` did not match the
  simplex shape).
- `closedGraph_prod`: product of closed-graph correspondences has
  closed graph, by preimage under the two projection maps.
- `closedGraph_sum`: sum correspondence has closed graph **given
  compact containment of one summand's values** — a real hypothesis,
  stated as such; without it summands escape in opposite directions.
  Sequential proof via `IsCompact.tendsto_subseq`. This compactness
  condition is a strengthening relative to the design sketch, which
  did not name it; Stage 1278's truncated domain supplies it.
- `argmax_package`: bundled maximum theorem (closed graph + nonempty +
  convex values) citing `MaximumTheorem` lemmas; signatures checked
  against `formal/MaximumTheorem.lean` lines 33–84.
- NEGATIVE `closedGraph_not_hemicontinuity`: `escapeCorr x = {x⁻¹}`
  (`{0}` at 0) has closed graph but is not upper hemicontinuous at 0.
  Closed-graph proof is sequential, using `(u n).1 = ((u n).2)⁻¹`
  pointwise to force the limit; non-hemicontinuity via
  `upperHemicontinuousAt_iff`, neighbourhood `Set.Iio 1`,
  `subset_of_mem_nhdsSet`. Approximate fixed points are recorded in the
  doc as not clearing; no approximate statement is used.
- `toolkit_witness` (non-vacuity): identity map on
  `GEOverlap.priceSimplex (Fin 2)` (Brouwer), constant correspondence
  at the simplex (Kakutani via `GEOverlap.simplex_kakutani`, signature
  checked in root `GEOverlap.lean` lines 68–74), product and sum
  assembly on constant correspondences, argmax package for the zero
  objective over `Set.Icc 0 1`. All hypotheses discharged explicitly.

## Lineage record

Single lineage for Milestone 6: `SetValuedGND` + `MaximumTheorem`
through this interface. Duplicate-copy files not to import:
`ArrowDebreuGeneral`, `ArrowDebreuCapstone`, `ConvexValuedProduction`,
`ExactClearing`. One route per file; Stage 1278 takes correspondence +
Kakutani (best responses set-valued at corners, Stages 1183/1240).

## Supplied vs derived

Supplied: both fixed-point theorems, `closedGraph`, price-simplex
facts, GND, maximum theorem. Derived: assembly lemmas, NEGATIVE
exhibit, witness. Not claimed: Schauder/infinite-dimensional fixed
points, any `closedGraph`↔hemicontinuity bridge beyond the NEGATIVE,
uniqueness, approximate clearing, anything about the stochastic CRRA
economy itself (Stage 1278).

## Risks for CI

- `closedGraph` is the dependency's unqualified def; `show IsClosed …`
  and dot-notation `hΦ.mem_of_tendsto` rely on defeq unfolding to
  `IsClosed {z | z.2 ∈ f z.1}` (landed `SetValuedGND` does the same
  `show`, so precedent exists).
- `IsClosed.preimage` argument order (continuity first) — patched to
  explicit form after checking Mathlib source.
- `IsCompact.tendsto_subseq` component order and
  `hφmono.tendsto_atTop`; `hxlim.prodMk_nhds` naming.
- `ContinuousMap.id _` as the Brouwer self-map; `GEOverlap` root-module
  import from a `formal/` file (precedent: `SetValuedGND` imports it).
- `upperHemicontinuousAt_iff` / `IsOpen.mem_nhdsSet` /
  `subset_of_mem_nhdsSet` names verified in Mathlib source;
  `Metric.eventually_nhds_iff` shape.
- Unused-import lint: all five imports used by qualified name or
  theorem citation (`MaximumTheorem.argmax`, `SetValuedGND.setValued_gnd`,
  `GEOverlap.*`, dependency theorems).

## Priority 1 and 3 fix

Witness strengthened. `toolkit_witness` no longer uses an existence reflexivity leg. It gives a Brouwer fixed point. It also gives the simplex sum. Status remains PARTIAL.

## Stricter audit fix

Old witness: identity Brouwer leg. Constant Kakutani leg. Zero objective argmax leg.
New witness: swap map Brouwer leg. Fixed point is `![1 / 2, 1 / 2]`. Swap is not identity.
Singleton swap Kakutani leg. Membership selects the same point.
Bounded excess GND leg. Clearing selects the same point.
Argmax objective is `-(x - 1 / 2) ^ 2`. Only maximiser is `1 / 2`.
New declarations: `swapVec`, `swapVec_continuous`, `swapVec_mem`, `swapSimplex`, `swapCorr`, `gndDiff`, `gndExcess`.
Status remains PARTIAL. Interface only. No Schauder claim.

## Backfill pair

Check-first: `toolkit_witness` applied the interface theorems
by name, but `closedGraph_not_hemicontinuity` is not a
same-model NEGATIVE dropping one named hypothesis of a
headline interface. Added `brouwer_interface_witness`
(`brouwer_interface` applied by name to the swap map; fixed
point `![1 / 2, 1 / 2]`, swap not identity) and
`brouwer_NEGATIVE_dropping_hcvx` (same swap map on the
two-point set `{![1, 0], ![0, 1]}`; compact and nonempty, so
`hcmpct` and `hne` hold, only the named hypothesis
`hcvx : Convex ℝ s` dropped; no fixed point). Additions only;
label remains PARTIAL, interface only, no Schauder claim.
