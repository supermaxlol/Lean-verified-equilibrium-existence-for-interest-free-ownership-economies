# Stage 615 — ShareLawConvergence

Status: PARTIAL (aligned to the `formal/ShareLawConvergence.lean` file header; this note previously said PROVED)

File: [`formal/ShareLawConvergence.lean`](../../formal/ShareLawConvergence.lean). Axiom audits: 5 qualified `#print axioms` (`ShareLawConvergence.X_succ'`, `ShareLawConvergence.h_iter`, `ShareLawConvergence.converge`, `ShareLawConvergence.converge_witness`, `ShareLawConvergence.converge_NEGATIVE`); `evidence/axioms/ShareLawConvergence.txt` records only `propext`, `Classical.choice`, `Quot.sound` for each, no `sorryAx`.

It imports 614.

Forward share chain X (stage 531's path, `X_succ'`). Forward and backward averages are both Pⁿ F (`g_iter`,
`h_iter`), so they have the same law at every n without reversing time. `converge`: for every bounded continuous
f ≥ 0 and every start above the floor, ∫ f(Xₙ) dμ → ∫ f dπ, i.e. convergence in law to the unique stationary law.

With 612–615 the all-contribute share chain with i.i.d. states has, under the stated hypotheses:
a stationary law exists, is unique among floor-supported laws, and attracts starts above the floor.
No appeal to Diaconis–Freedman remains for this statement.
Limits (actual): the headline `converge` assumes `Bounds g e G ε D`, joint measurability
`Measurable (Φ g e)`, `Nonempty A`, reference and actual starts above the floor `ε / D` summing to
`1`, and tests convergence only against bounded continuous nonnegative test functions
(`f : (H → ℝ) →ᵇ ℝ≥0`) via Lebesgue integrals. Convergence for starts below the floor, for general
bounded measurable/real test functions, and any rate of convergence are not claimed in this stage.

## Update 2026-12-02 (release: module renamed)
The Lean module is renamed `ShareLawConvergence` (file `formal/ShareLawConvergence.lean`, namespace `ShareLawConvergence`).
The old name collided with the published stage-435 module `formal/ShareConvergence.lean`. Mathematics unchanged.

## Witness and NEGATIVE

Witness: `converge_witness`.
It uses the stage 613 witness chain.
The start has shares `3 / 4` and `1 / 4`.
The reference start has shares `1 / 2` and `1 / 2`.
Every headline hypothesis is checked. The headline is then applied.
The conclusion holds for every bounded continuous test function.

NEGATIVE: `converge_NEGATIVE`.
The contribution floor in `Bounds` is dropped.
Returns are `1` and contributions are `0`.
The forward chain stays at shares `3 / 4` and `1 / 4`.
The test integral stays at `3 / 4`.
The backward limit law from the reference start gives `1 / 2`.
So convergence to that law fails.
