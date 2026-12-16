# Stage 615 — ShareLawConvergence

Status: PROVED

File: [`formal/ShareLawConvergence.lean`](../../formal/ShareLawConvergence.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 2 linter warnings, not errors).

It imports 614.

Forward share chain X (stage 531's path, `X_succ'`). Forward and backward averages are both Pⁿ F (`g_iter`,
`h_iter`), so they have the same law at every n without reversing time. `converge`: for every bounded continuous
f ≥ 0 and every start above the floor, ∫ f(Xₙ) dμ → ∫ f dπ, i.e. convergence in law to the unique stationary law.

With 612–615 the all-contribute share chain with i.i.d. states is CLOSED: a stationary law exists,
is unique, and attracts every start. No appeal to Diaconis–Freedman remains.

## Update 2026-12-02 (release: module renamed)
The Lean module is renamed `ShareLawConvergence` (file `formal/ShareLawConvergence.lean`, namespace `ShareLawConvergence`).
The old name collided with the published stage-435 module `formal/ShareConvergence.lean`. Mathematics unchanged.
