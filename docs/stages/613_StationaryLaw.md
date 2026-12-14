# Stage 613 — StationaryLaw

Status: PROVED

File: [`formal/StationaryLaw.lean`](../../formal/StationaryLaw.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 2 linter warnings, not errors).

It imports 612 and
`Mathlib.Probability.Independence.InfinitePi`.

i.i.d. states with law ν, sequence law μ = infinitePi (fun _ ↦ ν); Φ(a, z) = next z (g a) (e a), assumed measurable.

* `shift_preserves`: μ.map shift = μ (Mathlib `map_infinitePi_infinitePi_of_inj`, f = Nat.succ).
* `head_indep_shift`: ω 0 ⟂ shift ω (Mathlib `iIndepFun.indepFun_set` on {0}, {n | 0 < n}).
* `Z_measurable`: backward iterates measurable (induction).
* `stationary`: π := μ.map Zlim satisfies π = (ν ⊗ π).map Φ, i.e. π is a stationary law of the share chain.

This closes the product-measure step left on paper in 612. Existence of a stationary
law for the all-contribute share chain with i.i.d. states is therefore no longer paper-only. Still PROVED ON PAPER
only: uniqueness of the stationary law and convergence in law from every start (coupling via 612 `Z_close`).
