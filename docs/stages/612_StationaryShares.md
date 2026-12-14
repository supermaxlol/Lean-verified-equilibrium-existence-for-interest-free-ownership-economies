# Stage 612 — StationaryShares

Status: PARTIAL

File: [`formal/StationaryShares.lean`](../../formal/StationaryShares.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 6 linter warnings, not errors).

It imports 610, 611.
Letac backward iteration for the all-contribute share chain. States a ∈ A with 0 ≤ g ≤ G, e ≥ ε > 0, ∑g+∑e ≤ D.

* `floor`, `Rb_floor`: one step lands above φ = ε/D; such shares are within ratio 1/φ².
* `Z_contract`, `Z_close`: backward compositions contract, |Z n ω x − Z n ω y| ≤ θ̄ⁿ(1/φ² − 1).
* `Z_cauchy`, `Z_tendsto`: the backward iterates converge geometrically on EVERY state path.
* `Zlim_indep`: the limit does not depend on the start. `Zlim_simplex`: it is a share vector above φ.
* `Zlim_fixed`: Zlim ω = F(ω 0)(Zlim (shift ω)).
* `Zlim_measurable`, `law_shift`: with a shift-invariant state law, law(Zlim) = law(Zlim ∘ shift).

The final sentence, that law(Zlim) is
invariant under one share step, uses independence of ω 0 from shift ω (product measure); that step is PROVED ON
PAPER only. Uniqueness of the stationary law and convergence in law from every start: PROVED ON PAPER from Z_close.
This replaces the appeal to Diaconis–Freedman by an explicit construction, except for the product-measure line.
