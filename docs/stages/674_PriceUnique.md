# Stage 674: unique holdings and unique prices for strictly quasi-concave values (662's open item)

Status: PARTIAL

File: [`formal/PriceUnique.lean`](../../formal/PriceUnique.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

Stage 662 showed that every equilibrium of the 659/661 Fisher markets gives each household the same certainty equivalent. Prices were proved unique only in the risk-neutral (linear) case, and holdings were not claimed unique.

- **(i) `holdings_unique`.** Suppose each M_k is concave, homogeneous of degree one, and strictly quasi-concave between distinct holdings of equal positive value (`StrictQC`). Then all equilibria have the same holdings.
  - Values agree (662).
  - If one household's holdings differed, the midpoint allocation would be feasible, weakly better for everyone and strictly better for that household.
  - That would beat the Eisenberg–Gale maximum, which every equilibrium attains (662 `eqm_maximises`).
- **(ii) `deriv_eq_of_le`.** If φ has derivative D at 0 and φ(t) − φ(0) ≤ t·c near 0, then D = c (local minimum of φ(0) + tc − φ(t)).
- **(iii) `price_formula`.** If M_k has partial derivatives at holdings with z_j > 0, then at every equilibrium q_j = B_k·∂_j M_k(x_k)/M_k(x_k) for any household k that holds issue j.
  - Proof: 662's `ratio_le` along x_k ± t·e_j (budgets bind), then (ii).
- **(iv) `prices_unique`.** Every issue is held by someone (supplies clear), so (i) and (iii) give the same prices in all equilibria.

**CRRA (on paper).** Take M(z) = (Σ_s π_s (Rz)_s^(1−δ))^(1/(1−δ)) with δ > 0, all π_s > 0 and payoff columns independent (516's `hinj`).
- M is concave, homogeneous, and differentiable where Rz > 0.
- M is strictly quasi-concave in the sense above:
  - z ≠ w with equal value cannot have Rz, Rw proportional (homogeneity and injectivity);
  - the CES aggregator is strictly concave off rays.
- So CRRA Fisher markets with independent payoffs have unique holdings and unique prices.

**Not claimed:**
- A Lean proof that CRRA satisfies `StrictQC`.
- The linear case. There holdings need not be unique; prices are unique by 662.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 675: on-paper step removed.
- Nothing in this note stays OPEN.
