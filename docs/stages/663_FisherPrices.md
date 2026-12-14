# Stage 663: unique equilibrium prices in the mixed market (closes 662's open item)

Status: PROVED

File: [`formal/FisherPrices.lean`](../../formal/FisherPrices.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 6 linter warnings, not errors).

This covers any certainty equivalents satisfying stage 661's `CE` (continuous, homogeneous, supergradients, directional derivatives at positive value) that are also concave. That includes risk-neutral and CRRA households with different beliefs in one market.

- **(i) `swap`.** If (x, q) and (x', q') are equilibria, then (x', q) is also an equilibrium. Values agree by 662. Then `ratio_le` gives q·x'_k ≥ B_k, and summing with clearing forces equality everywhere.
- **(ii) `price_pin`.** If x_kj > 0, then q_j = B_k g_k(x_k)_j / M_k(x_k).
  - Move spending along d = e_j − (q_j/B_k) x_k. This keeps the budget fixed and, for small steps of either sign, keeps holdings nonnegative.
  - So 0 is a local maximum and the derivative vanishes. Euler's identity finishes the proof.
- **(iii) `prices_unique`.** Prices are a function of the allocation by (ii), and both q and q' support x' by (i). So q = q'.

**Not claimed:** uniqueness of the allocation, which fails when households are identical.
