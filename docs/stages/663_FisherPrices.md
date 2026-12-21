# Stage 663: unique equilibrium prices in the mixed market (closes 662's open item)

Status: PROVED ON PAPER (aligned to the `formal/FisherPrices.lean` file header, which says "PROVED ON PAPER, Lean draft compiled in the library"; this note previously said PROVED — label mismatch flagged)

File: [`formal/FisherPrices.lean`](../../formal/FisherPrices.lean). Axiom audits: 4 qualified `#print axioms` (`FisherPrices.swap`, `FisherPrices.prices_unique`, `FisherPrices.prices_unique_witness`, `FisherPrices.prices_unique_hM_drop_NEGATIVE`); `evidence/axioms/FisherPrices.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

This covers any certainty equivalents satisfying stage 661's `CE` (continuous, homogeneous, supergradients, directional derivatives at positive value) that are also concave. That includes risk-neutral and CRRA households with different beliefs in one market.

- **(i) `swap`.** If (x, q) and (x', q') are equilibria, then (x', q) is also an equilibrium. Values agree by 662. Then `ratio_le` gives q·x'_k ≥ B_k, and summing with clearing forces equality everywhere.
- **(ii) `price_pin`.** If x_kj > 0, then q_j = B_k g_k(x_k)_j / M_k(x_k).
  - Move spending along d = e_j − (q_j/B_k) x_k. This keeps the budget fixed and, for small steps of either sign, keeps holdings nonnegative.
  - So 0 is a local maximum and the derivative vanishes. Euler's identity finishes the proof.
- **(iii) `prices_unique`.** Prices are a function of the allocation by (ii), and both q and q' support x' by (i). So q = q'.

**Not claimed:** uniqueness of the allocation, which fails when households are identical.

Limits (actual): `prices_unique` assumes stage 661's full `CE` structure `hM` (including supergradients and directional derivatives at positive value), concavity `hconc`, positive budgets `hB`, and two full equilibria. Allocation uniqueness is not claimed and fails with identical households.

## Witness and NEGATIVE

`prices_unique_witness`: one household, one issue, linear `M k z = z 0`, `g = 1`, `B = 1`, `x = 1`, `q = q' = 1`, reusing stage 661's `linearCE`; `prices_unique` applied by name. `prices_unique_hM_drop_NEGATIVE`: two households, two issues, concave `M k z = min (z 0) (z 1)`, `B = 1`, `x k j = 1/2`, equilibria at both `q = (1, 1)` and `q' = (1/2, 3/2)`; concavity, `hB` and both equilibria retained, `hM : CE M g` dropped (for `g = 0` the supergradient field fails), and `q ≠ q'`. The NEGATIVE drops `CE` for the stated `g = 0`; it does not show that no `g` makes `min` a `CE` certainty equivalent.
