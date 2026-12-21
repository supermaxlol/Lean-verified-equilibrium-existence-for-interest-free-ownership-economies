# Stage 1041: MarkovShocks (Markov productivity and depreciation shocks)

File: [`formal/MarkovShocks.lean`](../../formal/MarkovShocks.lean) (16 audited declarations; imports Mathlib, `StochasticEconomy`, `MarkovGrowth`, `MarkovCoeff`, `LogMarkov`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

A two-state shock moves productivity and depreciation together. The economy leaves the good state with probability `p` and returns with probability `q`.

**Results.**

* `two_state_stochastic`: the shock is a Markov kernel of Stage 1040.
* `stationary`, `stationary_unique`: `q / (p + q)` is the unique stationary good-state probability when `p + q > 0`.
* `iterate_gap`, `converges`: the gap shrinks by `1 - p - q` each period, so the law converges from every start when `0 < p + q < 2`.
* `stationary_mean`: the stationary mean of any shocked quantity is `(q a + p b) / (p + q)`.
* `no_convergence_flip` (NEGATIVE): with `p = q = 1` the law flips forever.

* `stationary_mean_persistence_composition`: `stationary_mean` composed with Stage 449's `persistence_449`, applied in the proof (not merely cited); witness at `p = q = 1 / 2`, `a = 2`, `b = 0`; NEGATIVE drops `0 < p + q` (`p = q = 0`) and the mean formula fails. PARTIAL integration: `markov_coeff_733` and `log_markov_732` remain aliases not used in proofs.

**Built on.** Stage 449 (`persistence_449`), Stage 733 (`markov_coeff_733`), Stage 732 (`log_markov_732`).

Status: the formal header states no PROVED/PARTIAL label (two states only; more states and
continuous laws not claimed; `no_convergence_flip` is labelled NEGATIVE in the header).
Label mismatch flagged: this note previously said **PROVED**, which has no counterpart in
the formal header; no label is upgraded or asserted beyond the header.

Backfill: `witness_converges` applies `converges` by name at `p = q = 1/2`, `x = 0`.
NEGATIVE `converges_NEGATIVE_dropping_h2` drops the named hypothesis `h2` (`p + q < 2`) at
the same start `x = 0` with `p = q = 1` (`h0` still holds): no limit exists, by
`no_convergence_flip`. Flagged: the pre-existing
`stationary_mean_persistence_composition_NEGATIVE` relies on a division-by-zero mechanism
(`p = q = 0`, formula side `0 / 0`); it is left unchanged but is not counted as a valid
NEGATIVE for this backfill, which is why the `converges` pair above was added.

## Not claimed

More than two states, or continuous shocks.
