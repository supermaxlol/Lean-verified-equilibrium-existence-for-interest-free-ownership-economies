# Stage 488: a Kelly portfolio exists at every positive price vector

Status: PROVED

File: [`formal/KellyExistence.lean`](../../formal/KellyExistence.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 7 clean audits, no sorryAx).

## Setup
Stage 480 showed that a portfolio satisfying the Kelly (Kuhn–Tucker) conditions is optimal for a log
household when issue `j` pays `R s j ≥ 0` per unit in state `s`, and stage 483 used the structure
`Kelly`. Existence of such a portfolio was open. Assume `π s > 0`, `Σ π = 1`, `R s j ≥ 0`, every
state is covered (`∀ s, ∃ j, R s j > 0`), prices `q j > 0` and savings `S > 0`.

## Results
- `wealth_le`: every affordable portfolio has state wealth at most `M = Σ_s Σ_j R s j S/q_j + 1`.
- `wealth_floor`: an affordable portfolio with positive wealth and expected log utility at least that
  of the equal-spending portfolio `u⁰` has wealth at least `exp((EU(u⁰) − log M)/π_s)` in state `s`.
- `kelly_exists`: there is a portfolio satisfying `Kelly π R S q u` — nonnegative, full budget,
  positive wealth, `resv_j ≤ q_j` for all `j`, with equality where `u_j > 0`.
- `kelly_exists_optimal`: the same portfolio maximises expected log utility over all affordable
  portfolios with positive wealth (stage 483, `kelly_kkt_optimal`).

## Reading
The construction is a maximisation over a compact set, with the first-order conditions recovered by
perturbing along `u(1 − t/S) + t e_j/q_j`. That perturbation stays affordable and nonnegative for
`0 ≤ t ≤ S`, so no support condition on the portfolio is needed and corner solutions are covered.

## Open
- This is the household problem at given prices. Existence of the joint issue equilibrium with
  overlapping payoffs is a separate question, settled under common beliefs in stage 489.
- Utilities other than log.

## Witness/NEGATIVE backfill
- `kelly_exists_optimal_witness`: beliefs `![1/2, 1/2]`, payoffs `![![1, 3], ![1, 0]]`, prices `![1, 1]`, savings `4`; all hypotheses checked and `kelly_exists_optimal` applied.
- `kelly_exists_optimal_NEGATIVE`: same beliefs/prices/savings with named hypothesis `hcov` dropped by zeroing state `1`'s payoffs (`R = ![![1, 3], ![0, 0]]`, nonnegativity retained); state-`1` wealth is `0` for every portfolio, so no `Kelly` portfolio exists.
- Composition: `kelly_exists_optimal` composes `kelly_exists` with stage-483 `kelly_kkt_optimal`. Joint equilibrium existence is stage 489/490; non-log utility remains OPEN.
