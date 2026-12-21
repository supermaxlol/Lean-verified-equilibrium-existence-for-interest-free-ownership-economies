# Stage 666: uniqueness of the portfolio in stage 660 (closes 660's "only saving is unique")

Status: PARTIAL (aligned to the `formal/PortfolioUnique.lean` file header, which says PARTIAL; this note previously said PROVED — label mismatch flagged)

File: [`formal/PortfolioUnique.lean`](../../formal/PortfolioUnique.lean). Axiom audits: 6 qualified `#print axioms` (`PortfolioUnique.L_strict`, `PortfolioUnique.Llog_strict`, `PortfolioUnique.wealth_unique`, `PortfolioUnique.portfolio_unique`, `PortfolioUnique.portfolio_unique_witness`, `PortfolioUnique.portfolio_unique_hinj_drop_NEGATIVE`); `evidence/axioms/PortfolioUnique.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 4, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile verdict was obtained in the backfill round.

Setting (stage 660): holdings z ≥ 0 with q·z < y maximise log(y − q·z) + γ L(Rz + τ). Here L is the log of the CRRA certainty equivalent (ρ < 1, ρ ≠ 0), or Σ π log w in the log case.

- **(i) `rpow_strict_neg`.** w ↦ w^ρ is strictly convex on (0, ∞) for ρ < 0. This follows from strict concavity of log together with exp.
- **(ii) `L_strict`, `Llog_strict`.** With every state probability positive, L is strictly concave on positive state wealth.
  - If the two certainty equivalents differ, strict concavity of log on top of M's concavity bound gives the strict inequality.
  - If they are equal, then S = Σ π w^ρ is equal at both points. S is strictly convex (ρ < 0) or strictly concave (0 < ρ < 1), so the mix strictly raises M.
- **(iii) `wealth_unique`.** For any strictly concave L and γ > 0, every optimal portfolio gives the same state wealth Rz + τ. The proof is a midpoint argument plus 660's `saving_unique`.
- **(iv) `portfolio_unique`.** If no issue is redundant (Rz = Rz' forces z = z'), the portfolio itself is unique.

**Not claimed:** with redundant issues, only state wealth (all that matters for payoffs) is pinned down, not the holdings.

Limits (actual): `portfolio_unique` assumes a strictly concave `Lf`, `γ > 0`, `R ≥ 0`, `τ > 0`, no redundant issues (`hinj`), and two feasible portfolios already known optimal; existence of an optimum is stage 660's, not proved here. `L_strict` needs `ρ < 1`, `ρ ≠ 0` and every state probability positive; `Llog_strict` is the log case. With redundant issues only state wealth is pinned down, not holdings.

## Witness and NEGATIVE

`portfolio_unique_witness`: one state and one issue (`Fin 1`), log `Lf` via `Llog_strict`, `γ = 1`, `y = 2`, `q = R = τ = 1`, interior optimum `z = 1/2` (optimality from `(2 - t)(t + 1) ≤ 9/4`); `portfolio_unique` applied by name. `portfolio_unique_hinj_drop_NEGATIVE`: same state and parameters with two redundant issues (`Fin 2`, `R = 1` for both); strict concavity, `hγ`, `hR`, `hτ`, feasibility and optimality of both `![1/2, 0]` and `![0, 1/2]` retained, `hinj` dropped, and the two optimal portfolios differ.
