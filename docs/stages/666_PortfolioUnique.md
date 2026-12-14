# Stage 666: uniqueness of the portfolio in stage 660 (closes 660's "only saving is unique")

Status: PROVED

File: [`formal/PortfolioUnique.lean`](../../formal/PortfolioUnique.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 5 linter warnings, not errors).

Setting (stage 660): holdings z ≥ 0 with q·z < y maximise log(y − q·z) + γ L(Rz + τ). Here L is the log of the CRRA certainty equivalent (ρ < 1, ρ ≠ 0), or Σ π log w in the log case.

- **(i) `rpow_strict_neg`.** w ↦ w^ρ is strictly convex on (0, ∞) for ρ < 0. This follows from strict concavity of log together with exp.
- **(ii) `L_strict`, `Llog_strict`.** With every state probability positive, L is strictly concave on positive state wealth.
  - If the two certainty equivalents differ, strict concavity of log on top of M's concavity bound gives the strict inequality.
  - If they are equal, then S = Σ π w^ρ is equal at both points. S is strictly convex (ρ < 0) or strictly concave (0 < ρ < 1), so the mix strictly raises M.
- **(iii) `wealth_unique`.** For any strictly concave L and γ > 0, every optimal portfolio gives the same state wealth Rz + τ. The proof is a midpoint argument plus 660's `saving_unique`.
- **(iv) `portfolio_unique`.** If no issue is redundant (Rz = Rz' forces z = z'), the portfolio itself is unique.

**Not claimed:** with redundant issues, only state wealth (all that matters for payoffs) is pinned down, not the holdings.
