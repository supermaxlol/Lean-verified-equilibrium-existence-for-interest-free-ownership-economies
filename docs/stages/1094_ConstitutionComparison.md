# Stage 1094: ConstitutionComparison (comparison of constitutions)

File: [`formal/ConstitutionComparison.lean`](../../formal/ConstitutionComparison.lean) (2 audited declarations; imports Mathlib, `GovernanceComparison`, `SupplyChainRisk`, `EnergyFundEquilibrium`, `ObsolescenceGap`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `no_dominance` (NEGATIVE for a single best rule): raising the pooled share raises every holder's floor and lowers the proportional part. No payout rule wins on both.
* `ownership_vs_debt`: on the same supply chain, ownership payouts never exceed revenue and reach every link, while a debt shortfall pays the next creditor less than promised.

**Built on.** Stage 1076 (`own_total_le`, `own_reaches`, `debt_cut_off`), used in `ownership_vs_debt`. Stage 1088's `mix_tradeoff` is imported (via `GovernanceComparison`) but not used; `no_dominance` is proved directly. Stage 817 (`debt_contrast_817`) and Stage 811 (`no_gap_811`, `gap_opens_811`) enter only as aliases.

Status: **PROVED**.

## Not claimed

A welfare ranking of whole constitutions. The three constitutions of the research brief belong to Programmes 2 and 5.
