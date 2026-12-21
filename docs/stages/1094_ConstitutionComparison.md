# Stage 1094: ConstitutionComparison (comparison of constitutions)

File: [`formal/ConstitutionComparison.lean`](../../formal/ConstitutionComparison.lean) (4 audited declarations; imports Mathlib, `GovernanceComparison`, `SupplyChainRisk`, `EnergyFundEquilibrium`, `ObsolescenceGap`). Not compiled in this backfill round; no CI verdict in evidence.

**Results.**

* `no_dominance` (NEGATIVE for a single best rule): raising the pooled share raises every holder's floor and lowers the proportional part. No payout rule wins on both.
* `ownership_vs_debt`: on the same supply chain, ownership payouts never exceed revenue and reach every link, while a debt shortfall pays the next creditor less than promised.
* `witness_ownership_vs_debt`: witness applying `ownership_vs_debt` by name on the chain with revenue `1`, ownership share `1 / 2` and debt payment `5`, shortfall at link `0`, every hypothesis checked; `ownership_vs_debt_NEGATIVE` drops the single named hypothesis `ha` (every share positive) in the same chain with share `0`, where the first downstream ownership payment is `0` and ownership does not reach every link.

**Built on.** Stage 1076 (`own_total_le`, `own_reaches`, `debt_cut_off`), used in `ownership_vs_debt`. Stage 1088's `mix_tradeoff` is imported (via `GovernanceComparison`) but not used; `no_dominance` is proved directly. Stage 817 (`debt_contrast_817`) and Stage 811 (`no_gap_811`, `gap_opens_811`) enter only as aliases.

Status: **PROVED**.

## Not claimed

A welfare ranking of whole constitutions. The three constitutions of the research brief belong to Programmes 2 and 5.
