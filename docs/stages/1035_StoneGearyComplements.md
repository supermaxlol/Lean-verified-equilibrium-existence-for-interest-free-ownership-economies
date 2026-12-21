# Stage 1035: StoneGearyComplements (gross complements beyond CES)

File: [`formal/StoneGearyComplements.lean`](../../formal/StoneGearyComplements.lean) (24 audited declarations; imports Mathlib, `CESComplementsUnique`, `GrossSubstitutes`). Backfill status: **not compiled** in this round; no CI verdict in evidence for the added declarations.

Stage 870 (`CESGrossSubstitutesBoundary`) derived gross substitutes from CES preferences for
`σ ≥ 1` and showed that it fails for every `σ < 1`, with three equilibria at `σ = 1/3` in an
exchange economy. In the multi-issue model (Stage 414, fixed wealth `W`) Stages 471 and 482 proved
uniqueness for CES complements `0 < σ < 1` without gross substitutes, and Stage 471 found two
equilibria at the Leontief limit `σ = 0`. All of these are CES. This stage takes a demand system
outside CES, the linear expenditure system (Stone-Geary), in which issues are strict gross
complements.

**Setting.** Issue `j` has price `q_j > 0` and supply `min (θ_j q_j) K_j` (Stage 414). A
household with wealth `W` first buys subsistence amounts `γ_j ≥ 0` and spends the rest
`rest = W - Σ q_k γ_k` in shares `β_j ≥ 0`. Demand is
`lesDemand j = γ_j + β_j rest / q_j`. An equilibrium (`LESEq`) is a Stage 414 equilibrium
(`MultiJoint`) for this demand with `rest ≥ 0`.

**Demand.**

* `les_spending`: with `Σ β = 1`, spending on all issues is `W`.
* `les_cobb_douglas`: with no subsistence (`γ = 0`) it is CES demand at `σ = 1`.
* `les_gross_complements`: a higher price of another issue with `γ_k > 0` strictly lowers demand
  for issue `j`. `les_not_grossSub`: so the excess demand fails Stage 842's gross-substitutes
  condition, the condition that Stage 870 derives only for `σ ≥ 1`.

**Uniqueness and existence.**

* `les_unique`: if subsistence lies strictly inside capacity (`γ_j < K_j` for every `j`), there is
  at most one equilibrium. The argument is Stage 471's: at an equilibrium
  `q_j (s_j(q_j) - γ_j) = β_j rest`, the left side is strictly increasing where it is
  nonnegative (`H_lt`), and a larger `rest` would raise every price and so lower `rest`.
* `les_exists`: with `γ_j > 0`, `γ_j < K_j`, `Σ β = 1` and `Σ γ_j² / θ_j ≤ W`, an equilibrium
  exists. The proof applies Stage 414's `multi_issue_exists` to an extended demand that rations
  subsistence when `rest < 0`, and shows (`ext_regime`) that no equilibrium lies in that region.
* `les_exists_unique`: under these conditions there is exactly one equilibrium.

**Boundary.** `les_two_equilibria` (**NEGATIVE** when `γ_j = K_j`): with `θ = K = γ = 1`,
`β = 1/2` and `W = 3`, both `q = (1, 2)` and `q = (2, 1)` are equilibria. Subsistence uses all
capacity, `rest = 0`, and only `Σ q` is pinned down. `leontief_bridge`: these are exactly the two
equilibria of Stage 471's perfect-complements example (`leontief_two_equilibria`). So the
condition `γ_j < K_j` cannot be dropped, and it marks where this non-CES system meets the Leontief
limit.

So gross complements do not break uniqueness in the issue model beyond CES either. What matters is
that wealth `W` is fixed and that subsistence leaves room inside capacity. Stage 870's multiplicity
arises in an exchange economy where income moves with prices.

**Backfill.** `witness_1035` applies `les_exists_unique` by name with two issues, `θ = 1`,
`K = 2`, `W = 3`, `β = 1/2`, `γ = 1`. `negative_1035_drop_hγK` drops the named hypothesis
`hγK : ∀ j, γ j < K j` at `K = 1 = γ`: two distinct equilibria, so uniqueness fails.
Qualified `#print axioms` added for both; not compiled, no CI verdict in evidence. Label
aligned with the formal header (**PROVED**, boundary **NEGATIVE**); no mismatch, no upgrade.

Status: **PROVED** for the claims above (the boundary example is **NEGATIVE**).

## Not claimed

One representative demand across issues. Stone-Geary households in an
exchange economy with endowment income (Stage 870's setting) are not covered. Existence is shown
under the sufficient condition `Σ γ_j² / θ_j ≤ W`, not for every primitive. Other non-CES systems
(nested CES, translog) are not treated.
