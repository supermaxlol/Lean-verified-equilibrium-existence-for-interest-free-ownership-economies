# Release notes — 6 December 2026 (v2.18)

Extends v2.17 (689 modules, 4,798 audited declarations) with Stages 846–851. No earlier module is changed.

- Modules: 695 (was 689). Audited declarations: 4,841 (was 4,798).
- Fresh build: the whole library (695 modules) was built in CI before release: `Build completed successfully`,
  0 errors, **0 warnings**, no `sorryAx`, every audited declaration on `propext`, `Classical.choice` and `Quot.sound`
  only (`scripts/check_build_log.py`).

## What is new

| Item left open after v2.17 | v2.18 | Stage |
|---|---|---|
| Voluntary contributions `S(R)`, competing funds, physical reserves and evidence payouts inside the sequential equilibrium | One simultaneous Kakutani equilibrium couples voluntary household contributions, enterprise production (including the 815 energy fund), fund ownership acquisition, physical claims reserves, incentive-compatible evidence payouts and date-by-date market clearing under one endogenous `(p, v)`, with strict-monotone exact clearing and an active 2-household CARA witness. | 846 |
| Debt comparison at endogenous equilibrium revenues, cross-period carry-over in an infinite horizon, and efficiency of date-by-date budgets | At endogenous equilibrium revenues and equal expected investor compensation: ownership never defaults, debt strictly defaults under dispersion, risk-averse operators prefer ownership while risk-averse investors prefer debt. Infinite-horizon integrated path carries both physical storage and endogenous fund-intermediated ownership shares. Sharp efficiency boundary: First Welfare Theorem under aligned intertemporal shadow prices, and a concrete counterexample (`ineffEconomy`) where date-by-date budgets fail Pareto efficiency even with fund reserve storage. | 847 |
| Foreign investor required receipt `Q`, nominal FX and gross substitutes inside the integrated equilibrium | Least foreign share `β* = Q/M` and `NetFX` at endogenous equilibrium revenues (numeraire and foreign-good units); strictly positive aggregate real spending, unique cash-in-advance nominal price levels and nominal exchange rates, monetary neutrality and finite-horizon fiat worthlessness; exact uniqueness on `PFin` under strict gross substitutes and Lyapunov stability. | 848 |
| Exact concave decomposition for continuous non-Lipschitz excess demand | **Resolved negatively (proved limit):** explicit continuous bounded Walrasian excess demand `zWave` on `Pε ⊂ Cap` (`Fin 2`) has no exact finite concave rationalization on any convex consumption domain (`Set.univ` or `ℝ_+²`). Together with Stages 763 and 783, closes the concave SMD problem. | 849 |
| Stage 746 unbounded log rewards with shocks for `R ≥ 2` | **Resolved positively for all `R ≥ 1`:** fixed-interval `[0, 1]` reparameterisation of the undominated constraint `[max ε (1 − 1/W), 1 − ε]`, strict monotonicity of `VR` in wealth, strict Bellman failure of dominated rates, and an undominated stationary optimal policy beating every well-posed history-dependent policy (`(1 − κ) W < 2`). | 850 |
| Three uniqueness boundaries (Stage 836 multi-state step bound, Stage 837 antitone forward map in several states, Stage 780 non-CRRA overlap) | Stage 836's `Σ_h k_h < 1` proved **sharp** across state distributions for every `γ > 0, k > 1`; multi-state antitone forward fixed points unique under strict sub-inverse-homogeneity, with a continuum boundary counterexample `Φ(v₁, v₂) = (1/v₂, 1/v₁)`; non-CRRA `LogPlusOverlap` equilibria have unique state wealth and active prices whenever `RRA ≤ 1` (`w ↦ w g_h'(w)` non-decreasing). | 851 |

## Boundaries and proved limits added in v2.18

- **Efficiency of sequential date-by-date budgets (847):** proved false in general (`ineffEconomy`), true under aligned intertemporal shadow prices (`integrated_first_welfare`).
- **Exact concave SMD for merely continuous demand (849):** proved false (`non_lipschitz_no_concave_decomp`), marking the exact boundary between Stage 763 (Lipschitz) and Stage 783 (uniform approximation).
- **Multi-state step and antitone forward uniqueness (851):** `Σ_h k_h < 1` is sharp for all `γ > 0` (`multi_state_bound_sharp`); antitone multi-state uniqueness fails without strict sub-inverse-homogeneity (`anti_multi_not_unique`).
- **Not claimed:** cross-period perfect foresight in `integrated_dynamic_path`; `LogPlusOverlap` uniqueness when `RRA > 1`; gross substitutes derived from general preferences; positive valuation of finite-horizon or unbacked infinite-horizon fiat money; real-world custody, attester honesty, legal title, or Shariah review.
