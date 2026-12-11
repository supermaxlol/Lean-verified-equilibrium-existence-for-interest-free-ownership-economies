# Release notes: 11 December 2026 (v2.26)

Extends v2.25 (761 modules, 5,275 audited declarations) with Stages 919–942 (24 modules, 84
audited declarations). No earlier module is changed.

- Modules: 785 (was 761). Audited declarations: 5,359 (was 5,275).
- The new modules build with 0 errors and 0 warnings, no `sorryAx`, and every audited declaration
  depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Why this release

Reviewers of v2.25 asked for four things: close the loop from production to wages, grants,
constrained saving, ownership and reinvestment; handle several savers and ties at the top
patience; add depreciation; and say something about convergence. This release does each of these
in the senses stated below. It also fixes the stale header of `docs/ROADMAP.md`.

## What is new

| Area | What is proved | Stages |
|---|---|---|
| Grants as wages | Output `A K^α` pays capital its marginal product and labour the rest (`euler_exhaust`); with every grant equal to the wage share, the no-borrowing stationary state holds and resources clear (`wage_stationary`, `resources_clear`); also with unequal labour (`unequal_stationary`) | 921, 925 |
| Depreciation | With wear `δ ≥ 0` the stock `K*_δ` with `β R = 1` exists, is unique, and falls with `δ` (`golden_rule_d`, `golden_unique_d`, `kstar_d_anti`); consumption is output less replacement (`resources_d`) | 922, 923 |
| The closed loop | One statement at the stationary state: production, wages as grants, optimal no-borrowing plans, the ownership path they produce, consumption equal to `Y - δK`, and the capital stock rebuilt exactly by what is not consumed (`closed_loop`) | 927 |
| Who holds capital | In any stationary state where every plan passes the Euler test, a strictly less patient household holds nothing, and two holders have equal patience (`holders_are_top`, `several_savers_tied`) | 924 |
| Ties at the top | Any split of capital among tied households is a stationary state (`tie_split_free`), and resting ownership is a continuum (`tie_rest`, `tie_distinct`) | 919, 930 |
| Convergence under a tie | When the tied savers save the same fraction, the gap between any two of their shares shrinks by the factor `ρ = (1 + λγ) / ((1 + λγ) + k c) < 1` each date from any start (`gap_decay`, `gap_vanishes`); every tied saver's share tends to the same limit and others hold the floor from date one (`share_limit`, `floor_after_one`); with purely pro-rata issuance the starting split lasts forever (`no_convergence`) | 939–942 |
| Longer spend-down | A plan that runs wealth down at the factor `β R` for `n` dates then lives on the grant is optimal (`geometric_spend_down`), with first consumption pinned by the budget (`geometric_budget`); the one-date plan's range of starting wealth in closed form (`spend_down_exists`) | 920, 926 |
| Shares and levers | The holder consumes `α + (1 - α)/n` of output (`holder_share`); issuance weighted by labour makes ownership track wage income (`labour_shares`, `aligned`); how `λ` and `γ` move the floor (`floor_anti_lam`, `floor_mono_gamma`); limits as `n` grows (`holder_share_limit`, `floor_limit`) | 928, 929, 931, 933, 934 |
| Comparative statics | A more patient holder raises capital and every wage and lowers the return (`spillover`, `return_falls`); higher productivity raises capital and wages, not the return (`kstar_mono_A`, `return_same`); the capital-output ratio `αβ / (1 - β(1 - δ))` (`capital_output`); the stock is below the golden rule (`below_golden`); the investment rate is below `α` (`saving_rate_below_alpha`) | 932, 935–938 |

## Not claimed

- Convergence from arbitrary starting wealth under no borrowing in general. The convergence
  proved here is for ownership shares, on paths where the tied savers save the same fraction.
- Convergence when tied savers save unequal fractions, and that equal fractions are what they
  choose; which capital split of Stage 919 is reached.
- Convergence of the unconstrained joint path with unequal patience and three or more households.
- That the golden-rule stock maximises sustainable consumption (standard, not proved here).
- Labour supply chosen by households.
- That patience differences are fair or unfair; the model shows the mechanics.
