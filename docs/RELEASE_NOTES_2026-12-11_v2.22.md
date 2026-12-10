# Release notes — 11 December 2026 (v2.22)

Extends v2.21 (720 modules, 5,004 audited declarations) with Stages 878–881 (4 modules, 21 audited
declarations). No earlier module is changed.

- Modules: 724 (was 720). Audited declarations: 5,025 (was 5,004).
- All four new modules build with 0 errors and 0 warnings, no `sorryAx`, and every audited declaration
  depends only on `propext`, `Classical.choice` and `Quot.sound`.

## What is new

| Step | What is proved | Stage |
|---|---|---|
| E. The stationary equilibrium is the reproduction path | Households with log utility over a basket, fixed labour and ownership shares, over an infinite horizon. With `β (1 + π) = 1`, the Stage 876 reproduction path is an equilibrium: labour, goods and ownership clear at every date, and each household's stationary plan beats every feasible debt-free path (`stationary_ownership_equilibrium`, `stationary_dominance`, `value_identity`); failure side `no_stationary_equilibrium` | 878 |
| F. Balanced growth | A productive technology grows at some positive rate forever with positive stock and consumption in every good (`positive_balanced_growth`, `growth_rate_exists`, `balanced_path_iff`); exact failure boundary `no_balanced_growth` | 879 |
| G. Growth as an equilibrium, with a fund | Labour grows at `γ`; with `β (1 + π) = 1 + γ` an equilibrium grows forever. A fund owns the share `φ` of the capital, carries it as a reserve across dates and pays out the rest by evidence shares; markets and the reserve balance at every date; growing plans beat every feasible debt-free path (`growing_funded_equilibrium`, `growth_dominance`, `growth_productive`) | 880 |
| H. Rules that respond to outcomes | The issuance mix is a state set from concentration. The reciprocal rule settles within the band and pro rata (`reciprocal_settles`); no fixed rule does both (`no_fixed_rule`); exact macro rule iff macro-equal states have macro-equal successors (`exact_macro_iff`); the Herfindahl index is not exact when patience differs (`macro_not_exact`) | 881 |

## Not claimed

- That the finite-horizon equilibrium of Stage 874 converges to the paths of Stages 878 or 880.
- Tastes are one fixed basket and labour is fixed; `π` is tied to patience by `β (1 + π) = 1`.
- The largest growth rate is not computed; the labour growth rate is given.
- The issuance rule of 881 is one threshold rule, not chosen by a modelled vote, and its step has no prices.
- The general cross-scale theory (lumpability, emergence gap) is in the separate cybernetics repository and is not repeated.
- Enterprise capacity `Y` in Stages 872–877 remains a primitive.
