# Release notes: 11 December 2026 (v2.27)

Extends v2.26 (785 modules, 5,359 audited declarations) with Stages 943–962 (20 modules, 77 audited
declarations). No earlier module is changed.

- Modules: 805 (was 785). Audited declarations: 5,436 (was 5,359).
- The new modules build with 0 errors and 0 warnings, no `sorryAx`, and every audited declaration
  depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Why this release

The v2.26 roadmap asked for four things next: resource accounting at every date, not only at the
stationary state; transition dynamics from arbitrary starting wealth; which tie split is reached;
and labour supply chosen by households. This release does each of these in the senses stated below.

## What is new

| Area | What is proved | Stages |
|---|---|---|
| Resources every date | Production pays out exactly what it makes at every date for any holdings and saving choices, so the capital identity follows from the budgets (`income_total`, `accumulation`, `path_accumulation`); the closed loop also holds with unequal given labour, with a non-saver's share proportional to its wage under labour-weighted issuance (`closed_loop_labour`) | 943, 944 |
| Transition path | With full depreciation, reinvesting the share `αβ` of output converges to the stationary stock from any start, the log gap shrinking by `α` each date (`converges`); the path meets the resource constraint and Euler equation every date with transversality (`resources`, `euler`); no feasible path beats it, horizon by horizon and in discounted value (`gain_bound`, `optimal`); decentralised, it is the holder saving `β` of capital income with wages paid out alongside (`holder_saves`, `decentralised`); and off the stationary state workers may want to save (`workers_save`) | 945–950, 959 |
| Partial depreciation | With a fixed saving share the stock converges to its rest stock from any start, rising from below and falling from above (`converges`); saving the capital share `α` gives the most consumption at rest (`golden_share`), while the optimal full-depreciation path invests `αβ < α` (`optimal_share_below`, `path_eq`) | 951, 952, 959, 960 |
| Labour chosen | Households choose hours against leisure: interior optimum with first-order condition (`optimal`, `foc`), a corner at zero hours when non-labour income is large (`corner`), less labour with more non-labour income (`income_effect`, `holder_works_less`); wage-only households work the same hours at any wage, so given labour weights are derived (`wage_free`, `weights_chosen`); the stationary capital holder works strictly less, and not at all if the wage is low enough (`holder_works_less`, `holder_idle`) | 953, 954, 957, 958 |
| Which tie split | With unequal saving fractions and purely pro-rata issuance the closed form holds at every date (`closed_form`) and the most frugal saver takes everything (`top_takes_all`); with an equal part of issuance, two savers have a steady split with the more frugal holding at least half and not everything (`exists_split`, `exists_split_strict`), and that split is unique (`unique`) | 955, 956, 961, 962 |

So the economy can now be followed away from its stationary state, its labour can be chosen rather
than given, and the tie split left open in v2.26 is selected by saving fractions in the cases stated.

## Not claimed

- The optimal path when capital only partly wears out. With `δ < 1` only fixed-share paths are
  proved convergent; the optimal policy has no closed form here.
- That shares actually move to the two-saver split from any start, or the same question with more
  than two savers saving unequal fractions.
- The loop where the holder's chosen hours feed back into output and wages: the joint fixed point
  of labour choice, wages, saving and ownership is open.
- The equilibrium transition with several saving households; Stages 945–950 are the planner's path
  and its decentralisation with one holder.
