# Stage 1359: Benchmark economic models

Status: PARTIAL. Integrated in v2.32. Compiler verification is by CI;
no local compile was available when this draft was written, so CI is the
integrated library build and the risks listed below are live until it runs.

## What this stage does

The closure map records Stage 1359 as new: no matched-assumption
comparison against the standard benchmark families (general
equilibrium, Ramsey, overlapping generations, incomplete markets)
existed in the repository. This draft builds that comparison on landed
closed forms and landed existence statements only. One primitive tuple
`Params` (`alpha`, `prodA`, `beta`, `delta`, `growth`, `eYoung`,
`eOld`, `sigma`, `saveShare`) is fed to every benchmark; what each
benchmark pins down (stationary stock and consumption, gross and net
return, existence condition, budget set) is compared at those same
primitives. Where benchmarks coincide, the exact coincidence condition
is proved; where they do not, the difference is quantified or exhibited
at explicit numbers. Draft Stages 1294 (investment equivalence) and
1295 (collateral constraint) are prose antecedents for the
debt-versus-ownership comparison and are not imported; nothing from the
unintegrated draft ranges (1291–1316, 1317–1366) is imported.

## Benchmark comparisons, at matched primitives

- Ramsey / patient holder (Stages 916, 922): `ramseyStock` is Stage
  922 `kstar_d`; Euler `beta * R = 1` holds there and at no other
  positive stock (`golden_unique_d`), so gross return is exactly
  `beta⁻¹` and net rate exactly `(1 - beta) / beta > 0` for
  `beta < 1`. Technology and depreciation move the stock, not the
  stationary rate: faster wear lowers the stock strictly
  (`kstar_d_anti`) at an unchanged net rate. Zero depreciation
  recovers Stage 916 `kstar` and its Euler condition. A strictly less
  patient household has discounted return strictly below one at the
  Ramsey stock; the non-strict form is Stage 922 `others_d`.
- Golden rule (Stage 982): `goldStock` is Stage 982 `kgold`; marginal
  product equals depreciation there (`mpk_kgold`), net rate exactly
  zero, stationary consumption maximal over positive stocks
  (`golden_max`). Ramsey stock strictly below golden (`below_golden`),
  Ramsey stationary consumption at most golden (`cons_below_golden`;
  only the non-strict consumption comparison is claimed, strictness is
  not landed). Coincidence of Ramsey and golden net rates holds
  exactly at the boundary `beta = 1` (`equivalence_condition`, proved
  at the boundary from the closed forms, since the landed Euler
  theorem assumes `beta < 1`).
- Solow fixed share (Stages 951, 959): `solowStock` at share `s` is
  strictly increasing in `s`, equals the golden stock exactly when
  `s = alpha` (golden saving share), strictly below/above otherwise.
  At full depreciation with `s = alpha * beta` it equals the Ramsey
  stock (Stage 959 `rest_eq`); since `alpha * beta < alpha`, that
  share undersaves relative to the golden share at any positive
  depreciation.
- Overlapping generations with fiat money (Stage 369): money returns
  exactly `growth` (`price_return`), net rate `growth - 1` with sign
  trichotomy at `growth = 1`. Stationary monetary equilibrium exists
  exactly under the Samuelson condition (`exists_iff`, utility and
  derivative condition supplied); at unit curvature the condition is
  exactly `eOld < beta * growth * eYoung`. Ramsey and OLG net rates
  agree exactly when `growth = beta⁻¹`.
- Incomplete markets (Stage 366): equity-and-bond equilibrium exists
  (`exists_equilibrium`, state/household types supplied by name) with
  bond gross return strictly between lowest and highest state output;
  net bond rate trapped between `Y lo - 1` and `Y hi - 1`, markets
  clearing, sign unpinned when the output range straddles one. Tilted
  mean output strictly inside the output range (`tilted_mem`).
- Arrow–Debreu and interest-free implementation (Stage 320): under
  spanning, contract budget set equals Arrow–Debreu budget set
  (`budget_eq`); a fixed debt claim is replicated by spanning
  contracts at its state-price cost (`debt_redundant`); adding debt
  enlarges no budget set (`debt_adds_nothing`). State-contingent
  ownership claims span (`arrow_spans`), so complete markets are
  implementable with ownership contracts alone.
- Debt versus ownership: fixed claim pays the same in every state,
  ownership share pays in proportion to state output. State-by-state
  equality in two states holds exactly when outputs agree and the
  share of the common output equals the face value
  (`ownership_eq_debt_iff`; an earlier draft of this statement omitted
  the face-value condition on the right-hand side and was false as
  stated — restated honestly, see below).
- `headline_benchmarks` joins the Ramsey/golden/Solow/OLG comparisons
  at one tuple in the standing ranges (OLG utility supplied);
  `headline_market_benchmarks` joins incomplete-markets existence and
  return bounds with the Arrow–Debreu budget equality and debt
  redundancy at supplied state data.

## NEGATIVE results

- `matched_rates_distinct_NEGATIVE`: matched primitives pin no common
  rate. At `beta = 1 / 2`, `growth = 3 / 2` (production
  `alpha = 1 / 2`, `prodA = 2`, `delta = 1 / 4`) the Ramsey, golden
  and OLG net rates are `1`, `0` and `1 / 2`.
- `ramsey_ne_gold_NEGATIVE`: for `beta < 1`, `delta > 0` the Ramsey
  stock and net rate differ from the golden ones.
- `expected_equality_not_statewise_NEGATIVE`: outputs `2` and `4`,
  share `1 / 2`, fixed claim `3 / 2` — equal expected payoff,
  different payoff in both states. Mean equivalence is not contract
  equivalence.
- `nonspanning_budget_NEGATIVE`: one constant-payoff contract over
  two states, unit state prices, zero endowment — bundle `(1, -1)`
  is Arrow–Debreu affordable and reached by no contract portfolio.
  The spanning hypothesis cannot be dropped.
- `equivalence_fails_NEGATIVE`: the original stub numbers kept —
  fixed claim `3` against ownership payoff `2` (share `1 / 2` of
  output `4`), shortfall `1`, everything else matched.

## Witness

`witnessParams`: `alpha = beta = saveShare = 1 / 2`,
`prodA = eYoung = 2`, `delta = 1 / 4`, `growth = 3 / 2`,
`eOld = sigma = 1`. `witness_1359` discharges the headline hypotheses
there (logarithmic utility via `log_hasDeriv`) and evaluates: Ramsey
stock `16 / 25`, Ramsey stationary consumption `36 / 25`, golden stock
`16`, golden stationary consumption `4`, Solow stock at the golden
share `16`, net rates `1` (Ramsey), `0` (golden), `1 / 2` (OLG).
Samuelson condition holds (`1 < (1 / 2) * (3 / 2) * 2`), so a
stationary monetary equilibrium exists. Incomplete-markets equilibrium
net rate in `(-1 / 2, 1)` at outputs `(1 / 2, 2)`, equal weights, unit
endowments and curvatures, logarithmic utility, markets clearing.
Arrow ownership claims implement the Arrow–Debreu budget over two
states at unit prices and endowment.

## Supplied versus derived

| Supplied | Derived |
|---|---|
| Primitive values and standing ranges | Ramsey/golden/OLG rate formulae and signs |
| OLG and incomplete-markets utilities with derivative conditions (logarithm at unit curvature in the witness) | Stock orderings: Ramsey below golden, Solow in share, depreciation in stock at fixed rate |
| State probabilities, outputs, endowments, curvatures, state prices | Coincidence conditions: `beta = 1`, `s = alpha`, `growth = beta⁻¹`, state-independent output |
| Landed closed forms and existence theorems (Stages 320, 366, 369, 916, 922, 951, 959, 982) | Budget equality, debt redundancy, non-spanning failure |
| Draft Stages 1294/1295 as prose antecedents | Headline joins, five NEGATIVE results, numerical witness |

## Built on

Stage 916 `ModifiedGoldenRule` (`mpk`, `kstar`, `golden_rule`); Stage
922 `DepreciationGolden` (`kstar_d`, `rgross`, `kstar_d_pos`,
`golden_rule_d`, `golden_unique_d`, `kstar_d_zero`, `kstar_d_anti`,
`others_d`); Stage 951 `SolowStep.kss` (through Stage 959); Stage 959
`SolowBridge.rest_eq`; Stage 982 `GoldenCompare` (`kgold`,
`kgold_pos`, `mpk_kgold`, `golden_max`, `below_golden`,
`cons_below_golden`); Stage 369 `OLGMoney` (`Samuelson`, `IsMonEq`,
`exists_iff`, `price_return`); Stage 366 `IncompleteExistence` (`tm`,
`tilted_mem`, `exists_equilibrium`); Stage 320 `InterestFreeImpl`
(`pay`, `val`, `Abudget`, `ADbudget`, `budget_eq`, `debt_redundant`,
`debt_adds_nothing`, `arrow`, `arrow_spans`). Every cited name and
signature was grep-verified against the landed files; section-implicit
type parameters (`S`, `I`, `J`) are supplied by name at each citation.
Cited statements are used as proved there, not re-derived.

## Restated statement

`ownership_eq_debt_iff` was first drafted with right-hand side
`Y1 = Y2` alone, which is false (the face value `d` is unconstrained
by output equality). It now states the exact condition: outputs agree
and the share of the common output equals `d`. No other statement was
found false as drafted; the golden consumption comparison is stated
non-strictly because strictness is not a landed result.

## Gaps

- Canonical-economy comparison (the closure-map gap): no result here
  compares benchmarks inside the joined canonical economy, with
  endogenous prices, shares or ownership path adjusting across
  benchmarks. That needs the canonical economy stages integrated
  first.
- Transition paths and welfare: comparisons are stationary (Ramsey,
  golden, Solow, OLG) or one-date (incomplete markets, Arrow–Debreu).
  No welfare ranking across benchmarks is proved or claimed; golden
  stationary consumption maximality is not a welfare statement and
  Ramsey-below-golden is not an inefficiency claim.
- Existence beyond landed forms: Ramsey/golden existence is the
  landed stationary statement only; OLG is stationary equilibria only;
  incomplete markets is the landed one-date equity-and-bond economy.
  Uniqueness is claimed only where landed (Ramsey stock).
- The ownership economy itself is not shown to attain any benchmark
  allocation; implementation is budget-set equality under spanning at
  supplied state prices, without transaction or verification costs.
- Empirical content: none. This is a theory-benchmark comparison, and
  the paper-outline use recorded in the closure map still needs the
  canonical-economy join before any quantitative comparison is
  meaningful.

## CI risks

No local compile was possible (no Lean toolchain or oleans in this
environment); CI at integration compiles the integrated library. Specific
risks, in rough order: `field_simp` normal forms followed by `ring`
or `linarith` in the rate-formula and Samuelson proofs (a
`field_simp` that closes the goal would strand the next tactic);
`mul_inv_lt_iff₀` name and form in `less_patient_strict`; the
`Real.rpow_neg_one` rewrite matching `-(1 : ℝ)` in `log_hasDeriv`
and `samuelson_unit_curvature`; `simp`/`Fin.sum_univ_two` evaluation
of the Arrow–Debreu budget membership and the `Matrix.cons_val`
component extraction in `nonspanning_budget_NEGATIVE`; `fin_cases`
plus `simp` discharging the two-state output bounds and `simpa`
reducing `![1 / 2, 2] 0` / `![1 / 2, 2] 1` in the witness;
`norm_num [witnessParams]` discharging headline hypotheses through
structure projections, and definitional unfolding of
`witnessParams.sigma` in the logarithmic-utility hypothesis; big-sum
notation `∑ s, ...` without an explicit `open scoped` (expected to be
available through the landed Mathlib imports); implicit-argument
inference in the `arrow_spans` citation at `J := S`; and the
`Real.rpow_natCast` / square-root witness evaluations. Declaration
and `#print axioms` counts were checked to match by grep (60 and 60),
as were cited names against the landed files and the absence of
placeholder proofs, the forbidden variable name, and joint structure
fields.

## Not claimed

No welfare ranking of the benchmarks, no inefficiency claim from the
Ramsey stock's position, no attainment of any benchmark allocation by
the ownership economy, and no empirical magnitude. Rates agree across
benchmarks only under the exact coincidence conditions stated; at
matched primitives they are proved to differ in general.

## Priority 1 and 3 audit

`witness_1359` already applies `headline_benchmarks` at `witnessParams` with logarithmic utility. The existing NEGATIVE results use the same matched primitives. No Lean change was needed.

Backfill recount (this round, note only): label remains **PARTIAL** in both the formal header and this note; no label upgrade. `witness_1359` already applies `headline_benchmarks` by name at concrete values, and 5 NEGATIVE declaration(s) are present in the same model, so no Lean addition was made. Declaration count is 60 with 60 qualified `#print axioms` lines (grep recount, comments excluded). Not compiled locally in this round; CI is the compile and axiom verdict.
