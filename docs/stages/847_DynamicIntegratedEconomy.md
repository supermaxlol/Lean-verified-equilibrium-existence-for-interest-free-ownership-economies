# Stage 847 — DynamicIntegratedEconomy (ownership vs. debt, storage and ownership dynamics, and efficiency)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded).

File: [`formal/DynamicIntegratedEconomy.lean`](../../formal/DynamicIntegratedEconomy.lean) (9 audited declarations; imports IntegratedOwnershipEconomy). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Resolves three structural questions left open after Stage 846 directly inside `IntegratedOwnershipEconomy`:
comparing ownership against fixed-claim debt at endogenous equilibrium revenues, adding physical storage and
endogenous ownership inheritance across an infinite horizon (closing the Stage 843 no-carry-over limit), and
establishing the exact Pareto-efficiency boundary of date-by-date budgets.

## Proved

- **Ownership against fixed-claim debt at endogenous revenues (`spread_finset`,
  `strict_debt_default_of_dispersion`, `integrated_operator_prefers_ownership`,
  `integrated_investor_prefers_debt`, `integrated_equilibrium_debt_comparison`)**:
  for any enterprise `j` in an integrated equilibrium, operating-date revenues `X d = vd p d (y j)` are
  non-negative at every `d ≠ d₀`. Comparing an ownership share `β ∈ (0, 1)` against fixed-claim debt `F₀ ≥ 0`
  at equal expected investor compensation `E[min(F₀, X)] = E[β X]`:
  1. ownership never falls short in any state;
  2. debt falls short strictly iff `X d < F₀`, and strictly defaults in at least one state whenever the worst-state
     revenue lies below `β` times mean revenue;
  3. every risk-averse operator (concave utility) weakly prefers ownership, while every risk-averse investor weakly
     prefers debt — ownership eliminates default by transferring revenue risk from operator to investor.
- **Infinite-horizon integrated path (`integrated_dynamic_path`)**: an infinite sequence `t = 0, 1, 2, ...` of
  full Stage 846 integrated equilibria in which both physical goods carry forward from period `t`'s chosen
  consumption into period `t + 1`'s endowments via any non-negative storage map `Λ` (`storeCarry`), and founding
  enterprise ownership `θ (t + 1)` evolves endogenously from period `t`'s fund-intermediated ownership acquisition
  `A f j` and household contribution shares `h i f / H f` (with turnover weight `μ ∈ [0, 1)`), preserving interior
  positivity, unit sum, and full equilibrium at every period.
- **Sharp efficiency boundary (`integrated_first_welfare`, `integrated_date_budgets_inefficient`)**:
  - *Positive:* whenever households in an integrated equilibrium are also optimal under single intertemporal value
    budgets `val p x' ≤ val p (x i)` (aligned intertemporal shadow prices), the equilibrium allocation is Pareto
    efficient among all physically feasible production and consumption reallocations holding reserve protection fixed.
  - *Negative (proved limit):* date-by-date budgets without intertemporal credit can fail Pareto efficiency even
    when physical reserve storage is available inside the fund. In the concrete 2-household, 2-date `ineffEconomy`,
    every integrated equilibrium gives household `false` utility `≤ 42` and household `true` utility `≤ 16`, whereas
    a physically feasible reallocation using the same endowments and storage achieves `(45, 27)`, strictly improving
    both households.

## Not claimed

- Cross-period perfect foresight of future period prices in `integrated_dynamic_path` (each period `t` clears a
  full sequential integrated equilibrium given the carried state `(ω t, θ t)`).
- That ownership dominates debt for both operator and investor simultaneously (the opposite risk-aversion rankings
  are proved explicitly).
- Uniqueness or stability of the integrated equilibrium.

## Witness and NEGATIVE (backfill)

A concrete NEGATIVE was already present in the formal file (`integrated_date_budgets_inefficient`, above) and there is no separate `Witness847` module, but no concrete witness applying a headline theorem was present, so the missing witness was added. `integrated_dynamic_path_witness` applies `integrated_dynamic_path` by name to the constant sequence of `ineffEconomy` economies, with storage `storeCarry false true () (1 / 2)` and ownership-inheritance weight `μ = 1 / 2`, exporting the full infinite-horizon integrated path conclusion (the strong-funding proof used in `withState` is exported existentially).
