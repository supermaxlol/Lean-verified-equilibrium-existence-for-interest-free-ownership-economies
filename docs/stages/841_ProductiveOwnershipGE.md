# Stage 841 — ProductiveOwnershipGE (the constitution as an equilibrium of the sequential economy)

Status: PARTIAL

File: [`formal/ProductiveOwnershipGE.lean`](../../formal/ProductiveOwnershipGE.lean) (10 audited declarations; imports SequentialEconomy, DynamicEconomy, EnergyAllocation). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, standard axioms only, no sorryAx)

## Why this stage

Stages 795–832 proved the constitution's guarantees with prices, the fund's value, contributions and the return
supplied. Here the constitution is placed inside the sequential economy of Stage 840. Prices, production, ownership
dividends, household choices and the funding of capital calls are determined jointly, and each guarantee is checked
again against the equilibrium conditions.

## Proved

- **`return_equation`, `ret_ge_one`**: for any plan with date values `a d`, let `S = Σ max(−a d, 0)` be the capital
  called, `P = Σ max(a d, 0)` the amount paid out, and `R = P/S`. Then `(R − 1) S = n` with `n = Σ a d`, and
  `R ≥ 1` when `n ≥ 0`. This is the Stage 832 equation, read from date values.
- **The energy fund is an enterprise (`fundSet_compact`, `fundSet_convex`, `fundSet_zero`)**: the image of the Stage
  815 feasible set is a legitimate production set for 839/840.
- **`fund_plan_815`, `neg_off`**: a value-maximising plan of the fund is the 815 optimum. Its per-unit values are
  `v u = a u · p(o u) − p(e u)` at the equilibrium prices. Uses with negative value get no energy.
- **`productive_ownership_equilibrium`**: every sequential economy with the energy fund among its enterprises has an
  equilibrium with all of these properties at once:
  1. value maximisation, date-by-date household optimality and clearing at every date;
  2. the fund's allocation is the 815 optimum at equilibrium prices;
  3. every enterprise's value `n_j ≥ 0`, and when it calls capital, `R_j ≥ 1` with `(R_j − 1) S_j = n_j`;
  4. owners fund calls pro rata, payments sum to `S_j`, and every dividend `θ_ij n_j ≥ 0`;
  5. every owner is solvent at every date.

## Not derived

- `S_j` is the value of pro-rata capital calls, not the voluntary contribution schedule `S(R)` of 827/834.
- The investor's share `β` is a given ownership share. The 832 guarantee that the investor receives exactly `Q`
  does not follow: the investor receives `β n_j`, which depends on prices and can be zero.
- The evidence inflow and the claims reserve (824/829) are not in the economy.
- Efficiency of the sequential equilibrium is not claimed.
