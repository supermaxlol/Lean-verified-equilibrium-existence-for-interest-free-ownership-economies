# Stage 841 — ProductiveOwnershipGE (the constitution as an equilibrium of the sequential economy)

Status: PARTIAL (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no stronger claim, and no label is upgraded).

File: [`formal/ProductiveOwnershipGE.lean`](../../formal/ProductiveOwnershipGE.lean) (12 audited declarations; imports SequentialEconomy, DynamicEconomy, EnergyAllocation). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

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

## Witness and NEGATIVE (backfill)

The formal file carried no witness/NEGATIVE pair and there is no separate `Witness841` module, so an in-file pair was added. `productive_ownership_equilibrium_witness` applies `productive_ownership_equilibrium` by name to two households, two enterprises, two dates and one good per date, with tastes `U i x = x (0, ()) + (i + 1) * x (1, ())`, endowments `ω i s = i + s.1 + 2`, half shares, funded bound `c = 1`, and every enterprise the energy fund with one use converting the date-`0` good into `2` units of the date-`1` good at capacity and energy limit `1`, so `hF` holds for enterprise `0`; `hss` is discharged and the full headline conclusion is stated. The label stays PARTIAL for the reasons under "Not derived" above. `productive_ownership_equilibrium_NEGATIVE` keeps the same primitives and fund parameters with production sets `{0}`, dropping the single named hypothesis `hF` (`{0}` is not the fund set, and `hss` still holds); prices are forced to `1` at each date, the per-unit value is `1`, the only allocation with plan `0` is `t = 0`, which is not the stage 815 optimum, so the full headline conclusion is false.
