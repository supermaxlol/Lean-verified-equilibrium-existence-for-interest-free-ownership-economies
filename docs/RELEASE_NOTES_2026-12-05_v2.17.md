# Release notes — 5 December 2026 (v2.17)

Extends v2.16 (684 modules, 4,769 audited declarations) with Stages 841–845. No earlier module is changed.

- Modules: 689 (was 684). Audited declarations: 4,798 (was 4,769).
- Fresh build: the whole library (689 modules) was built in CI before release: `Build completed successfully`,
  0 errors, **0 warnings**, no `sorryAx`, every audited declaration on `propext`, `Classical.choice` and `Quot.sound`
  only (`scripts/check_build_log.py`).

## What is new

| Item left open after v2.16 | v2.17 | Stage |
|---|---|---|
| The 832 constitution as the equilibrium of the 839/840 economy | Inside the 840 equilibrium, the fund's allocation is the 815 optimum at equilibrium prices. Every enterprise that calls capital satisfies `(R − 1) S = n` with `R ≥ 1`. Owners fund calls pro rata, no dividend is negative and owners are solvent at every date. | 841 (in part) |
| Uniqueness, stability and convergence | Strict gross substitutes: the normalised equilibrium is unique. Price adjustment: the distance to equilibrium never rises, excess demand tends to zero and limit points are equilibria. | 842 |
| An infinite horizon with date-by-date budgets | Equilibrium exists over infinitely many periods, with every date budget, clearing and solvency, and the path is optimal for discounted utility. | 843 |
| Money and nominal exchange rates | Unbacked money is worthless in a finite horizon. With cash in advance, `P = M/V` and `e = (M_H/M_F)(V_F/V_H)` are unique, and money is neutral. | 844 |
| Uniqueness of the several-fund returns | Unique when `n_f L_f < m_f²` in every fund (sufficient) | 845 |

## Which guarantees survive joint determination (841)

These hold when prices, production, ownership, household choices and funding are all determined at once:
- the return equation;
- `R ≥ 1`;
- the energy allocation rule;
- non-negative dividends (no ownership claim defaults);
- pro-rata funding;
- solvency at every date.

These do not follow and are stated as limits:
- the voluntary contribution schedule `S(R)`;
- the investor's exact receipt `Q`, since the investor gets `β n`, which depends on prices and can be zero;
- the evidence inflow and the claims reserve;
- efficiency of the sequential equilibrium.
