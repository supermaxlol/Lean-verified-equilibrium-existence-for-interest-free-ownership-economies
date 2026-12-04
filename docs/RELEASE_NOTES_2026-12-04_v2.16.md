# Release notes — 4 December 2026 (v2.16)

Extends v2.15 (676 modules, 4,702 audited declarations) with Stages 833–840. No earlier module is changed.

- Modules: 684 (was 676). Audited declarations: 4,769 (was 4,702).
- Fresh build: the whole library (684 modules) was built in CI before release: `Build completed successfully`,
  0 errors, **0 warnings**, no `sorryAx`, every audited declaration on `propext`, `Classical.choice` and `Quot.sound`
  only (`scripts/check_build_log.py`).

## What is new

| Item left open after v2.15 | v2.16 | Stage |
|---|---|---|
| Uniqueness of the fund constitution | Every number paid out is unique; the allocation and the test need not be (proved examples) | 833 |
| Market clearing across funds | Several funds, joint contributions, returns fulfilled in every fund at once (existence) | 834 |
| A transition between steady states | Time-varying claims bound; cumulative-gap coverage; persistent gap fails; phase-in iff `k (L1 − L0) ≤ T` | 835 |
| Step uniqueness with several states and increasing returns | Unique when `Σ_h k_h < 1` (sufficient) | 836 |
| Forward fixed point unique without a contraction | Unique under monotone strict sub-homogeneity, or with one state under antitonicity | 837 |
| Obligations across a transition between regimes | New constitution exists (unique numbers); old claims paid through a phase-in iff `k (L1 − L0) ≤ T`; ownership share never short, fixed claim short iff revenue below it | 838 |
| Price formation (energy values, energy prices, exchange rate); clearing across several enterprises and energy uses | Arrow–Debreu on dated goods, no debt: equilibrium exists and is efficient; all these are equilibrium prices; regime change with re-opened markets | 839 |
| No forward sales | Budget at every date, ownership the only link between dates, funded capital calls: equilibrium exists, clearing at every date, owners solvent at every date | 840 |

## Still open

The 832 constitution as the equilibrium of the 839/840 economy; uniqueness, stability and convergence of the dynamic
equilibrium; efficiency of the date-by-date equilibrium (840); an infinite horizon with date-by-date budgets; money and
nominal exchange rates; uniqueness of the several-fund returns; the sharp several-state step bound; the forward fixed
point outside the 795 and 837 conditions; the concave decomposition for non-Lipschitz excess demand; the 746 theorem
for R ≥ 2; non-CRRA overlap uniqueness.

## What is still stated rather than derived

The primitives (endowments, patiences, other income, technology, the evidence technology, claim parameters, energy
capacities, per-unit values and budget, the depreciation bound, starting capacity, the investor's required receipt,
the claims bound and its path), the reserve, the every-path payment criterion and, for welfare statements, the
welfare objective. In 839–840: utilities, endowment paths, production sets, ownership shares and the regimes; in 840
also the capital-call bounds, the per-date price normalisation (a convention) and the enterprise objective (a choice).

## Not claimed

Nothing here shows that the arrangement works as a real institution. Authentication, custody, legal title, real
settlement, calibration and Shariah review are outside what a proof can supply.
