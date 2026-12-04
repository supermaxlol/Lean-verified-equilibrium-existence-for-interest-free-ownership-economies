# Release notes — 4 December 2026 (v2.12)

Extends v2.11 (650 modules, 4,559 audited declarations) with Stages 807–817. No earlier module is changed.

- Modules: 661 (was 650). Audited declarations: 4,631 (was 4,559).
- Fresh build: the whole library (661 modules) was built in CI before release: `Build completed successfully`,
  0 errors, **0 warnings**, no `sorryAx`, every audited declaration on `propext`, `Classical.choice` and `Quot.sound`
  only (`scripts/check_build_log.py`).
- `docs/ROADMAP.md`: the v2.11 table now lists, for each fund decision, what is chosen, what is still supplied, and
  that 801–806 are separate results rather than one integrated model. It also states the next milestone.

## What is new: ownership against debt in an energy-to-compute fund (807–817)

An energy-to-compute project turns energy with no other outlet into computation sold abroad. Four questions decide
whether ownership finance is better than debt for it. v2.12 answers each one for a stated model. Per-stage statements
and limits are in `docs/stages/807_*.md` to `817_*.md`.

**1. The same physical shock under debt and under ownership (807–810).**

- **807.** For every debt face there is an ownership share with the same expected value. A shock that is worse in
  every state enlarges the debt default set and raises the expected shortfall, which is a public cost if the debt is
  guaranteed. An ownership claim never exceeds revenue, so it has no default state under any shock.
- **808 (the price).** At equal expected value, debt pays the investor more in bad states and ownership pays more in
  good ones. The difference crosses zero once. Ownership moves risk to the investor; it does not remove it.
- **809.** Along a supply chain, a downstream firm defaults exactly when the upstream shortfall exceeds its slack,
  however healthy its own output. Under ownership no firm in the chain defaults. The loss still travels, as smaller
  receipts.
- **810.** With foreign-currency debt against domestic revenue, the firm defaults exactly when the exchange rate
  passes `R/Dx`. A depreciation alone enlarges the default set. The ownership claim involves no exchange rate, and the
  foreign investor carries the currency risk.

**2. Hardware obsolescence (811–812).**

- **811.** A collateral gap opens exactly when obsolescence outpaces amortisation (`m < δ`), however small the debt,
  and once open it stays open. An ownership share never has a gap.
- **812.** Retaining `r* = δ̄ / y` of cash flow keeps capacity from falling under every depreciation path bounded by
  `δ̄`, and it is the least such share. The sustainable payout is then `(y − δ̄)K`. A fixed debt service above the net
  yield makes capacity fall every period and run out at a finite date.

**3. The foreign-exchange condition (813–814).**

- **813.** `NFX_own − NFX_debt = F − β max(G, 0)`. Ownership sends out more foreign exchange in good states and less in
  bad ones. At equal expected payment the expected contribution is the same. The least foreign share is
  `β* = Q / E[max(G, 0)]`. With stranded energy (`FXO = 0`), ownership never drains foreign exchange in a state with a
  nonnegative surplus. Debt drains it whenever the surplus falls below the service.
- **814.** For imported hardware replaced at the obsolescence rate, the least foreign share is `β* = (c/T)/m`. It rises
  with obsolescence. The project adds foreign exchange exactly when `p − o − δc − c/T > f`. A worked site shows a
  40% obsolescence rate making the hardware unrepayable within the payback period.

**4. Competing energy uses (815–816).**

- **815.** Useful compute is the minimum of hardware, energy, cooling, network and demand. Adding a non-binding input
  changes nothing. An optimal split of energy between uses exists. A shadow price of energy certifies optimality, and
  at an optimum every use that gets energy returns at least as much as every use left with spare capacity.
- **816.** Fund members paid in proportion to value rank allocations exactly as value does, so they unanimously
  choose the optimum. A levered owner can prefer a risky use of lower expected value. The example has debt 10, a safe
  use worth 10 and a risky use worth 0 or 18.

**817 (combined statement).** An ownership fund that retains `r*`, gives the foreign investor `β*` and allocates energy
optimally does four things at once. It keeps capacity, pays the investor exactly `Q` in expectation and keeps
`M − Q ≥ 0` at home. Its allocation is unanimous. It never defaults under any revenue or exchange-rate path. The same
project financed with debt above the net yield runs out of capacity.

## Not claimed

- Revenue is assumed verifiable. With hidden effort, debt can be the optimal contract (Stage 327).
- Exchange rates, prices and the energy price are exogenous. There is no market clearing across funds.
- Returns are linear within each energy use. Obsolescence is given as a bound, not a distribution.
- Members are risk-neutral over fund value in the unanimity result. With risk-averse members, agreement is proved
  only under state dominance.
- 817 puts proved results together. It is not a new equilibrium-existence theorem, and nothing here shows that the
  arrangement works as a real institution.
