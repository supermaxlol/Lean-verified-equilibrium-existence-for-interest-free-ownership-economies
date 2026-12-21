# Stage 839 — DynamicEconomy (a general dynamic economy with every price derived)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no stronger claim, and no label is upgraded).

File: [`formal/DynamicEconomy.lean`](../../formal/DynamicEconomy.lean) (17 theorems, 17 audited declarations; imports ArrowDebreuGeneral). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

## Setting

Commodities are pairs `(d, g)`:

- `d` is a date-event in any finite set `D`: a list of dates, or the nodes of an event tree, so uncertainty with
  contingent goods is included.
- `g` is a good in any finite set `G`: consumption goods, energy, the traded goods of several currency areas, or
  capital services.

The participants are:

- **Households**: continuous, quasi-concave utility over whole paths and positive endowment paths. For the main
  theorem, utility is also semi-strictly quasi-concave and locally non-satiated.
- **Enterprises and funds `j`**: compact convex production sets over paths, so inputs at early dates and outputs at
  later ones. They are owned through shares `θ i j`.

There are no debt contracts. Primitives may differ across dates, so a change of technology, depreciation,
endowments or trade conditions is part of the data.

## Proved

**`general_dynamic`**:

1. **Equilibrium exists and is efficient.** There is a price path on the simplex together with:
   - production plans that maximise each enterprise's value;
   - consumption paths that maximise utility on each budget (endowment value plus ownership dividends);
   - clearing in every good at every date;
   - a zero price for any good in surplus;
   - Pareto efficiency.

   This applies the multi-firm Arrow–Debreu theorem (`ArrowDebreuGeneral.competitive_equilibrium`, `first_welfare`)
   to dated goods.
2. **Owners' claims never default.** Every dividend `θ i j · p·y j` is non-negative, and dividends exhaust value.
3. **Prices are positive where wanted** (`price_pos`). A good that some household would like more of has a positive
   price. So the real exchange rate between the traded goods of two currency areas, `p(d, F) / p(d, H)`, is derived
   and positive whenever both goods are wanted.
4. **Energy values are derived** (`energy_use`). An enterprise that turns energy `e` into output `o` at rate `a`, up
   to a capacity, runs at capacity when `a · p(o) > p(e)` and shuts when `a · p(o) < p(e)`. Stages 795–832 supplied
   two things that are now equilibrium prices:
   - the per-unit value of energy in that use, which is `a · p(o)`;
   - the shadow price of energy, which is `p(e)`.

**`regime_change_ge`**: an unforeseen change of regime. Markets re-open at the change with new primitives, and
households keep their ownership shares, which are the only claims they hold. Both regimes have an equilibrium, the
new one is efficient, and in both every ownership claim is paid without default.

## Supplied

These are the primitives:

- utilities;
- endowment paths;
- production sets;
- ownership shares;
- the regimes themselves.

Every price is derived, including energy prices, output prices, the real exchange rate and the value of each
enterprise.

## Not claimed

- **Uniqueness or stability of the equilibrium.** Neither is proved. Stages 233 and 353 show that these
  assumptions restrict aggregate excess demand only through continuity and Walras' law, so neither can be expected in
  general.
- **Convergence** of any adjustment process to the new equilibrium after a change.
- **An infinite horizon.** `D` is finite here; stage 364 treats an infinite horizon for a narrower economy.
- **Money and nominal exchange rates.** The exchange rates here are relative prices of goods.
- **Date-by-date budgets.** Households trade dated goods under one budget each, so forward sales of goods are
  allowed. Stage 840 proves existence with a budget at every date and ownership as the only store of value. The price of a good at
  one date relative to another is a price of goods, not a contractual interest rate, but it need not equal one.

## Witness and NEGATIVE (backfill)

The formal file carried no witness/NEGATIVE pair and there is no separate `Witness839` module, so an in-file pair was added. `general_dynamic_witness` applies `general_dynamic` by name to two households, two enterprises, two dates and one good per date, with tastes `U i x = x (0, ()) + (i + 1) * x (1, ())`, endowments `ω i s = i + s.1 + 2`, half shares and production sets `{0}`; `hss` and `hns` are discharged and the full headline conclusion is stated. `general_dynamic_NEGATIVE` keeps the same tastes, endowments and shares with production sets `Set.univ`, dropping the single named field `Y_compact` (still convex, still containing inaction); firm profit is then unbounded at any simplex price, so the full headline conclusion is false.
