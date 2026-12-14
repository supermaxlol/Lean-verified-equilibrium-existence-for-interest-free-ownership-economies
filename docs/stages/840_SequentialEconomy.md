# Stage 840 — SequentialEconomy (a sequential economy with a budget at every date)

Status: PROVED

File: [`formal/SequentialEconomy.lean`](../../formal/SequentialEconomy.lean) (16 audited declarations; imports ArrowDebreuGeneral). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 16 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Why this stage

Stage 839 gives each household one budget over all dated goods. A household can therefore sell a future good today,
which is a forward sale and so a form of credit. This stage removes that.

## Setting

Goods are dated, `D × G`, as in Stage 839.

- **A budget at every date.** At each date `d` a household pays for what it consumes at `d` out of what it holds at
  `d`: its endowment at `d` and its share `θ i j` of every enterprise's date-`d` net output.
- **Ownership is the only link between dates.** No household lends, borrows or sells forward, and no claim pays a
  fixed return.
- **Funded capital calls.** An enterprise may need inputs before its output arrives, so its net output at a date may
  be negative. That is a call on its owners. Each production plan is bounded below by `-c j`, and every owner's
  endowment covers its share of the calls: `∑ j, θ i j * c j s < ω i s`.

## Proved

- **`joint_gnd`**: a Kakutani fixed point that pairs prices in any compact convex set with an allocation that enters
  the budgets.
- **`date_wealth_pos`, `owner_solvent_each_date`**: when capital calls are funded, every owner's wealth is positive
  at every date, including dates when enterprises call capital.
- **`bump_sum`**: shifting one date's prices onto a single good changes the value of a bundle only through that date.
- **`sequential_equilibrium`** (with `sequential_bounded` and `sequential_unbounded`): utilities are continuous,
  quasi-concave and semi-strictly quasi-concave. Under those conditions there exist prices `p` with these properties:
  1. At every date, `p` restricted to that date lies in the price simplex.
  2. Consumption is given for every household and production for every enterprise.
  3. Every enterprise maximises the value of its plan.
  4. Every household is optimal subject to its budget at every date.
  5. In every good at every date, demand does not exceed endowment plus net output (free disposal).

## Supplied

- Preferences, endowments, ownership shares, technologies and the capital-call bounds.
- **Per-date normalisation.** Enterprises maximise the sum of date values at prices that are normalised date by date.
  No good is traded across dates, so nothing in the economy fixes the price level of one date relative to another.
  The normalisation is therefore a convention.
- **The enterprise objective.** With several owners who value dates differently, the objective is a choice and is not
  derived.

## Not claimed

- **Pareto efficiency.** With no trade across dates the equilibrium need not be efficient.
- **Uniqueness** and **stability.**
- **Convergence** of any adjustment process.
- **An infinite horizon.** `D` is finite.
- **Money and nominal exchange rates.**
