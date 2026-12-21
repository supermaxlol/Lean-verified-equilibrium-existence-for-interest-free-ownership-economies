# Stage 840 — SequentialEconomy (a sequential economy with a budget at every date)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no stronger claim, and no label is upgraded).

File: [`formal/SequentialEconomy.lean`](../../formal/SequentialEconomy.lean) (18 audited declarations; imports ArrowDebreuGeneral). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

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

## Witness and NEGATIVE (backfill)

The formal file carried no witness/NEGATIVE pair and there is no separate `Witness840` module, so an in-file pair was added. `sequential_equilibrium_witness` applies `sequential_equilibrium` by name to two households, two enterprises, two dates and one good per date, with tastes `U i x = x (0, ()) + (i + 1) * x (1, ())`, endowments `ω i s = i + s.1 + 2`, half shares, production sets `{0}` and funded capital-call bound `c = 1`; `hss` is discharged and the full headline conclusion is stated. `sequential_equilibrium_NEGATIVE` keeps the same tastes, endowments and shares but each production set is the segment from inaction to the plan calling `100` at date `0` and paying `1000` at date `1`, with `c = 100`, dropping the single named field `funded` (compactness, convexity, inaction, `Y_call` and `hss` still hold, and `funded` fails at household `0`, date `0`). Prices are forced to `1` at each date, each enterprise maximises only at the full plan, date-`0` owner wealth is negative, and the full headline conclusion is false.
