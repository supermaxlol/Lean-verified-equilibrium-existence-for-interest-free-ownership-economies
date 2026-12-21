# Stage 843 — InfiniteSequential (an infinite horizon with a budget at every date)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded).

File: [`formal/InfiniteSequential.lean`](../../formal/InfiniteSequential.lean) (4 audited declarations; imports SequentialEconomy). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Setting

Periods are `k = 0, 1, 2, …`, and each period is a Stage 840 sequential economy. Its primitives may vary from period
to period, while ownership shares stay fixed. A household values a path by `Σ β^k U_k(x_k)`, with `0 ≤ β < 1` and
`0 ≤ U_k ≤ B`.

## Proved

- **`summable_disc`**: the discounted sum converges for every path.
- **`infinite_sequential`**: an infinite-horizon equilibrium exists. At every date of every period, enterprises
  maximise value, markets clear, date budgets hold and owners are solvent. No path that satisfies every date budget
  gives higher discounted utility.

## Not claimed

- Production or storage linking one period to the next.
- Efficiency of the infinite path.
- Uniqueness.

## Witness and NEGATIVE (backfill)

The formal file carried no witness/NEGATIVE pair and there is no separate `Witness843` module, so an in-file pair was added (with the auxiliary concrete economy `witnessSeqEconomy`: one household, one enterprise, one date, one good, constant utility `1 / 2`, unit endowment, full ownership, zero production only). `infinite_sequential_witness` applies `infinite_sequential` by name to the constant sequence of those economies with `β = 1 / 2` and utility bound `B = 1`, exporting the full infinite-horizon equilibrium conclusion. `infinite_sequential_NEGATIVE` keeps the same economies with `β = 1`, dropping the single named hypothesis `hβ1` (`β < 1`); utility is constantly `1 / 2`, so the required summability fails and the headline conclusion is false.
