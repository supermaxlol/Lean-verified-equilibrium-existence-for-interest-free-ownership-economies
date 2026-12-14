# Stage 760 — LemonsLoop

Status: PARTIAL

File: [`formal/LemonsLoop.lean`](../../formal/LemonsLoop.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

716's open item: lemons resale inside the loops.

## Results
1. `no_trade`: if `g(1 − f) ≤ 1`, every pooling resale outcome with a positive price sells nothing (`A = ∅`). This sharpens
   716 `unravel` (which needed `g ≤ 1` and `f ≥ 0`) to the exact condition.
2. `lemons_loop`: if `g_t(1 − f_t) ≤ 1` at every date, then no installed unit is ever resold at a positive pooling price,
   and the loop is 678's no-resale installed-capital loop, with exactly one path of savings and holdings for every
   sequence of realised states (`InstalledCapital.lpath_exists_unique`).
3. `one_unit_trades`: the condition is exact. With `g(1 − f) > 1`, a single unit of quality `v > 0` trades at `p = gv`.

Meaning: hidden quality without enough gains from trade does not break the loop. It shuts the resale market, and the
loop that remains is the one already proved.

## Not claimed / OPEN
- The loop with active lemons resale (`g(1 − f) > 1`): whether a pooling price exists with many units, and the loop built on it.
- Separating mechanisms (warranties, certification, retained stakes); qualities that change with use.
