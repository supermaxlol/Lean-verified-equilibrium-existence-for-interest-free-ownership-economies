# Stage 617 — KnifeWindow

Status: PARTIAL

File: [`formal/KnifeWindow.lean`](../../formal/KnifeWindow.lean). Axiom audits: 6 qualified `#print axioms` (`KnifeWindow.small_sum`, `KnifeWindow.approx`, `KnifeWindow.window_return`, `KnifeWindow.ae_all_windows`, `KnifeWindow.approx_witness`, `KnifeWindow.approx_hinc_drop_NEGATIVE`); `evidence/axioms/KnifeWindow.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first four, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Question (left OPEN in 603/604/609):** with incommensurate moves the knife-edge ratio never returns exactly to its start (603). Does it come back arbitrarily close?

**Answer: yes, almost surely**, given stage 594's return to a fixed window `[−c, c]`.

1. `small_sum`: moves `p > 0`, `−q < 0`, `p/q` irrational ⇒ nonzero combinations `m p − n q` (m, n ∈ ℕ) of any small size (Dirichlet, `Real.exists_int_int_abs_mul_sub_le`).
2. `approx`: every real target is within any ε of some `m p − n q`.
3. `pigeon`: cut `[−c, c]` into finitely many cells of width δ/2; one cell is visited infinitely often. For each cell fix a word (m up-moves then n down-moves) taking its left end to within δ/2 of 0.
4. `window_return`: by 609's `levy_io` (Lévy conditional Borel–Cantelli at fixed times; no strong Markov property), the word follows infinitely many of those visits, each landing within δ of 0.
5. `ae_all_windows`: all δ at once (countable intersection over δ = 1/(k+1)): `liminf |S_n| = 0` a.s.

Moves may take values in any measurable type with measurable singletons; only two letters are used.

**Scope:** knife edges with finitely many moves are now settled: exact return (lattice) or arbitrarily close return (incommensurate), infinitely often, a.s. 594's window recurrence enters as hypothesis `hio`. The general Chung–Fuchs theorem (any move law with mean zero) is NOT claimed.

Limits (actual): `window_return`/`ae_all_windows` assume i.i.d. moves (`iIndepFun`, identical distribution), two letters `a`, `b` with `f a > 0 > f b` each of positive probability, incommensurability `hinc`, and stage 594's window recurrence as the hypothesis `hio` (returns to `[-c, c]` infinitely often, a.s.) — that recurrence is not proved in this stage. The conclusion is `|S_n| < δ` infinitely often a.s. for each/all `δ > 0`; exact return and the general Chung–Fuchs theorem are not claimed.

## Witness and NEGATIVE

For the deterministic headline `approx` (the a.s. statement's hypotheses, in particular `hio`, are not instantiated by a concrete model here). `approx_witness`: `p = √2`, `q = 1` (`hinc` by `sqrt_two_incommensurate`, from `irrational_sqrt_two`); `approx` applied by name gives a word `m √2 - n` within `1/10` of `1/2`. `approx_hinc_drop_NEGATIVE`: `p = q = 1`; `hp`, `hq` retained, `hinc` dropped (`1 * 1 = 1 * 1` with `m = 1`), and no word comes within `1/4` of `1/2`, since every word is an integer.
