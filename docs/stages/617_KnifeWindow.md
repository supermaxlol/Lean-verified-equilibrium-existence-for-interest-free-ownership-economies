# Stage 617 — KnifeWindow

Status: PARTIAL

File: [`formal/KnifeWindow.lean`](../../formal/KnifeWindow.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 14 linter warnings, not errors).

**Question (left OPEN in 603/604/609):** with incommensurate moves the knife-edge ratio never returns exactly to its start (603). Does it come back arbitrarily close?

**Answer: yes, almost surely**, given stage 594's return to a fixed window `[−c, c]`.

1. `small_sum`: moves `p > 0`, `−q < 0`, `p/q` irrational ⇒ nonzero combinations `m p − n q` (m, n ∈ ℕ) of any small size (Dirichlet, `Real.exists_int_int_abs_mul_sub_le`).
2. `approx`: every real target is within any ε of some `m p − n q`.
3. `pigeon`: cut `[−c, c]` into finitely many cells of width δ/2; one cell is visited infinitely often. For each cell fix a word (m up-moves then n down-moves) taking its left end to within δ/2 of 0.
4. `window_return`: by 609's `levy_io` (Lévy conditional Borel–Cantelli at fixed times; no strong Markov property), the word follows infinitely many of those visits, each landing within δ of 0.
5. `ae_all_windows`: all δ at once (countable intersection over δ = 1/(k+1)): `liminf |S_n| = 0` a.s.

Moves may take values in any measurable type with measurable singletons; only two letters are used.

**Scope:** knife edges with finitely many moves are now settled: exact return (lattice) or arbitrarily close return (incommensurate), infinitely often, a.s. 594's window recurrence enters as hypothesis `hio`. The general Chung–Fuchs theorem (any move law with mean zero) is NOT claimed.
