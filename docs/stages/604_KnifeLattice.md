# Stage 604 — KnifeLattice

Status: PARTIAL

Scope check: Headline states exact return for every lattice knife edge, but step (c) is not formalised in this file. The claims below are limited to what the Lean states.


File: [`formal/KnifeLattice.lean`](../../formal/KnifeLattice.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

Exact return for every lattice knife edge (moves k·h, k ∈ ℤ, mean zero, some move nonzero), including moves that
fall by more than one step (left OPEN by 603).
(a) `visited_io` (Lean): a lattice path that returns to [−c, c] infinitely often (594) visits some lattice point x*
infinitely often (finitely many lattice points in the window).
(b) `neg_mem_gen`, `neg_closure`, `closure_eq` (Lean): with a positive and a negative move, sums of moves form a
group, so a finite word of moves leads from x* back to 0.
(c) (paper only) each visit to x* is followed by that word with fixed positive probability, independent of the past
(strong Markov property); conditional Borel–Cantelli (Lévy) gives infinitely many exact returns to 0, a.s.
(c) needs the strong Markov property for i.i.d. periods, not in Mathlib; not formalized.

With 603: exact return holds a.s. (infinitely often) for commensurate (lattice) moves and fails on every path for
incommensurate moves. Remaining OPEN: arbitrarily small windows in the incommensurate case (Chung–Fuchs), and
step (c) in Lean.

**Update 2026-11-30:** step (c) is drafted in Lean in stage 609 (`KnifeLevy.lattice_return`) via Lévy's
conditional Borel–Cantelli at fixed times; the strong Markov property is not needed.
