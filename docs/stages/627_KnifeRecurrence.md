# Stage 627 — KnifeRecurrence (finite-state Chung–Fuchs)

Status: PROVED

File: [`formal/KnifeRecurrence.lean`](../../formal/KnifeRecurrence.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 8 linter warnings, not errors).

**Statement.** Take i.i.d. periods with finitely many states and a one-period log ratio `f` with mean zero, where some move `f s ≠ 0` has positive probability. Then almost surely, for every δ > 0, |S_n| < δ happens infinitely often.

**Proof (glues 594, 603/604, 609, 617):**
1. Mean zero gives a positive move and a negative move, both of positive probability (`pos_neg`).
2. Dichotomy. Either
   - some positive/negative pair is incommensurate, and stage 617 applies (window hypothesis from 594); or
   - every supported move is a rational multiple of one positive move (`rational_multiple`). Over the common denominator, the walk is then h·(an integer walk), almost surely (`support_ae`).
3. Lattice case:
   - 594 gives a bounded window that is revisited;
   - 604 gives a point visited infinitely often, and that point is a sum of moves;
   - 609 (new variant `lattice_return'`, which assumes the closure condition only for the visited point) gives exact return to 0 infinitely often.

**Change to 609:** `KnifeLevy.lattice_return'` was added. The original `lattice_return` is unchanged.

**Not claimed:** the general Chung–Fuchs theorem for arbitrary move laws.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 628, 629, 633: general move laws.
- Nothing in this note stays OPEN.
