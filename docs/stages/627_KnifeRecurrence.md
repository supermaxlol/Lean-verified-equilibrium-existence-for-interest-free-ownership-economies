# Stage 627 — KnifeRecurrence (finite-state Chung–Fuchs)

Status: PARTIAL

File: [`formal/KnifeRecurrence.lean`](../../formal/KnifeRecurrence.lean`). Axiom audits: 4 qualified `#print axioms` (`KnifeRecurrence.pos_neg`, `KnifeRecurrence.recurrence`, `KnifeRecurrence.recurrence_witness`, `KnifeRecurrence.recurrence_hind_drop_NEGATIVE`); `evidence/axioms/KnifeRecurrence.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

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

Limits (actual): `recurrence` assumes finitely many states (`Fintype Sx`), measurable i.i.d. periods (`hm`, `hind`, `hid`), mean zero `h0`, and a nonzero move `f s ≠ 0` of positive probability (`hfs`, `hps`). The conclusion is `|S_n| < δ` infinitely often a.s. for every `δ > 0`; exact return is not claimed in the incommensurate case, and arbitrary (non-finite-state) move laws are not covered by this stage.

## Witness and NEGATIVE

`recurrence_witness`: fair-coin product model (`KnifeSpread.witnessμ`/`witnessω`), `f = ![-1, 1]`, `s = 1`; `recurrence` applied by name gives `|S_n| < δ` at arbitrarily late dates a.s. for every `δ > 0`. `recurrence_hind_drop_NEGATIVE`: same model reading coordinate `0` at every period (`corrω`); `hm`, `hid`, `h0`, `hfs`, `hps` retained, `hind` dropped (a two-`1` block has probability `1/2`, not `(1/2)^2`), and `|S_n| = n`, so the conclusion fails at `δ = 1/2`.
