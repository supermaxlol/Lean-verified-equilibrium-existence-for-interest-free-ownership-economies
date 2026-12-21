# Stage 633 — KnifeChungFuchs

Status: PARTIAL (aligned to the `formal/KnifeChungFuchs.lean` file header; this note previously said PROVED — label mismatch flagged)

File: [`formal/KnifeChungFuchs.lean`](../../formal/KnifeChungFuchs.lean). Axiom audits: 5 qualified `#print axioms` (`KnifeChungFuchs.sum_infinite`, `KnifeChungFuchs.chung_fuchs`, `KnifeChungFuchs.dichotomy`, `KnifeChungFuchs.chung_fuchs_witness`, `KnifeChungFuchs.chung_fuchs_h0_drop_NEGATIVE`); `evidence/axioms/KnifeChungFuchs.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first three, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Claim.** Chung–Fuchs on the line: i.i.d. integrable moves with mean zero ⇒ a.s. for every δ > 0, |S_n| < δ infinitely often.
No boundedness, support, lattice or nondegeneracy assumption. With 630 `escape`: integrable walk recurrent ⇔ mean zero (`dichotomy`).
**Proof.** Weak law (Mathlib strong law ⇒ convergence in measure) + 632 counting lemma ⇒ ∑ P(|S_n| < ε) = ∞ for every ε; then 631.
This closes the general-move-law recurrence item (557/563).

Limits (actual): `chung_fuchs`/`dichotomy` assume i.i.d. moves (`hXm`, `hX : iIndepFun`, `hid`) on a probability space and `hint : Integrable (X 0) μ`; recurrence is `|S_n| < δ` infinitely often a.s. for every `δ > 0` iff the mean is zero. Non-integrable moves, dependent moves and exact return to `0` are not covered; the dichotomy's escape direction is 630's `escape`, imported, not reproved here.

## Witness and NEGATIVE

Added in this round (none was present). `chung_fuchs_witness`: one-point space, Dirac measure, constant zero moves (integrable, mean zero, checked in the proof); `chung_fuchs` applied by name. `chung_fuchs_h0_drop_NEGATIVE`: same space, constant unit moves; `hXm`, `hX`, `hid`, `hint` retained, named hypothesis `h0` dropped (mean is `1`), and the conclusion fails at `δ = 1/2` since `S n = n`. The models are degenerate: they check non-vacuity and the necessity of mean zero, not the weak-law/counting argument or nondegenerate recurrence.
