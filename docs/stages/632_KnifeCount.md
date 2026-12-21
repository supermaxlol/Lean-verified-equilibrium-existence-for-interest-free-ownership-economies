# Stage 632 — KnifeCount

Status: PARTIAL (aligned to the `formal/KnifeCount.lean` file header; this note previously said PROVED — label mismatch flagged)

File: [`formal/KnifeCount.lean`](../../formal/KnifeCount.lean). Axiom audits: 4 qualified `#print axioms` (`KnifeCount.cell`, `KnifeCount.count`, `KnifeCount.count_witness`, `KnifeCount.count_hid_drop_NEGATIVE`); `evidence/axioms/KnifeCount.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first two, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Claim.** Any i.i.d. real moves, ε > 0, k ∈ ℕ: ∑ₙ P(|S_n| < kε) ≤ 2k ∑ₙ P(|S_n| < ε).
**Proof.** Per cell [a, a+ε): decompose by first entry time j (past at j), later visits have |S_n − S_j| < ε (independent, law of S_{n−j});
Tonelli in ℝ≥0∞ and disjointness of first-entry events. 2k cells cover (−kε, kε).

Limits (actual): `count` assumes i.i.d. moves (`hXm`, `hX : iIndepFun`, `hid` identical distribution) on a probability space, `hε : 0 < ε` and `k : ℕ`; it is an inequality of expected visit counts in `ℝ≥0∞` only — no almost-sure recurrence conclusion is drawn in this stage (that is 631/633), and nothing is claimed for non-identically-distributed or dependent moves.

## Witness and NEGATIVE

Added in this round (none was present). `count_witness`: one-point space, Dirac measure, constant zero moves, `ε = 1`, `k = 2`; `count` applied by name. `count_hid_drop_NEGATIVE`: same space, `ε = 1`, `k = 2`, first move `1` and later moves `0` (so `S n = 1` for `n ≥ 1`); `hXm`, `hX`, `hε` retained, named hypothesis `hid` dropped (move `1` is `0`, move `0` is `1`), and the inequality fails: left sum `∞`, right sum `4 · 1`. The models are deterministic: they check non-vacuity and the necessity of identical distribution, not the cell/first-entry argument under genuine randomness.
