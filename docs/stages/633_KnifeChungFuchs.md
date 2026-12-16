# Stage 633 — KnifeChungFuchs

Status: PROVED

File: [`formal/KnifeChungFuchs.lean`](../../formal/KnifeChungFuchs.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 2 linter warnings, not errors).

**Claim.** Chung–Fuchs on the line: i.i.d. integrable moves with mean zero ⇒ a.s. for every δ > 0, |S_n| < δ infinitely often.
No boundedness, support, lattice or nondegeneracy assumption. With 630 `escape`: integrable walk recurrent ⇔ mean zero (`dichotomy`).
**Proof.** Weak law (Mathlib strong law ⇒ convergence in measure) + 632 counting lemma ⇒ ∑ P(|S_n| < ε) = ∞ for every ε; then 631.
This closes the general-move-law recurrence item (557/563).
