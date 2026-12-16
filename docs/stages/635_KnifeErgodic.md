# Stage 635 — KnifeErgodic

Status: PROVED

File: [`formal/KnifeErgodic.lean`](../../formal/KnifeErgodic.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

**Claims.** (i) Ergodic f: time averages → ∫φ a.s. (ii) Path space with shift, any shift-ergodic law with integrable first coordinate: (1/n)∑ x_i → mean a.s. — LLN for stationary ergodic, DEPENDENT returns. (iii) Nonzero mean ⇒ |∑ x_i| → ∞ a.s. (dependent analogue of 630 `escape`).
**Proof.** 634; the invariant conditional expectation is f-invariant, hence a.e. constant (Mathlib `PreErgodic.ae_eq_const_of_ae_eq_comp`), constant = ∫φ by `integral_condExp`.
Mean-zero dependent recurrence (Atkinson's theorem) was OPEN at this stage; stage 636 (`KnifeAtkinson`) proves it.
