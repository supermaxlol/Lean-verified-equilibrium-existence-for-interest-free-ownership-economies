# Stage 632 — KnifeCount

Status: PROVED

File: [`formal/KnifeCount.lean`](../../formal/KnifeCount.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 6 linter warnings, not errors).

**Claim.** Any i.i.d. real moves, ε > 0, k ∈ ℕ: ∑ₙ P(|S_n| < kε) ≤ 2k ∑ₙ P(|S_n| < ε).
**Proof.** Per cell [a, a+ε): decompose by first entry time j (past at j), later visits have |S_n − S_j| < ε (independent, law of S_{n−j});
Tonelli in ℝ≥0∞ and disjointness of first-entry events. 2k cells cover (−kε, kε).
