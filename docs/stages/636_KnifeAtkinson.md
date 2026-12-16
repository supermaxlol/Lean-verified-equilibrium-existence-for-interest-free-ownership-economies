# Stage 636 — KnifeAtkinson

Status: PROVED

File: [`formal/KnifeAtkinson.lean`](../../formal/KnifeAtkinson.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 2 linter warnings, not errors).

**Claim.** Atkinson's recurrence theorem: f ergodic on a probability space, φ integrable with ∫φ = 0 ⇒ a.s., for every δ > 0, |∑_{k<n} φ(f^k x)| < δ infinitely often. No independence.
Path form: stationary ergodic integrable returns recur to every window a.s. IFF mean zero (`path_dichotomy`, with 635 `path_escape`).
**Proof.** A_ε = never-return-within-ε set. Positions at visits to A_ε are ε-separated; Birkhoff (634/635) gives > aN/2 visits before N while S_k = o(N) confines them to width 2C + aεN/4, which holds at most 2C/ε + aN/4 + 1 separated points ⇒ μ(A_ε) = 0. Chain returns with tolerances δ/2^{k+1} ⇒ returns to (−δ, δ) at arbitrarily late times.
This closes dependent recurrence (Atkinson).
