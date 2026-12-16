# Stage 634 — KnifeBirkhoff

Status: PROVED

File: [`formal/KnifeBirkhoff.lean`](../../formal/KnifeBirkhoff.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 9 linter warnings, not errors).

**Claim.** Birkhoff pointwise ergodic theorem: f measure-preserving on a probability space, φ integrable ⇒ (1/n)∑_{k<n} φ∘f^k → E[φ | invariant σ-algebra] a.e.
**Provenance.** Port of the sorry-free Lean 4 proof `pointwise-birkhoff` (Lucas Viana Reis, Oliver Butterley, Pietro Monticone; Apache-2.0; https://github.com/lua-vr/pointwise-birkhoff) from Lean v4.20 to the pinned toolchain. Mathematics theirs; license + NOTICE in `third_party/`.
