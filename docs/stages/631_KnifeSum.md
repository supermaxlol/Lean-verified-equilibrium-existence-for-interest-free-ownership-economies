# Stage 631 — KnifeSum

Status: PROVED

File: [`formal/KnifeSum.lean`](../../formal/KnifeSum.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 4 linter warnings, not errors).

**Claim.** Any i.i.d. real moves: if ∑ₙ P(|S_n| < ε) = ∞ then a.s. |S_n| < 2ε infinitely often.
**Proof.** Shifted move sequence has the product law (Mathlib `iIndepFun.map_fun_eq_infinitePi_map`) and is future-measurable (617).
A_m = {|S_m|<ε, |S_n| ≥ ε ∀ n ≥ m+k}: each path in at most k of them, so ∑ P(A_m) ≤ k; A_m ⊇ independent product
{|S_m|<ε} ∩ {|S_{m+j}−S_m| ≥ 2ε ∀ j ≥ k}, so P(|S_j| ≥ 2ε ∀ j ≥ k) · ∞ ≤ k, hence 0. Fixed times only.
