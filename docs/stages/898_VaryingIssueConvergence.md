# Stage 898 — VaryingIssueConvergence (issuance rules that change over time)

Status: PROVED

File: [`formal/VaryingIssueConvergence.lean`](../../formal/VaryingIssueConvergence.lean) (9 audited declarations; imports Mathlib, `ForwardVoting`). This note edit was not compiled and no CI verdict for it is in evidence; the witness and NEGATIVE below were already in the formal file, with qualified `#print axioms` lines, but their audit output is not in evidence here.

Stage 893 fixed the pro-rata fraction `λ`. Here `λ_k` may change every date, as when each date's
vote picks it. Let `ρ(λ) = (1 + λγ)/(1 + γ)`.

* `gap_upper`: if every `λ_k ≤ λ̄`, then `|s_t(i) - 1/n| ≤ ρ(λ̄)^t |s₀(i) - 1/n|`.
* `gap_lower`: if every `λ_k ≥ λ_lo ≥ 0`, then `|s_t(i) - 1/n| ≥ ρ(λ_lo)^t |s₀(i) - 1/n|`.
* `varying_converges`: if `γ > 0` and every `λ_k ≤ λ̄ < 1`, every share converges to `1/n`.

So a changing rule converges as long as it stays below some `λ̄ < 1`. The speed sits between
the speeds of the two fixed rules `λ_lo` and `λ̄`.

## Not claimed

Convergence when `λ_k → 1`; the path then may or may not converge, depending on how fast.

## Batch H 600 to 899

varying_witness_composition applies varying_converges and gap_upper for two households at sold fraction 1 / 2. gap_persists_at_lam_one_NEGATIVE drops hi < 1 in the same varying-rule model.

- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED. The label is not upgraded. Audited-declaration count corrected to include the already-present witness and NEGATIVE.
