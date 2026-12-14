# Stage 821 — EvidenceMechanism (one evidence test sets verification, the penalty, accepted claims and reliability)

Status: PROVED

File: [`formal/EvidenceMechanism.lean`](../../formal/EvidenceMechanism.lean) (8 theorems; imports DerivedReliability, ClaimsIncentive). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 8 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

804 took the error rates `α`, `β` as given, 805 the verification probability and the penalty, 806 the expected claims
`E`. Here one test of strictness `σ ∈ [0, 1]` checks both production reports and members' claims. The evidence
technology is the linear family `α(σ) = a(1 − σ)` (false accept), `β(σ) = bσ` (false reject), `a, b ∈ (0, 1]`.

## Proved

- **(i) `rates`.** `α` falls and `β` rises with `σ`; both lie in `[0, 1]`.
- **(ii) `s0_le_one`, `ic_of_strict`, `least_penalty_eq`.** Verification is `1 − α(σ)`. With the member's stake `k` as
  the penalty, false claims do not pay at every `σ ≥ σ₀ = max 0 (1 − k/(a(B + k)))`. The least penalty at `σ` is
  `α(σ) B/(1 − α(σ))`.
- **(iii) `accepted_claims`.** Expected accepted honest claims are `E(σ) = (1 − bσ) m`.
- **(iv) `fl_linear`, `best_test`.** The 804 floor numerator `π(1 − β(σ))d − α(σ)(1 − π)w` is linear in `σ`; over
  `[σ₀, 1]` it is largest at `σ* = 1` if its slope is non-negative, else at `σ₀`.
- **(v) `evidence_equilibrium`.** At `σ*` all of these hold together.

## Not claimed

- A linear test family; Stage 824 covers any continuous family.
- Members are risk-neutral in the claim decision (805).
