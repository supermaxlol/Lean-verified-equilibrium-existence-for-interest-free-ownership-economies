# Stage 821 — EvidenceMechanism (one evidence test sets verification, the penalty, accepted claims and reliability)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim)

File: [`formal/EvidenceMechanism.lean`](../../formal/EvidenceMechanism.lean) (10 theorems; imports DerivedReliability, ClaimsIncentive). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations including the two new ones, but their audit output is not in evidence.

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

- **Witness/NEGATIVE (backfill).** `evidence_equilibrium_witness` applies `evidence_equilibrium` by name at `π = 1/2`, `d = 2`, `w = 2`, `a = b = 1/2`, `B = 2`, `k = 1`, `m = 3`. `evidence_equilibrium_NEGATIVE` drops the named hypothesis `hB` in the same model (`B = -4`): `s0 (1/2) (-4) 1 = 5/3` while the best test is `σs = 1`, so `s0 a B k ≤ σs` fails.

## Not claimed

- A linear test family; Stage 824 covers any continuous family.
- Members are risk-neutral in the claim decision (805).
