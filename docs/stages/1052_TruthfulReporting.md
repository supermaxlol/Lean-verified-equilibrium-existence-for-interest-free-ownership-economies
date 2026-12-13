# Stage 1052: TruthfulReporting (truthful reporting)

File: [`formal/TruthfulReporting.lean`](../../formal/TruthfulReporting.lean) (6 audited declarations; imports Mathlib, `StakeSlash`, `ChallengeRound`, `CoalitionChallenge`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Attesters paid by a quadratic score, or facing a challenge and a slashed stake.

**Results.**

* `quadratic_proper`, `quadratic_best`: reporting one's belief maximises the expected quadratic score; reporting `q` instead of `p` loses `(q - p)^2`.
* `slash_truthful`: a bribe `b ≤ c S` is not worth taking.

**Built on.** Stage 541 (`truthful_541`), Stage 549 (`challenge_549`), Stage 553 (`coalition_553`).

Status: **PROVED**.

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

That attesters know the truth.
