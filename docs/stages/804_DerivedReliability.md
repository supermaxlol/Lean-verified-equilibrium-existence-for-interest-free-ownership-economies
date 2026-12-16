# Stage 804 — DerivedReliability (the productive probability derived from production and evidence)

Status: PROVED

File: [`formal/DerivedReliability.lean`](../../formal/DerivedReliability.lean) (4; imports `ExpectedFloor`). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## What it closes

798 assumed a probability `p` that a date is productive and certified. Here `p` is derived from primitives:

- the production rate `π`;
- the evidence test's false-reject rate `β` and false-accept rate `α`;
- the cost `w` the fund pays on a false accept.

## Proved

- **(i) `exp_floor_net`.** This extends 798. Each date the balance keeps the share `c ∈ [0, 1)`, adds `d` on an event of
  probability at least `p`, and loses at most `w` on an event of probability at most `q`. Then
  `E[B_t] ≥ min(E[B₀], (p d − q w)/(1 − c))`.
- **(ii) `derived_rates`.** The productive-and-certified event has probability at least `π (1 − β)`. The false-accept event
  has probability at most `α (1 − π)`.
- **(iii) `derived_floor`.** Hence `E[B_t] ≥ min(E[B₀], (π (1 − β) d − α (1 − π) w)/(1 − c))`, with every rate a primitive.
- **(iv) `num`, `tradeoff`.** Suppose a stricter test lowers `α` by `a` and raises `β` by `b`. It raises the floor exactly
  when `(1 − π) w a > π d b`.

## Not claimed / still OPEN

- The bounds hold in expectation only. A path-by-path floor fails under joint failure (796).
- No independence across dates is used.
- The optimal test is not derived.
