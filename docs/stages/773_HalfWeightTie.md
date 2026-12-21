# Stage 773 — HalfWeightTie: the half-weight knife edge of 658 (NEGATIVE)

Status: NEGATIVE

File: [`formal/HalfWeightTie.lean`](../../formal/HalfWeightTie.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Imports `UndefeatedUnique`.

## What it closes
Stage 658 proved that the undefeated pooling rate is unique when no coalition holds exactly half the weight. Its
note says "Not claimed: the knife-edge case where some coalition holds exactly half the weight." This stage settles
that case. Uniqueness fails there, so 653's tie rule is genuinely needed and cannot be removed.

## Counterexample
Two households, each with weight 1. Each one-household coalition holds exactly half the weight. Their values are
`V_k(x) = −(x − t_k)²`, with favourites `t = (1/4, 3/4)`.

- `V_strict`, `V_peak`: each `V_k` is strictly concave on `[0, 1]` and peaks at `t_k`. These are 658's hypotheses.
- `interval_undefeated`: every rate `m ∈ [1/4, 3/4]` is undefeated in 658's sense:
  `Σ w ≤ 2 · Σ_{k : V_k(x) ≤ V_k(m)} w` for every rival `x ∈ [0, 1]`. If `x ≥ m`, household 0 weakly prefers `m`;
  if `x ≤ m`, household 1 does.
- `tie_needed`: so `1/4` and `3/4` are two different undefeated rates.

## Meaning
658's condition (no coalition with exactly half the weight) cannot be dropped. Off the knife edge the rate is
unique (658). On it, the undefeated rates form an interval and a tie rule such as 653's must pick one.

## Status
PROVED (NEGATIVE result). `HalfWeightTie.lean` is Lean-clean: 0 errors, 0 `sorryAx`, 4 audited statements. Confirmed by the release CI build.

## Witness / NEGATIVE backfill (check-first, this round)

The module itself is the NEGATIVE for Stage 658 (`tie_needed`), but no
concrete witness/NEGATIVE pair for its headline `interval_undefeated` was
present in `formal/HalfWeightTie.lean`; added
`HalfWeightTie.interval_undefeated_witness` (the rates `1/4` and `3/4` are
distinct, in `[0, 1]`, and both undefeated, by `interval_undefeated`
applied by name) and
`HalfWeightTie.interval_undefeated_without_upper_NEGATIVE` (same households
at `m = 1`, dropping the named hypothesis `hm2 : m ≤ 3/4`; the rival
`x = 3/4` is weakly preferred by neither household, so `m = 1` is
defeated), each with a qualified `#print axioms`. **Label mismatch
flagged:** this note said NEGATIVE / PROVED (NEGATIVE result) while the
module header said `Status: draft.`; the header has been aligned to
`Status: PROVED (NEGATIVE result).` so header and note agree. Honest
status of this round: the additions are **not compiled** (no local compile
run) and the new axiom audits are **not in evidence** until a compile/CI
verdict covers them; the compiled/audit evidence above is for the
pre-existing declarations.
