# Stage 798: ExpectedFloor (the expected reserve floor under random shocks, including i.i.d. joint failure)

Status: PARTIAL. Gap: measurability and integrability are assumed.

File: [`formal/ExpectedFloor.lean`](../../formal/ExpectedFloor.lean) (3). Status: **compiled** (fresh build of the release in CI: 0 errors, 3 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## What it closes

796's floor holds along paths with a productive executed date in every window of `k` dates. Under i.i.d. shocks
with positive joint-failure probability, such windows fail almost surely. 798 gives the floor in expectation, which
does hold there.

## Proved

- **(i) `exp_floor`.** On any probability space, suppose a balance keeps the share `c ∈ [0, 1)` every date and adds
  `d ≥ 0` on an event of probability at least `p`. Then `E[B_t] ≥ min(E[B₀], p d / (1 − c))` for every `t`.
  Only linearity of expectation is used: no independence, no stationarity.
- **(ii) `path_step`.** Along every gated path of the funded cycle (788, with 792's primitives), each date's fund is at
  least `c B`. On a productive (`r₀(σ_t) ≥ r̄`) and certified date it is at least `c B + d`, with
  `c = (1 − ρ)(1 − κ)` and `d = g₀ r̄ min(k₀, m/Q̄)`.
- **(iii) `expected_floor`.** Under any shock law in which each date is productive and certified with probability
  at least `p`, the expected fund never falls below `min(E[B₀], p d / (1 − c))`. With `p > 0` this floor is
  positive and does not decay with time. It covers i.i.d. shocks.

## Not claimed / open

- A path-by-path or almost-sure floor. That is false under i.i.d. joint failure (see 796).
- Measurability and integrability of the fund along random paths are assumed, not derived from the gating rule.
- The probability bound `p` for a productive and certified date is assumed. It depends on how the certificate
  relates to the shock law.

## Backfill witness and NEGATIVE

- `witness_798`: one-point probability space (`Unit`, Dirac measure), balance
  `B t = 4 + 4 * (1/2)^t`, share `c = 1/2`, addition `d = 2` on the certain event,
  `p = 1`; applies headline component `exp_floor` (i) by name (expected floor
  `min 8 4 = 4`). The gated-path headline `expected_floor` (iii) is not instantiated.
- `negative_798_drop_hstep`: same space, share, addition, event and initial balance
  `8`, balance decaying as `8 * (1/2)^t`, dropping `exp_floor`'s named hypothesis
  `hstep`; at `t = 3` the expected balance `1` is below the floor `4`.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: **mismatch flagged**, this note says PARTIAL, but the formal header
  carries no Status label to align it to, so the note label is retained only as flagged,
  not as header-confirmed.
- Verification honesty: these backfill additions are **not compiled** (no local build run
  for them) and their axiom audits are **not in evidence**; the compiled/audited counts
  above predate the additions and do not cover them. CI is the verdict.
