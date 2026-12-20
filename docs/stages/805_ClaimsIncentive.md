# Stage 805 — ClaimsIncentive (an incentive-compatible claims rule, and the cap that pays it)

Status: PROVED

File: [`formal/ClaimsIncentive.lean`](../../formal/ClaimsIncentive.lean) (7; imports `SustainablePayout`). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 7 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).
(The name differs from the existing Stage 513 `HonestClaims`, which is unchanged.)

## What it closes

787–799 take the claims rule and the cap `κ` as given. Here a member without a loss may file a false claim for the benefit
`b`. The fund verifies each claim with probability `v`, and a false claim that is detected forfeits the penalty `k`.

## Proved

- **(i) `ic_iff`, `least_penalty`.** Filing a false claim does not pay exactly when `v ≥ b/(b + k)`. Equivalently,
  `k ≥ (1 − v) b / v`.
- **(ii) `dishonest_excess`.** If the rule fails strictly, the expected claims exceed the honest level by
  `(1 − l) N (1 − v) b`.
- **(iii) `capc_eq`, `cap_mono`, `cap_lt`.** At 801's steady fund, the claims paid at the cap rise strictly with `κ` and stay
  below `(1 − ρ) I`.
- **(iv) `cover_iff`, `kstar_lt_one`.** The cap covers the expected honest claims `E` exactly when
  `κ ≥ κ* = E ρ / ((1 − ρ)(I − E))`. Moreover `κ* < 1` exactly when `E < (1 − ρ) I`.

## Not claimed / still OPEN

- Verification and the penalty are primitives. There is no model of the court; disputes are 790 and 793.
- Members are risk-neutral in (i).
- Claims are covered in expectation, not on every date. When a bad date exceeds the cap, 787 pays pro rata.

## Backfill witness and NEGATIVE

- `witness_805`: `I = 10`, `ρ = 1/2`, `κ = 1/2`, `E = 2` (least covering cap
  `1/4`); applies `cover_iff` (iv) by name, and `ic_iff` (i) with `v = 1/2`,
  `b = 2`, `k = 2` (false claim does not pay).
- `negative_805_drop_hEI`: same `I`, `ρ`, `κ` with `E = 20`, dropping `cover_iff`'s
  named hypothesis `hEI` (`E < I`); the threshold side holds (`−2 ≤ 1/2`) while the
  cap pays only `10/3 < 20`, so the covering equivalence fails.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: **mismatch flagged** — this note says PROVED, but the formal header
  carries no Status label to align it to, so the note label is retained only as flagged,
  not as header-confirmed.
- Verification honesty: these backfill additions are **not compiled** (no local build run
  for them) and their axiom audits are **not in evidence**; the compiled/audited counts
  above predate the additions and do not cover them. CI is the verdict.
