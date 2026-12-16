# Stage 793 — FormedDispute (formation, the funded cycle and the dispute register in one theorem)

Status: PROVED

File: [`formal/FormedDispute.lean`](../../formal/FormedDispute.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 4 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

**Mechanism.** Date 0 is the accepted voluntary formation (399/404) and its seeded fund (791). The claims register
starts empty: every household's claim is `none` with amount 0. Each later date runs 790's whole-system step. That
step is 788's funded productive date, with admitted claims supplied by the register, and every claim is updated
through filing, attestation, dispute and ruling.

**Proved.**
- `empty_ok`: the empty register meets 790's claims invariant.
- `start_ok`: the formed start is admissible for the whole system.
- `formed_dispute`: from a formation equilibrium there is exactly one evidence-gated path of the whole system.
  - Every date is admissible: savings > 0, capacity ≥ 0, contract values > 0, fund > 0, and the claims invariant holds.
  - A claim paid at any date was attested, and was either undisputed or upheld.
  - No filed claim is ever overpaid.
  - A rejected claim stays rejected and is never paid.
- `formation_dispute`: the same from primitives only, namely the cost-demand condition and the loss bound.

**Not claimed.**
- That the evidence is true in the world (532).
- Joint simultaneous equilibrium of formation and the cycle (see 794).
