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

## Backfill witness and NEGATIVE

- `witness_793`: concrete plan (capacity `10`, cost/buffer/outside `1`) and one-buyer,
  one-state economy (income/output `1`), loss `2`, seed contribution `1/2`; applies `empty_ok`
  and the admissibility component of headline `formed_dispute` by name. The cycle system and
  formation equilibrium are supplied as named hypotheses, as in `formed_dispute` itself.
- `negative_793_drop_seed_contribution_pos`: same model with seed contribution `0`, dropping
  `formed_dispute`'s named hypothesis `hτ0 : 0 < τ0`; buffer exhausted, seeded fund `0`, formed
  start not admissible.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: **mismatch flagged** — this note says PROVED, but the formal header carries
  no Status label to align it to, so the note label is retained only as flagged, not as
  header-confirmed.
- Verification honesty: these backfill additions are **not compiled** (no local build run for
  them) and their axiom audits are **not in evidence**; the compiled/audited counts above
  predate the additions and do not cover them. CI is the verdict.
