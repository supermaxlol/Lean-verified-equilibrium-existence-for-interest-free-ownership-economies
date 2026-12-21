# Stage 791 — FormedCycle (formation as date 0)

Status: PROVED

Scope check: Note says the long-run fund floor holds, but Lean gives it only under a supplied dividend lower bound d. The claims below are limited to what the Lean states.


File: [`formal/FormedCycle.lean`](../../formal/FormedCycle.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 5 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

**Mechanism.** Date 0 is the accepted voluntary formation of stage 399. Buyers choose CRRA optima, the issue clears
and funds cost, buffer and outside option. A state and a loss `L` are realised, and the buffer absorbs the loss
first. Each buyer's resources are 399's `resources`, restated with the same formula because 399's module depends
on files that exist only in the published tree. The fund is seeded by a mechanism: the remaining buffer
`max(B−L,0)` plus a contribution `τ₀ ∈ (0,1)` of every buyer's resources.

**Proved.**
- `seed_ok`: the date-0 state is admissible. The fund is above zero even when the loss exhausts the buffer.
- `seed_accounts`: savings + fund = resources + remaining buffer.
- `formed_cycle`: from a formation equilibrium there is exactly one gated path of 788's cycle, every date is
  admissible, and the long-run fund floor holds.
- `formation_to_cycle`: the same from primitives only, namely the cost-demand condition and the loss bound.

**Not claimed.**
- That formation preferences are the cycle's preferences; the setup family is supplied.
- Joint simultaneous equilibrium of formation and the cycle.
- Optimal `τ₀`.

## Backfill witness and NEGATIVE

- `witness_791`: concrete plan (capacity `10`, cost/buffer/outside each `1`) and one-buyer
  economy (income and output `1`), loss `2`, seed contribution `1/2`; applies `seed_ok` and
  `seed_accounts` by name. The formation equilibrium is supplied as the named hypothesis `he`,
  exactly as in `seed_ok` — it is not constructed in the witness.
- `negative_791_drop_seed_contribution_pos`: same model and equilibrium hypothesis with seed
  contribution `0`, dropping `seed_ok`'s named hypothesis `hτ0 : 0 < τ0`; the buffer is
  exhausted, the seeded fund is `0`, and admissibility fails.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: **mismatch flagged** — this note says PROVED, but the formal header carries
  no Status label to align it to, so the note label is retained only as flagged, not as
  header-confirmed.
- Verification honesty: these backfill additions are **not compiled** (no local build run for
  them) and their axiom audits are **not in evidence**; the compiled/audited counts above
  predate the additions and do not cover them. CI is the verdict.
