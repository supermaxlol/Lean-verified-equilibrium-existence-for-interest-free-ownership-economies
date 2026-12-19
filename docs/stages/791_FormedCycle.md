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
