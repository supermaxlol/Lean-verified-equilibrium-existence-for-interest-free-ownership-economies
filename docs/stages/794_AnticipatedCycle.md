# Stage 794 — AnticipatedCycle (formation and the cycle solved together, correct expectations at the handoff)

Status: PROVED

File: [`formal/AnticipatedCycle.lean`](../../formal/AnticipatedCycle.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 9 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

**What it changes.** In 791 formation is solved first, and the cycle starts from its result. Buyers value date 1 at
the formation economy's payoff `income_s + a · output_s`. The cycle actually hands them `(1 − τ₀) · res_i`, after
the realised loss, the buffer and the contribution to the fund. Here the two are solved together. The loss rule
`L(s)` and the contribution `τ₀ ∈ (0,1)` are fixed. The anticipating economy (`antEconomy`) gives each buyer the
date-1 payoff the cycle will deliver: income `(1 − τ₀) income_s` and per-unit output
`(1 − τ₀)(output_s − unitLoss(L(s)))`.

A joint equilibrium (`Joint`) has three parts:
- a price `q` and holdings `a` that form a voluntary formation equilibrium of the anticipating economy;
- for every formation state, a path that starts from 791's seed built from the same `a`;
- each such path is an evidence-gated path of the 788 cycle.

**Proved.**
- `unit_le`, `future_eq`, `seed_ok'`: supporting lemmas. Planned date-1 wealth equals the seeded savings.
- `joint_consistent`: expectations are correct. In every state each buyer's planned date-1 wealth equals its
  realised date-1 savings in the cycle.
- `joint_path`, `joint_admissible`: every state of every path is admissible.
- `joint_unique`: at most one joint equilibrium. Price, holdings and every path coincide.
- `joint_exists`, `joint_iff`: a joint equilibrium exists if and only if 399's cost-demand condition holds in the
  anticipating economy.

**Not claimed / OPEN.**
- Buyers value only the cycle's date-1 savings. The formation objective is 399's two-period CRRA, so the
  contribution to the fund, and later reserve income and dividends, are not priced at formation.
- A fully forward-looking formation valuation of the whole cycle (an infinite-horizon fixed point) remains OPEN.
- `L(s)` and `τ₀` are given, not chosen.
