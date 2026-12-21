# Stage 950: TransitionWorkersSave (off the stationary state, workers want to save)

Status: NEGATIVE

Scope check: The note says ownership would spread during the transition, which the Lean does not show. The claims below are limited to what the Lean states.


File: [`formal/TransitionWorkersSave.lean`](../../formal/TransitionWorkersSave.lean) (5 audited declarations; imports Mathlib, `TransitionPath`, `ModifiedGoldenRule`). Not compiled in this backfill round; no CI verdict in evidence.

In the stationary state a less patient household is right to consume its wage, because
`β_i R ≤ 1` (Stage 907). Along a transition the return moves. This stage shows the condition can
fail.

* `mpk_large`: if `K^(1-α) < b α A`, then `b · α A K^(α-1) > 1`.
* `reach`: any positive stock `x` is reached at date one, from `K_0 = (x / (α A β))^(1/α)`.
* `workers_save`: for every patience `b > 0` there is a starting stock `K_0 > 0` with
  `b · R(K_1) > 1`, where `R` is the date-one marginal product on the path of Stage 945.

So when capital starts low enough, the return is high enough that even an impatient household
fails the no-saving condition `b R ≤ 1`. The hand-to-mouth worker of the stationary state is not
an equilibrium choice along every transition. Whether ownership would
spread during the transition is not shown here.

## Not claimed

The equilibrium transition with several saving households. That is open.

## Backfill audit

Witness: `workers_save_witness` applies `workers_save` by name at
`α = β = b = 1 / 2`, `A = 2`. NEGATIVE: `workers_save_NEGATIVE` drops
the named hypothesis `hb` (`0 < b`) at the same technology and holder
patience, with worker patience zero; then no starting stock breaks the
no-saving condition. Label: the formal header carries no explicit status
label, so the note label NEGATIVE is retained and flagged as unmatched
in the header, not upgraded. Not compiled in this backfill round; no CI
verdict in evidence.
