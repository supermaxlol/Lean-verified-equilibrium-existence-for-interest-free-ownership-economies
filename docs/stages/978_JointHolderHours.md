# Stage 978: JointHolderHours (the holder's hours in the joint stationary state)

Status: PROVED

File: [`formal/JointHolderHours.lean`](../../formal/JointHolderHours.lean) (5 audited declarations; imports Mathlib, `HolderIdleThreshold`, `HolderHoursResponse`). Not compiled in this backfill round; no CI verdict in evidence.

Combine Stage 974 (holder hours `L* - L_w = (w - φρL_w)/((1+φ)w + φρ)`) with Stage 976 (`ρ/w`
in deep parameters) at the joint stationary state.

* `hours_nonneg_iff`: the holder's stationary hours are non-negative exactly when
  `φ L_w α (1-β) ≤ (1-α)(1 - β(1-δ))`.
* `hours_pos_iff`: they are strictly positive exactly when the strict inequality holds.
* `more_workers_less_holder`: more worker labour strictly lowers the holder's stationary hours.

So a patient holder with a large workforce, or a high value of leisure, chooses not to work.
Whether it does is decided by `α, β, δ, φ, L_w` alone.

## Not claimed

The corner case is not re-solved here: when the condition fails, the formula gives negative hours, and the true choice is zero hours (Stage 965, `idle_if`).

## Backfill audit

Witness: `more_workers_less_holder_witness` applies
`more_workers_less_holder` by name at `α = 1 / 2`, `A = 2`,
`β = 1 / 2`, `δ = 0`, `φ = 1`, raising worker labour from `0` to
`1 / 2`: the holder's stationary hours strictly fall. NEGATIVE:
`more_workers_less_holder_NEGATIVE` drops the named hypothesis `hφ`
(`0 < φ`) at the same `α`, `A`, `β`, `δ` and worker labour values with
`φ = 0`; the stationary wage and capital income are both `1` and the
holder's hours are `1` in both cases, so the strict fall fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
