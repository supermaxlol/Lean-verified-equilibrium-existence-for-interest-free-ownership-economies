# Stage 975: JointResources (where output goes in the economy with chosen labour)

Status: PROVED

File: [`formal/JointResources.lean`](../../formal/JointResources.lean) (4 audited declarations; imports Mathlib, `LabourCapitalCRS`). Not compiled in this backfill round; no CI verdict in evidence.

Capital per unit of labour `k > 0`, total labour `L > 0`, worker labour `L_w`. The holder earns
the net return `ρ = (R(k) - 1) k` per unit of labour on capital `kL`, plus the wage on its own
hours `L - L_w`. Workers earn the wage on `L_w`.

* `resources`: holder consumption `ρL + w(L - L_w)`, worker consumption `w L_w` and replacement
  of worn capital `δ k L` add up exactly to output `A (kL)^α L^(1-α)`.
* `holder_cons_pos`: if the holder's hours are non-negative and `ρ > 0`, its consumption is
  positive.

So the joint stationary state of Stage 966 uses all output and no more: nothing is created or
lost between production, wear, and the two kinds of household.

## Not claimed

That consumption equals income out of steady state.

## Backfill audit

Witness: `resources_witness` applies `resources` by name at
`α = 1 / 2`, `A = 2`, `δ = 0`, `k = 1`, `L = 1`, `Lw = 0`: holder
consumption, worker consumption and replacement of worn capital add
up exactly to output. NEGATIVE: `holder_cons_pos_NEGATIVE` drops the
named hypothesis `hh` (`Lw ≤ L`) in `holder_cons_pos` at the same
`α`, `A`, `δ`, `k` and `L` with `Lw = 3`; the holder's consumption
expression is `-1`, so its positivity fails, while the other
hypotheses of `holder_cons_pos` still hold.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
