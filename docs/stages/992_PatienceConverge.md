# Stage 992: PatienceConverge (households that save by patience: the share path converges, ordered by patience)

Status: PROVED

File: [`formal/PatienceConverge.lean`](../../formal/PatienceConverge.lean) (8 audited declarations; imports Mathlib, `ManySaverConverge`, `ManySaverOrder`). Not compiled in this backfill round; no CI verdict in evidence.

Stage 885 showed that a log saver with patience `β_i` carries the fraction `β_i` of its total
wealth into the next date, and it put that rule on one path with issuance: the joint path
`s ↦ issue(β s / Σ β s)`. It proved that a stationary split exists. It left uniqueness and
convergence open. Stage 909 showed that this joint path is the many-saver map of Stages 984 to 990
with saving fractions `κ = β`. So those stages apply.

Assume `γ > 0`, `0 ≤ λ < 1` and `β_i > 0` for every household.

* `joint_eq_path`: the joint path of Stage 885 is the many-saver path with `κ = β`.
* `joint_converges`: there is exactly one stationary split, and the joint path converges to it
  from every starting split on the simplex, including splits where some households hold nothing.
* `joint_rate`: the distance falls geometrically, with the factor `ρ < 1` of Stage 986.
* `patience_order`: in the limit, a strictly more patient household holds a strictly larger
  share. Equally patient households hold equal shares (`patience_tie`).
* `limit_floor`: in the limit every household holds at least `(1 - λ)γ/n/(1 + γ) > 0`, however
  impatient it is.

So with the saving rule that log utility gives, ownership does not concentrate on the most
patient household. It settles at one split, ordered by patience, with a positive floor for
everyone.

## Not claimed

Stage 885 also showed that this rule can require borrowing against future grants. The path with
the no-borrowing limit binding is Stage 993. Utility other than log, where the saving fraction
depends on returns, is not covered.

## Builds on

Stages 988 (`ManySaverConverge`) and 970 (`ManySaverOrder`), both imported, Stage 885
(`GrantSaving`), Stage 909 (`ConstrainedShares`) and Stages 984 to 990.

## Backfill audit

Witness: `joint_converges_witness` applies `joint_converges` by name
at two households with patience `![2, 1]`, `γ = 1`, `λ = 0`: a unique
stationary split reached from every starting split. NEGATIVE:
`joint_converges_NEGATIVE` drops the named hypothesis `hl1`
(`lam < 1`) in the same model with `λ = 1`; the joint path stays at
its starting split, so no one split is reached from both `![1, 0]`
and `![0, 1]`, and the conclusion fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
