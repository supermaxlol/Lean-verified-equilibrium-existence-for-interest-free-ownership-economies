# Stage 808 — RiskTransfer (ownership moves revenue risk to the investor; it does not remove it)

Status: PROVED

File: [`formal/RiskTransfer.lean`](../../formal/RiskTransfer.lean) (9 theorems; imports `ShockIncidence`). Status: **compiled** for the pre-backfill release version only (fresh build of the release in CI: 0 errors, 0 warnings, 7 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx); the backfill declarations below were not compiled in this round and their axiom-audit output is not in evidence.

## Setting

This stage is the counterweight to 807. Debt with face `D ≥ 0` pays the investor `min D r`. Ownership with share
`α ∈ (0, 1]` pays `α r`. Write `t = D / α`.

## Proved

- **(i) `low_states`.** In every state with `0 ≤ r ≤ t`, debt pays the investor at least as much as ownership.
- **(ii) `high_states`.** In every state with `r ≥ t`, ownership pays at least as much. So the difference
  `min D r − α r` crosses zero exactly once, from above, at `t`.
- **(iii) `low_strict`.** If `0 < r < D` and `α < 1`, ownership pays the investor strictly less than debt. In that state
  debt takes all of the revenue.
- **(iv) `owner_low`, `owner_floor`.** In states with `r ≤ D` the owner is never worse off under ownership. Under ownership
  the owner keeps a positive amount whenever `r > 0` and `α < 1`. Under debt the owner keeps nothing whenever `r ≤ D`.
- **(v) `investor_total`, `zero_state`.** Both contracts divide `r` exactly. When `r = 0` both pay nothing, so the loss in
  the worst state falls on whoever holds the claim.

Together with 807 (iii): at equal expected value, debt protects the investor in bad states and ownership protects the
owner. Under debt the shortfall falls on the owner, the creditor or the public. Under ownership the loss is shared in
proportion.

## Not claimed

- The investor's attitude to risk is not modelled. Investors may require a higher expected share to accept ownership.

## Backfill

`risk_transfer_witness` applies `low_states`, `high_states`, `low_strict` and `owner_floor` by name at `α = 1 / 2`, `D = 4` (low state `r = 4`, high state `r = 12`, strict state `r = 2`). `low_states_without_alpha_le_one_NEGATIVE` drops the named hypothesis `hα1 : α ≤ 1` of `low_states` in the same model (`α = 2`, `D = 10`, `r = 4`). Qualified `#print axioms` lines for both are in the source; they were not compiled in this round and audit output is not in evidence. Label check: the formal header carries no explicit PROVED/PARTIAL label, so the note's Status: PROVED has no header label to align to — mismatch flagged, label retained for the proved headlines.
