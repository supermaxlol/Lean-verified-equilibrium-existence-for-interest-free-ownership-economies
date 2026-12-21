# Stage 830 — JointConstitution (the companions of 823 inside one theorem)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded)

File: [`formal/JointConstitution.lean`](../../formal/JointConstitution.lean) (5 theorems; imports UnanimousTranche, GeneralEvidence, IncomeFixedPoint, ReserveChoice, LossReserve). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

## Setting

823 derives the constitution with one fund patience, a linear test family, no other second-date income and one
shock. 824–827 and 829 each relax one of these. Here they hold together for one economy:

- the evidence technology is any continuous pair `α(σ)`, `β(σ)` (824);
- members have their own patiences `δ_h < 1`, and the fund buys the production tranche (820) from a seller of
  patience `δ_s` below every member's (825);
- members have other second-date income `y_h > 0`, so contributions depend on the return they expect (827);
- claims arrive every date, bounded by `Lmax` (826, 829).

## Proved

- **`joint_constitution`.** There is a test `σ*` and a return `R*` such that:
  1. false claims do not pay at `σ*`, and `σ*` gives the largest net productive inflow `n` among such tests;
  2. `(R* − 1) S(R*) = n`, and each member's contribution `τ_h(R*)` is optimal at `R*`: the return members expect is
     the return the fund pays under fair shares;
  3. the tranche price lies between the seller's valuation and the fund's contributions `S(R*)`, and every member,
     paid in proportion to its contribution, gains from the purchase;
  4. with capacity `C = Lmax` and any reserve `T > 0` (and `Lmax < I = S(R*) + n`), the 806 constitution has fund
     `I + T`, capacity `Lmax` and payout `I − Lmax`, pays every claims path bounded by `Lmax` in full at every date,
     and no capacity that does so (for any reserve) pays more.

## Not claimed

- `σ*` is shown to maximise the net inflow `n`, not member welfare: with other income `R*` need not be unique, so
  welfare is not shown to rise with `n` (822's welfare result is for the case without other income).
- Uniqueness of `σ*` or `R*`; a transition between steady states.
- The every-path criterion is stated, not derived (829).
- The energy-to-compute fund is in Stage 831, not in this theorem.

## Witness and NEGATIVE

Witness and NEGATIVE were already present in the formal file, so no formal change was made in this round.

- `joint_constitution_witness` gives concrete primitives.
  Two households have patiences `1 / 2` and `3 / 4`.
  Wealth is `4` and other income is `1 / 4` for each household.
  The evidence functions are `σ / 4` and `σ / 2`.
  Every headline hypothesis is discharged jointly.
  The headline is applied by name.
- `joint_constitution_NEGATIVE` keeps the same primitives.
  It changes only the tranche share to `g = 100`.
  This drops the named hypothesis `hcap`.
  The seller valuation is `200 / 3`.
  Total contributions stay below `8`.
  So the tranche price leg cannot hold.
  The full headline conclusion is false.
