# Stage 838 — RegimeChange (the constitution across a change of primitives)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no stronger claim, and no label is upgraded).

File: [`formal/RegimeChange.lean`](../../formal/RegimeChange.lean) (6 theorems, 6 audited declarations; imports UnifiedConstitution, ConstitutionTransition, Witness832). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence. The witness/NEGATIVE pair was already in-file, so the formal file is unchanged in this round.

## Setting

The economy runs under old primitives until date `t0` and under new ones from then on. The old regime has claims
bound and capacity `L0`, reserve `T`, and an investor holding a share `β0` of the energy project's revenue. The new
regime is any set of primitives satisfying the hypotheses of 832, with a larger claims bound `L1 > L0`.

## Proved

**`regime_change`**, in one statement:

1. **The new constitution exists.** 832 applied to the new primitives gives an optimal energy allocation, a best
   evidence test, and a return `R ≥ 1` at which contributions solve `(R − 1) S(R) = n`, with every household's
   contribution optimal. By 833 its numbers are unique.
2. **Claims across the change.** Keeping the old capacity for `k` dates after `t0` pays every claims path within the
   changing bound exactly when `k (L1 − L0) ≤ T` (835). At every date, the 806 constitution with the capacity then in
   force pays members `I t − C t`.
3. **The old investor's claim.** An ownership share `β0 ≤ 1` of revenue has no shortfall on any revenue path,
   whatever the new regime does to revenue (`own_survives`). A fixed claim `Q` falls short exactly at the dates when
   revenue is below `Q` (`fixed_short_iff`). The old share still meets the investor's required receipt `Q` iff
   `β0 ≥ Q / M1`, the new least share (`old_share_meets`). Otherwise the investor bears the change, with no default
   and no renegotiation.

## Supplied

- The new primitives and the fact that they satisfy 832's hypotheses.
- The phase-in length `k` and the switch date `t0`.
- Income paths above the capacity in force.

## Not claimed

- The best phase-in length.
- Convergence of any adjustment process to the new constitution.
- Welfare comparisons between the regimes.
- Prices between regimes. Stage 839 derives prices inside each regime.

## Witness and NEGATIVE

- `regime_change_witness` gives concrete primitives.
  The new regime uses the stage 832 witness primitives.
  The old claims bound is `1 / 2` and the new bound is `1`.
  The switch date and phase-in length are both `1`.
  Income is `2` and revenue is `1` at every date.
  The old ownership share is `1 / 2`.
  Every headline hypothesis is discharged jointly.
  The headline is applied by name.
- `regime_change_NEGATIVE` keeps the same primitives.
  It changes only the required receipt to `Q = 100`.
  This drops the named hypothesis `hQz`.
  The optimal energy value is `3`.
  The return equation would then need a negative left side.
  Its left side is non-negative.
  So the full headline conclusion is false.
