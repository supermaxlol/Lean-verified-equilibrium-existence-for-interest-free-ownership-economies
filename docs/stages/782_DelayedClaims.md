# Stage 782 — DelayedClaims: delayed payment and strategic filing in the claims pool (685's remaining items)

Status: PARTIAL

File: [`formal/DelayedClaims.lean`](../../formal/DelayedClaims.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 10 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## Setting
This is stage 502's pool: claims are paid in full when the fund covers them, and pro rata otherwise. Here the unpaid
part of a claim is carried forward as a backlog and claimed again next period. The unspent fund is carried forward
as a reserve. In period `t`, `c_t ≥ 0` is the inflow to the fund and `L_t,h ≥ 0` are the new allowed claims.

## Delay
- `path_nonneg`: backlogs and the reserve stay nonnegative.
- `net_eq`: backlog minus reserve equals the starting position plus cumulative (new claims − inflow).
- `back_res`, `no_idle`: after each period, the backlog is the positive part of that net position and the reserve
  is the negative part. The pool never holds a reserve while it owes a backlog.
- `cleared`: as soon as cumulative inflow covers cumulative claims, every claim filed up to then has been paid in
  full.
- `clear_by`: if inflow exceeds new claims by `m > 0` every period, the backlog is gone by any `t+1` with
  `(t+1)·m ≥ ΣB_0 − r_0`.
- `no_loss`: payments so far plus the backlog equal all claims filed. No claim is lost.
- `fund_accounts`: payments so far plus the reserve equal all inflow. Nothing leaks.

## Strategic and state-dependent filing
- `pay_mono`: what the pool pays a claimant rises with the amount the claimant files, for any fund and any filings
  by others.
- `full_filing_best`, `full_filing_expect`: suppose disputes cost the share `φ ≤ 1` of what is paid. Then filing
  the full allowed claim is a best reply in every state. It is therefore also optimal in expectation, under any
  beliefs and with state-dependent filing. Stage 513 (`truthful`) already shows that exaggerating does not pay when
  `1 ≤ a F`. Together they make filing exactly the allowed claim optimal.

## Not claimed (OPEN)
- Strategic timing: holding a claim back to file it in a later period, when the fund is larger. The pro-rata rate
  depends on when everyone files, and that game is not solved here.
- The inflow `c` is taken as given. It is not tied to the loop's endogenous contributions in a single combined
  statement.

## Witness / NEGATIVE backfill (check-first, this round)

No concrete witness/NEGATIVE pair was present in
`formal/DelayedClaims.lean`; added
`DelayedClaims.full_filing_best_witness` (fund `F = 3`, others
file `O = 1`, dispute-cost share `φ = 1/2`, allowed claim `ℓ = 2`,
filing `x = 1`: net payment `1/2 ≤ 1`, by `full_filing_best`
applied by name) and
`DelayedClaims.full_filing_best_without_phi_le_one_NEGATIVE`
(same `F`, `O`, `ℓ`, `x` with `φ = 2`, dropping the named
hypothesis `hφ : φ ≤ 1`; net payments are then `-1` and `-2`, so
the conclusion fails), each with a qualified `#print axioms`.
**Label mismatch flagged:** this note said PARTIAL while the
module header carried no status label; the header has been
aligned to `Status: PARTIAL.` so header and note agree (strategic
timing above stays OPEN). Honest status of this round: the
additions are **not compiled** (no local compile run) and the new
axiom audits are **not in evidence** until a compile/CI verdict
covers them; the compiled/audit evidence above is for the
pre-existing declarations.
