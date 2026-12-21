# Stage 605 — RandomShares

Status: PARTIAL

File: [`formal/RandomShares.lean`](../../formal/RandomShares.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx; 7 linter warnings, not errors).

Closes stage 531's open item "convergence of shares under random returns" (no new contributions).
States i.i.d. with law q; household h's return factor in state s is g h s > 0; ℓ h = E_q[log g h].
(i) `log_ratio_sum`; `step_of_next` links to stage 531's share update. (ii) `ratio_zero_ae`: ℓ h > ℓ k ⇒ x k / x h → 0
a.s. (strong law, as in stage 545). (iii) `share_one_ae`: unique largest ℓ ⇒ that household's share → 1 a.s.
(iv) `tie`: equal ℓ ⇒ mean-zero log ratio, the knife edge (557/592/594/603/604: oscillation, no convergence).
The criterion is the expected LOG return, not the expected return. Not covered: new contributions (e > 0).

## Witness and NEGATIVE

Witness: `ratio_zero_ae_witness` (added in this round; none was
present). Two households, one state with probability one (Dirac
measure on the one-point space), return factors `2` and `1`, share
path `x n = ![2 ^ n, 1]`; `ratio_zero_ae` is applied by name and
almost surely `x n 1 / x n 0 = 1 / 2 ^ n` tends to `0`.

NEGATIVE: `ratio_zero_ae_hgap_drop_NEGATIVE` (added in this
round). The same households and certain state with both return
factors equal to `1` and constant path `![1, 1]`, dropping the
named hypothesis `hgap` (`log 1 = log 1`, not strict); `hg`,
`hm`, `hind`, `hid`, `hlaw`, `hx` and `hstep` are retained. The
conclusion fails: the ratio is constantly `1`, not tending to
`0`.

Limits: the witness has a single certain state, so it does not
probe genuine randomness, the strong law, or `share_one_ae` /
`tie`; the NEGATIVE drops `hgap` by equalising returns, not by
reversing the gap. The label above is corrected from PROVED to
PARTIAL to match the file header (new contributions and the tie
oscillation are not proved in this file). The audit count above
is the actual 6 `#print axioms` declarations (4 before this
round, plus the two added here).
