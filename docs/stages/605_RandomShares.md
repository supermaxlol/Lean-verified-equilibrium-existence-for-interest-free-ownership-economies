# Stage 605 — RandomShares

Status: PROVED

File: [`formal/RandomShares.lean`](../../formal/RandomShares.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 7 linter warnings, not errors).

Closes stage 531's open item "convergence of shares under random returns" (no new contributions).
States i.i.d. with law q; household h's return factor in state s is g h s > 0; ℓ h = E_q[log g h].
(i) `log_ratio_sum`; `step_of_next` links to stage 531's share update. (ii) `ratio_zero_ae`: ℓ h > ℓ k ⇒ x k / x h → 0
a.s. (strong law, as in stage 545). (iii) `share_one_ae`: unique largest ℓ ⇒ that household's share → 1 a.s.
(iv) `tie`: equal ℓ ⇒ mean-zero log ratio, the knife edge (557/592/594/603/604: oscillation, no convergence).
The criterion is the expected LOG return, not the expected return. Not covered: new contributions (e > 0).
