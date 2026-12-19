# Stage 638 — ErgodicShares

Status: PROVED

Scope check: Contributions e are a fixed sequence not depending on the return path, narrower than any contributions. The claims below are limited to what the Lean states.


File: [`formal/ErgodicShares.lean`](../../formal/ErgodicShares.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 13 linter warnings, not errors).

**Claim.** Stages 605/607 for DEPENDENT returns: the state sequence has any shift-ergodic law ν (Markov regimes, persistent booms/busts, long memory). With ℓ h = ∫ log g h (y 0) dν:
- `ratio_zero_ae`: ℓ h > ℓ k ⇒ x k / x h → 0 a.s. (no contributions);
- `share_one_ae`: a unique largest ℓ takes the whole share a.s.;
- `contrib_ratio_zero_ae`: with contributions by anyone but k (stage 531 `next`), a lower-ℓ non-contributor still vanishes a.s.
607's `floor` (contributors survive) is pathwise and needs nothing.
**Proof.** Stage 635's ergodic average replaces the strong law in 605; 607's comparison-path squeeze is reused unchanged.
This closes "convergence of 605/607 under non-i.i.d. returns". Not claimed: the stationary law of contributor shares under dependent returns.
