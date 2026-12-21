# Stage 638 — ErgodicShares

Status: PARTIAL (aligned to the `formal/ErgodicShares.lean` file header, which says PROVED ON PAPER given 634/635 with the Lean draft compiled; this note previously said PROVED — label mismatch flagged)

Scope check: Contributions e are a fixed sequence not depending on the return path, narrower than any contributions. The claims below are limited to what the Lean states.


File: [`formal/ErgodicShares.lean`](../../formal/ErgodicShares.lean). Axiom audits: 5 qualified `#print axioms` (`ErgodicShares.log_sum_atTop`, `ErgodicShares.share_one_ae`, `ErgodicShares.contrib_ratio_zero_ae`, `ErgodicShares.share_one_ae_witness`, `ErgodicShares.share_one_ae_hgap_drop_NEGATIVE`); `evidence/axioms/ErgodicShares.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Claim.** Stages 605/607 for DEPENDENT returns: the state sequence has any shift-ergodic law ν (Markov regimes, persistent booms/busts, long memory). With ℓ h = ∫ log g h (y 0) dν:
- `ratio_zero_ae`: ℓ h > ℓ k ⇒ x k / x h → 0 a.s. (no contributions);
- `share_one_ae`: a unique largest ℓ takes the whole share a.s.;
- `contrib_ratio_zero_ae`: with contributions by anyone but k (stage 531 `next`), a lower-ℓ non-contributor still vanishes a.s.
607's `floor` (contributors survive) is pathwise and needs nothing.
**Proof.** Stage 635's ergodic average replaces the strong law in 605; 607's comparison-path squeeze is reused unchanged.
This closes "convergence of 605/607 under non-i.i.d. returns". Not claimed: the stationary law of contributor shares under dependent returns.

Limits (actual): `share_one_ae` assumes a shift-ergodic probability law `ν` (`hν`), positive return factors (`hg`), a strict long-run log-return gap against every other household (`hgap`), positive holdings (`hx`) and the ratio step law supplied as a hypothesis (`hstep`); `contrib_ratio_zero_ae` additionally takes a fixed contribution sequence `e` not depending on the return path, with `e t k = 0`. The stationary law of contributor shares under dependent returns is not claimed here (640 covers the pathwise all-contribute case).

## Witness and NEGATIVE

`share_one_ae_witness`: one state (`Sx = Fin 1`), `ν = dirac (fun _ => 0)` (shift-ergodicity checked in the proof), returns `![2, 1]`, holdings `![2^t, 1]`; `share_one_ae` applied by name. `share_one_ae_hgap_drop_NEGATIVE`: same state law, returns equalised at `1`, constant holdings `![1, 1]`; `hν`, `hg`, `hx`, `hstep` retained, `hgap` dropped (`log 1 = log 1`), and household `0`'s share is constantly `1/2`, not tending to `1`. The witness is a single-state model: it does not exhibit genuinely dependent returns.
