# Stage 855 — AdversarialEvidenceGE (adversarial evidence, attester stake-slashing, and collusion boundaries inside Stage 846)

Status: PROVED

File: [`formal/AdversarialEvidenceGE.lean`](../../formal/AdversarialEvidenceGE.lean) (6 audited declarations; imports DynamicIntegratedEconomy, SidePayments). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, standard axioms only, no sorryAx)

## Why this stage

Stage 846 (`IntegratedOwnershipEconomy`) integrated claimant-side incentive compatibility
(`ClaimsIncentive.gain ≤ 0`) under supplied error curves `(αe, βe)`, while Stages 541–560 (`StakeSlash`,
`ChallengeRound`, `CoalitionChallenge`, `SidePayments`) analysed attester reporting games in isolation and
explicitly left external bribery open. Here we connect attester stake-slashing and verified challenge rounds
directly to Stage 846's endogenous equilibrium prices `(p, v)` and derive both the positive deterrence
theorems and two sharp adversarial limits.

## Proved

- **Derived verification error curves (`derived_audit_curves_valid`)**:
  the quadratic verification-intensity curves `αAud α₀ σ = α₀ (1 − σ)²` and `βAud β₀ σ = β₀ σ²`
  (`α₀, β₀ ∈ [0, 1]`) satisfy every Stage 846 `OwnershipEconomy` regularity axiom (`Continuous`,
  `ConvexOn ℝ [0, 1]`, `[0, 1]` bounds) and strict claimant IC at `σ = 1` whenever claimant stake is positive.
- **External bribe-proofness threshold (`bribe_proof_iff`)**:
  closes the open external-briber boundary flagged in Stage 560 (`SidePayments`): in a verified challenge
  round with reward `R` and slashed stake `S` (`-S < R`), any external bribe `b` making every liar in a
  deviating set `L = liars r θ` weakly prefer lying requires total outlay at least `(L.card : ℝ) * (R + S)`.
  Conversely, any external briber with budget `B > (L.card : ℝ) * (R + S)` (`L.Nonempty`) has an explicit
  bribe strictly below `B` making every liar strictly prefer lying to telling the truth.
- **Price-dependent bribe deterrence and integrated collusion-proof equilibrium
  (`equilibrium_bribe_bound`, `integrated_collusion_proof_equilibrium`)**:
  when attester rewards, slashed stakes, challenger bonds, and audit costs are specified as physical goods
  baskets `(R_bask, S_bask, D_bask, c_bask)` valued at Stage 846 equilibrium prices `blockD pv d` and satisfy
  coordinatewise stake coverage (`Lfal f d g ≤ k * (R_bask f d g + S_bask f d g)`) and challenger
  profitability (`D_bask f d g + c_bask f d g < ρ * k * S_bask f d g`), there exists a full Stage 846
  integrated equilibrium in which, simultaneously at every fund and operating date:
  1. every challenger strictly profits from disputing any wrong quorum of size `m ≥ k`;
  2. truthful reporting strictly dominates for every individual attester;
  3. no coalition can profit even with arbitrary internal zero-sum side payments;
  4. no rational false claimant (budget bounded by equilibrium false-claim value `val (blockD pv d) (E.Lfal f d)`)
     can profitably bribe any winning quorum of size `≥ k`; and
  5. all Stage 846 equilibrium guarantees (voluntary contributions, production, reserves, claimant-side IC,
     and market clearing) hold simultaneously.
- **Two sharp adversarial boundaries (proved limits)**:
  1. *Unchallenged collusion persists (`unchallenged_collusion_persists`):* without an active challenger (for
     example when `ρ * S * m ≤ D_b + c`), unanimous false attestation `fun _ => !θ` remains a Nash equilibrium
     of the stake-slash game regardless of how large the stake `S` is.
  2. *Bribery breaks attestation under insufficient equilibrium stake (`bribery_breaks_under_low_stake`):*
     whenever equilibrium prices make the false-claim value `val (blockD pv d) (Lfal f d)` strictly exceed
     `k * (R_val + S_val)`, a false claimant can strictly afford a bribe inducing a winning quorum of `k`
     attesters to lie.

## Not claimed

- That physical ground truth `θ` is observed without an independent or trusted check mechanism: the verified
  challenge round's access to `θ` remains an explicit institutional boundary outside mathematics.
