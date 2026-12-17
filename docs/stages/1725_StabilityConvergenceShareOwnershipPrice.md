# Stage 1725 -- StabilityConvergenceShareOwnershipPrice

# Stability and convergence: saving share, ownership, price (Stage 1725)

Integrated in v2.34. This stage answers the stability
question left by the gap audit (no convergence of the derived
transition in closure coordinates) at exactly the strength the base
supports, and stops where the kill criterion bites.

**Headline.** Along the Stage 1117 owner path, the dated saving share
`s_t = αβ - (1-β)(1-δ) (K_t / Y_t)` converges to Stage 1106's `s*`
**if and only if** the capital-output ratio `K_t / Y_t` converges to
the stationary ratio `s* / δ` (`share_tendsto_iff_sstar`, composing
Stage 1117 `share_eq_sstar_iff`). Under the same ratio convergence
the rent price converges to `α / (s* / δ)`
(`rent_tendsto_of_ratio`, composing Stage 1117 `rk_mul`, `Ko_pos`,
`Yk_pos`). Ownership shares converge to the equal share geometrically
when the equalising issuance rule has `lam < 1` and issuance is
bounded below (`ownership_converges_geometric`, composing Stage 435
`ShareConvergence.converges` and `path_dev_bound`).

**Kill criterion applied.** Unconditional convergence of the owner
path `Ko` itself for `δ < 1` is not in the base: Stage 1117 states
it as not claimed, and Stage 1009 `LabourConverge.converge_joint`
converges the *constant-`s*` path `capPath`, a different path from
`Ko`. Identifying `capPath` with `Ko`, or adding a supplied
contraction field for `Ko`, would be a new supplied identification;
per the kill criterion this stage labels that residual PARTIAL and
stops. It does not conjoin the constant-share convergence, the
ownership leg (whose issuance path `γ` is not derived from `s_t`
here), and the owner path into one stability claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Stage 1006 hypotheses `H`, patience `β`, depreciation `δ`, initial capital `K0 > 0` | Supplied (base hypotheses) |
| Convergence of `K_t / Y_t` to `s* / δ` | Hypothesis of the iff, not a supplied field; equivalence is the theorem |
| Issuance path `γ` with lower bound `g0 > 0`, mixing weight `lam` | Supplied (Stage 435 hypotheses); `γ` not derived from `s_t` |
| `s_t → s*` iff ratio convergence; rent limit; geometric ownership convergence | Derived |
| Unconditional `Ko` convergence for `δ < 1`; identification of `Ko` with Stage 1009 `capPath`; joint stability of the Stage 1656 tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `pro_rata_no_convergence_NEGATIVE`: at `lam = 1` (pure
pro-rata issuance) ownership shares never move (Stage 435
`pro_rata_fixed`), so from `x0 ≠ 1 / n` there is no convergence to
the equal share. Stability of ownership is a property of the
equalising rule, not of issuance as such.

**Non-vacuity.** `witness_concrete`: at `α = β = δ = 1 / 2`,
`s* = 1 / 6`, the stationary ratio is `1 / 3`, and the dated share
at that ratio equals `s*` exactly.

**Strict witness/NEGATIVE.** `headline_witness` applies the share iff at `α = β = δ = 1/2`, unit mass, income and leisure weights, `A = K0 = 1`, and the ownership leg at unit issuance, `lam = 1/2`, `n = 2`, `x0 = 0`. `lam_one_drop_NEGATIVE` sets `lam = 1` in that ownership model; convergence to the equal share fails. OPEN: the rent leg hypothesis `hratio` is the unproved owner-path ratio convergence and cannot be discharged concretely. No hollow leg in the iff or ownership legs.

**Status: PARTIAL (BRIDGE).** The convergence question for `s_t` and
the rent is reduced exactly to ratio convergence on the owner path,
and ownership convergence is geometric under its stated rule; the
unconditional owner-path convergence that would discharge the ratio
hypothesis remains open in the base.
