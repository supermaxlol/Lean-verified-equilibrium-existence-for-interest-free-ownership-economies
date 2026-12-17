# Stage 1717 -- UniquenessConditionsJoint

# Uniqueness conditions, joint (Stage 1717)

Integrated in v2.34. Base is v2.33 through Stage 1666.
This file composes named published base theorems in-proof; it
redefines no equilibrium predicate and imports no neighbouring stage.

**Kill criterion applied.** Uniqueness of the full Stage 1656 joint
tuple would require a new supplied identification field joining this
stationary chosen-labour economy to that tuple. Per the kill
criterion that field is not introduced and no unidentified tuples are
conjoined: the headline is uniqueness of two candidate pairs inside
one economy at one parameter set, and the label is PARTIAL.

**Headline.** `joint_uniqueness_conditions_PARTIAL`: at fixed
parameters, any two positive capital intensities with labour totals
each satisfying the patient holder's Euler condition and the labour
fixed point coincide, by Stage 977 `JointUnique.unique` applied to
each candidate. The conditions are sufficient exactly as in the
base; no necessity is claimed.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `α, A, β, δ, φ, Lw` and both candidate pairs `(k, L)`, `(k', L')` with Euler and labour fixed-point equations | Supplied (Stage 977 hypotheses) |
| `k = k'` and `L = L'`, each pinned to the unique stationary pair | Derived in-proof from `JointUnique.unique` |
| Identification with the Stage 1656 compute tuple / Stage 1024 economy; uniqueness of the full joint tuple; necessity of the conditions | Not claimed; PARTIAL residual (kill criterion) |

**NEGATIVE.** At full sale (`lam = 1`) with equal saving fractions
every simplex split is stationary (Stage 1016
`IntegratedStability.lambda_one_continuum`), so distinct splits are
distinct stationary distributions: uniqueness fails outside the
`lam < 1` / distinct-fraction regime.

**Non-vacuity.** At `α = β = δ = 1 / 2`, `A = 1` the pinned stock
`kstar_d` is positive and satisfies the Euler condition
(`DepreciationGolden.kstar_d_pos`, `golden_rule_d`).

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at `α = β = δ = 1/2`, `A = φ = 1`, `Lw = 0`, both candidates at the pinned stock and labour fixed point. `euler_drop_NEGATIVE` drops the Euler hypothesis at twice the pinned stock; the equality conclusion fails there. No hollow leg; candidate equality is the derived conclusion.

**Status: PARTIAL (COMPOSE). Two-candidate uniqueness inside one
economy proved; full joint-tuple uniqueness not claimed.**
