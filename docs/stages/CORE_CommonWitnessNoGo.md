# Common-Witness No-Go Result: Claim Clearing and Unit Prices

Author: Shehzad Ahmed  
Date: 1 January 2027

## Executive finding

The proposed common-witness bridge between the original complete-loop equilibrium and the secondary-claims flagship is not generally available.

There is a direct accounting obstruction. If the same allocation variables z and a satisfy both equilibrium structures, their market-clearing equations force the secondary-claims value v to equal physical capital z[0]. The flagship's endogenous claim price is therefore one at every node. The repository already proves that, above a threshold initial-capital level and under the stated patience and ownership assumptions, no standing secondary-claims equilibrium can have unit claim price at every node.

Consequently, in that parameter region, no single tuple can simultaneously be a Complete equilibrium and a Stands secondary-claims equilibrium.

This is stronger than saying that the current existence proofs have not yet been joined. It rules out the proposed same-tuple bridge under the no-go theorem's hypotheses.

## 1. The two clearing equations

In CompleteLoopVoteTreeJoin.Complete, the votes field is an ordinary VoteEq. Its clearing field is:

z n 0 = ∑ j, a j n

In CoreClaimsForever.VoteEqF, the clear field is:

v n = ∑ j, a j n

If both structures hold for the same z and a, then for every node n:

v n = z n 0

This conclusion uses only the two clearing equations. It does not depend on household optimality, the node chain, or the Markov representation.

## 2. Consequence for the flagship claim price

The flagship defines:

claimPriceL E z v n = E.G ^ n.1 * v n / levZ E z n 0

Since levZ E z n 0 = E.G ^ n.1 * z n 0, and the growth factor is strictly positive, the equality v n = z n 0 implies:

claimPriceL E z v n = 1

at every node.

Therefore any common witness for the two equilibrium structures necessarily satisfies the global unit-price property.

## 3. Existing theorem that excludes this in a parameter region

CoreUnifiedFlagship.flagship_price_one_impossible_NEGATIVE already proves the following.

For a regular productive network, a valid growth construction, an initial owner satisfying the stated positive-ownership and patience conditions, and initial capital above a threshold Kbar, no standing secondary-claims equilibrium can satisfy:

∀ n, claimPriceL E z v n = 1

The theorem is stated for Stands W ... z v a, which includes the secondary-claims equilibrium and the required positive capital and claim-value bands.

Combining Sections 1 and 2 with this existing negative theorem yields the incompatibility result:

- Complete for the same z and a forces v = z[0].
- v = z[0] forces unit claim prices at every node.
- The existing negative theorem excludes unit claim prices for the specified high-initial-capital parameter region.
- Hence no common tuple can satisfy both Complete and Stands in that region.

This is a proof route for a short Lean theorem. It should be formalised as a new negative integration theorem, with all hypotheses of flagship_price_one_impossible_NEGATIVE exposed explicitly.

## 4. What this does and does not rule out

It rules out the proposed bridge that tries to use the exact same z and a as a witness of both the original Complete equilibrium and the secondary-claims Stands equilibrium in the no-go parameter region.

It does not rule out:

1. A common model with a different clearing definition that distinguishes physical capital from market-valued claims.
2. A reformulation of Complete in which the secondary-claims market is an explicit primitive and the household budget and voting conditions are rebuilt around it.
3. A mapping between two different equilibrium tuples, provided the mapping preserves the relevant economic interpretation and does not falsely identify market value with physical capital.
4. A common-witness result in parameter regions where the unit-price no-go theorem does not apply.

The right integration strategy is therefore to preserve the distinction between physical capital and market capitalisation, not to force them to be equal.

## 5. Revised research sequence

1. Formalise the same-tuple incompatibility theorem from the two clearing equations and flagship_price_one_impossible_NEGATIVE.
2. Identify which parts of the self-governing loop depend on physical-capital clearing and which can be restated in terms of claim market value.
3. Build a secondary-claims self-governing equilibrium structure with separate variables for physical capital, claim value, and the price ratio.
4. Re-prove the levy-size, levy-incidence, compute-investment and coalition-persistence results in that structure, or prove exact transfer lemmas where the definitions permit.
5. Only then connect the resulting secondary-claims system to the Markov policy theorem.

Do not attempt to prove flagship_to_complete_alloc by treating VoteEqF.clear as the original VoteEq.clear. They are different equations, and the difference is economically substantive.

## 6. Verification status

This document is a source-level mathematical audit and a specification for the next Lean theorem. It does not claim that the incompatibility theorem has already been added to Lean or compiled.

The underlying equations and the unit-price negative theorem are existing declarations in the main branch.

## Authorship

Author: Shehzad Ahmed
