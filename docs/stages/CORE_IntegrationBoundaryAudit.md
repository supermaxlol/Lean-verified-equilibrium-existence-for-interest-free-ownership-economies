# Integration Boundary Audit: Unified Productive-Ownership Core

Author: Shehzad Ahmed  
Date: 31 December 2026

## Executive finding

The repository already contains substantial proofs for household optimisation, endogenous institutional choice, dynamic ownership, multi-sector production, irreversible investment, secondary-market equity pricing, viability, and state-only Markov policy selection.

The remaining task is not to rebuild those components. It is to prove that the existing flagship constructions are instances of one common dynamic economy with one common state, action correspondence, transition rule, and equilibrium tuple.

The current source does not yet establish that composition. The theorems below are individually meaningful, but their hypotheses and output structures do not identify their witnesses with one another.

## 1. What is already proved

### 1.1 Unified multi-sector productive-ownership economy

Source: formal/CoreUnifiedFlagship.lean

The theorem unified_flagship_economy constructs one infinite-horizon tuple (cT, z, v, a) for a growing multi-sector input-output economy with overlapping generations, endogenous secondary-market equity prices, irreversible physical capital, stochastic institutional closures, household optimality, Euler inequalities, and node-level market and production conditions.

The theorem is already a major integrated result. It should be treated as the economic flagship, not as a collection of independent partial lemmas.

Its conclusion is expressed through VoteEqF and FlagshipNode. The state-dependent plans are indexed by the complete shock-history tree.

### 1.2 Unified self-governing loop

Source: formal/CoreSelfGoverningLoop.lean

The theorem stochastic_self_governing_loop constructs one infinite-horizon tuple (cT, z, a) satisfying Complete, endogenous levy-size voting, levy-incidence and compute-investment voting, and persistence of the specified working/saving coalition.

Its model is built from onTree e x0 (tightRule x0) P D u. It uses the un-grown VData D and a particular tight levy rule. Its hypotheses include the majority-rule and class-share conditions stated in the theorem.

This is not currently the same object as the grown multi-sector W in CoreUnifiedFlagship.lean. The two theorems do not identify their tuples, levy rules, institutional processes, or production primitives.

### 1.3 State-only Markov policy

Source: formal/GeneralMarkovReproduction.lean

The theorem general_markov_equilibrium_policy proves that, for an abstract transition F, safe set K, and equilibrium predicate EqAct, membership in the equilibrium-restricted viability kernel yields a state-only policy Gamma that selects equilibrium actions and preserves viability under every shock sequence.

The theorem markov_equilibrium_viable_iff gives the corresponding equivalence.

This closes the abstract policy-selection problem conditional on kernel membership. It does not by itself prove that the complete state of CoreUnifiedFlagship or CoreSelfGoverningLoop has been encoded as X, that their equilibrium conditions define EqAct, or that their economic transition is F. Nor does it prove that every economically admissible initial state belongs to the relevant kernel.

### 1.4 Canonical embedding

Source: formal/CanonicalCoreEmbedding.lean

The theorem complete_loop_embeds_in_general_theory embeds any VoteBase economy into GeneralOwnership.Economy (Fin 1) I (Fin 1) T and obtains a finite-horizon productive-ownership equilibrium. The CRRA utility is extended below a positive floor by a tangent construction.

The embedding is finite-horizon, one-good and one-sector. The calibrated witness uses T = 2. It does not embed the complete stochastic infinite-horizon tuple from CoreUnifiedFlagship, nor does it carry the complete endogenous institutional ballot process from CoreSelfGoverningLoop into the general theory.

## 2. Why the current results do not yet compose

There are four distinct interfaces to close.

1. **Primitive and process identification.** CoreSelfGoverningLoop uses D and tightRule x0. CoreUnifiedFlagship uses E = grown N D Gamma H w and W = onTree e x0 f P E.det u. A composition must define one common institutional process and prove that the self-governance ballots remain valid under the growth transformation and the multi-sector production environment. The current theorems do not establish this identification.

2. **Equilibrium-tuple identification.** The self-governing theorem returns (cT, z, a), while the flagship theorem returns (cT, z, v, a) with secondary-market claim prices and additional node conditions. No theorem currently proves that the self-governing witness is the governance projection of the flagship witness, or constructs one tuple satisfying both conclusions.

3. **Economic state and transition identification.** GeneralMarkovReproduction is abstract. A concrete application must define a state containing all variables needed to make the transition Markov, including sector stocks, ownership positions, compute capacity, institutional state, and any relevant household or price coordinates. It must then prove that the flagship equilibrium correspondence is a state-action predicate and that the induced transition is exactly the economic transition. The state-only theorem cannot supply these economic definitions automatically.

4. **Infinite-horizon general-theory embedding.** GeneralOwnershipEconomy proves finite-horizon existence. GeneralOwnershipSequential supplies a sequential budget bridge and infinite blocks with supplied shares. GeneralOwnershipClaimTrade proves a root claim market on a depth-one tree with supplied dividend bundles. GeneralOwnershipTreeTrade develops a depth-two strip and leaf-market construction, but its documented boundaries include supplied or strong affordability and box hypotheses, strip-price inequalities rather than general price equality, and missing resale, rebalancing, intermediate-node budgets, Euler equations, profit receivers, output buyers, and investment suppliers. These results do not yet provide an infinite-horizon embedding of the full flagship economy.

## 3. The next proof should be one integration theorem

Do not create another standalone household, voting, or abstract Markov module.

The next target should be a single integration theorem, with a clearly declared common interface:

- A concrete state type containing the complete economic and institutional state.
- A concrete action type containing household, firm, investment, ownership-trading, and governance decisions required by the flagship model.
- A transition function that reproduces the existing capital, ownership, compute, and institutional updates.
- An equilibrium predicate whose witnesses imply the existing VoteEqF, FlagshipNode, and self-governance conditions.
- A viability set and a proof that the flagship equilibrium trajectory lies in its equilibrium-restricted viability kernel.
- A state-only policy theorem applied to this concrete economic system, with the resulting path proved equal to the existing flagship transition on every shock history.

The first milestone is the witness-identification theorem: prove that one tuple satisfies the flagship and self-governance conclusions simultaneously under a common set of primitives. Only after that should the concrete Markov state and policy be built around that tuple.

The general-theory extension should be a separate subsequent milestone. It requires an infinite-horizon general ownership theorem or a valid limiting construction that preserves the household budget, claim-market, production, and institutional conditions. The existing finite-horizon embedding is not a substitute for that result.

## 4. Verification and release status

This document is a source-level integration audit, not a new Lean proof.

The latest main commit reviewed is a0a8cefb88357e1706b719bda0ed8cf5f9eb2925. Main CI run #208 completed successfully. The latest tagged release remains v2.37; the two core closure modules are on main and are not yet part of a newer tagged release.

The theorem-level claims in this audit refer to the named source declarations and their stated hypotheses. A successful main CI run does not establish the unproved cross-module composition described above.

## 5. Authorship

Author: Shehzad Ahmed
