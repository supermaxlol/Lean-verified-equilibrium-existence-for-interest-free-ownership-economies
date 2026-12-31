# Integration Audit Addendum: Markov Interface and Common Witness

Author: Shehzad Ahmed  
Date: 1 January 2027

## Purpose

This addendum sharpens the integration audit after inspecting the complete declarations in GeneralMarkovReproduction.lean, CoreUnifiedFlagship.lean, CoreSelfGoverningLoop.lean, and CoreClaimsForever.lean.

It records one correction and identifies the next formal interface more precisely.

## 1. Existing concrete Markov result

GeneralMarkovReproduction does not contain only the abstract theorem general_markov_equilibrium_policy.

It also contains core_state_only_voteEq. This is a concrete state-only result for the calibrated yearly three-household economy smallW (headsRule (Fin 3)) K q lam, for 0 < lam ≤ 1 / 500. It constructs a VoteEq equilibrium with NodeLinks and a policy

Γ : LoopState (Fin 3) → (Fin 4 → ℝ) × (Fin 3 → ℝ)

whose decisions reproduce the equilibrium at every node. The state is constant along the calibrated path, and the theorem proves the policy equation directly.

This is a genuine concrete application of the state-only policy idea. It must not be described as merely an abstract theorem.

Its scope is nevertheless narrower than the flagship economy: it is a stationary calibrated three-household construction, not the growing multi-sector economy with overlapping generations and secondary-market equity prices.

## 2. The exact distinction between the equilibrium objects

CoreSelfGoverningLoop.stochastic_self_governing_loop returns a witness for Complete in the VInf economy. Complete contains:
- VoteEq for the original allocation economy,
- the full node chain,
- parent-to-child settlement.

CoreUnifiedFlagship.unified_flagship_economy returns a witness for VoteEqF in the secondary-claims economy. VoteEqF extends AllocF, whose allocation conditions include:
- household limits, positivity and optimality,
- aggregate claim clearing v n = ∑ j, a j n,
- capital and compute recursion,
- admissible split and investment shares,
- unbeaten split and investment ballots.

These are related but not definitionally identical structures. In particular, VoteEqF is not itself a proof of Complete, and Complete is not itself a proof of VoteEqF.

A common-witness theorem therefore needs a bridge between the two allocation systems. Existence of one witness for each structure does not prove that the witnesses coincide.

## 3. A useful partial alignment of primitives

The flagship theorem defines:

E := grown N D Γ H w

W := onTree e x0 f P E.det u

The self-governance theorem can be applied to the detrended data E.det if its additional hypotheses are proved:
- VoteBase E.det lbar, already supplied by det_base,
- majority rule on E.det,
- the class and labour-share conditions on E.det,
- institutional viability and budget conditions,
- no cost-surge shocks,
- the tight levy rule and the required positive levy-budget bound.

The flagship process must also use f = tightRule x0 for this identification.

This aligns the underlying onTree process and its detrended primitives. It does not align the equilibrium tuples. The two existence proofs still construct their witnesses by different arguments and return different equilibrium structures.

The correct first target is therefore not yet the full Markov policy theorem. It is a bridge theorem that takes a VoteEqF flagship witness and proves the additional Complete conditions for that same (cT, z, a) under explicit compatibility hypotheses, or else proves that the two allocation systems are incompatible under the proposed common primitives.

## 4. A further Markov issue: history-dependent shock probabilities

The flagship shock probabilities have type:

P : List S → S → ℝ

They may depend on the full preceding shock history. A state-only policy on an economic state that omits this history is not automatically justified.

There are two valid routes:

1. Prove a sufficient-statistic condition: the conditional shock law depends only on a specified current state variable, and prove that the economic transition is Markov in that state.
2. Retain a sufficient statistic of the shock history in the state, and be explicit that the policy is Markov in the augmented state, not necessarily history-independent in the original economic variables.

The second route is formally easier but economically weaker if the augmented state simply stores the entire history. The preferred result is a finite-dimensional or otherwise economically meaningful sufficient statistic.

The state must also retain the variables needed to determine future production, household claims, compute capacity, institutional transitions, and market prices. A proposed state that omits any payoff-relevant variable will not support a valid Markov transition.

## 5. The governance weights are valuation-dependent

A further source inspection identifies the exact reason the existing coalition-persistence proof cannot simply be reused.

In the physical-capital system, the voting share is

`xN_j(n) = ain_j(n) / kN(n)`

where `kN` is the physical capital base. In the secondary-claims system, the voting share used by `MovesF` is

`xM_j(n) = ain_j(n) / vIn(n)`

where `vIn` is the value of claims brought into the node. In `CoreClaimsTree.vIn`, this is the initial capital at the root and the previous node's claim value thereafter.

Thus the same household holdings do not imply the same voting weights. Where both denominators are positive, the exact relation is a common rescaling:

`xM_j(n) = (kN(n) / vIn(n)) * xN_j(n)`.

The coalition's share under each system is therefore measured against a different aggregate base. The original proof `CoreAboveStays.claims_vote` uses physical clearing to establish that the `xN` weights sum to one. The flagship `VoteEqF` instead clears market-valued claims and uses `xM` in its voting rule. A direct transfer needs a price-adjusted coalition threshold and a proof that the relevant valuation denominator is positive at every node.

There is one already-proved boundary case. `CoreClaimsPrice.core_is_one` identifies the two voting systems when the claim-value path equals physical capital and financing is always open. That is a useful special case, not a general solution: the flagship permits non-unit claim prices and financing closures.

The next governance theorem should therefore be stated directly in the secondary-claims system, with its hypotheses expressed in terms of `vIn`, claim prices, and `xM`. It should not silently reuse the physical-capital majority result.

## 6. Next formal milestone

The next milestone is Common Witness Bridge, not another independent equilibrium existence theorem.

It should be split into these declarations:

1. flagship_to_complete_alloc: prove the original VoteEq allocation conditions from the flagship VoteEqF witness, if the definitions and assumptions permit it.
2. flagship_node_chain: derive NodeChain from the same witness using the existing settlement and node-link lemmas.
3. flagship_complete: package the preceding results into Complete without changing cT, z, or a.
4. flagship_markov_state: define a state containing a sufficient statistic for shocks and all economically necessary stocks and ownership variables.
5. flagship_markov_policy: apply general_markov_equilibrium_policy to that concrete transition and prove that the selected policy reproduces the flagship witness.

The first three declarations are the decisive test. If flagship_to_complete_alloc cannot be proved, the issue is not Markov theory. It is a mismatch between the secondary-claims equilibrium and the original Complete allocation system. That mismatch must be resolved or explicitly retained as a model distinction.

## 7. Verification boundary

This is a source-level audit and proof specification. It introduces no Lean theorem and makes no new formal verification claim.

The inspected declarations are on the repository's main branch. The existing core_state_only_voteEq result is already part of GeneralMarkovReproduction; this addendum corrects the scope description and specifies the remaining flagship integration problem.

## Authorship

Author: Shehzad Ahmed
