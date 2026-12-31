# Unified Equation Atlas: Candidate Common Representations

Author: Shehzad Ahmed
Date: 1 January 2027

## Purpose

This is a source-level integration specification, not a Lean proof. It identifies overlapping mathematical representations and proposes a common object plus explicit projection maps. It does not claim that any existing theorem has already been replaced.

Design rule: unify the underlying economic object, but retain distinct units, numeraires, timing conventions, and institutional meanings as typed coordinates or transformations. Each legacy equation must be derivable from the canonical representation. Distinct equilibrium witnesses must not be identified without a common-witness theorem.

## 1. Ownership shares: physical capital and claims value

Existing forms:

- Physical-capital voting share: `xN_j(n) = A_j(n) / K_n`.
- Claims voting share: `xM_j(n) = A_j(n) / V_n`.

Here `A_j` is household ownership, `K` physical capital, and `V` incoming claims value.

Canonical candidate: let `A_n = sum_j A_j(n)` and, when `A_n > 0`, define
`s_j(n) = A_j(n) / A_n`.

Under physical clearing, the aggregate of incoming household units equals physical capital, so the normalised register projects to `xN`.

The claims system requires more care. At a non-root node, the numerator is the same incoming household-unit allocation, whose aggregate is the previous node's claims issuance `v(parent)`; the denominator in `xM` is `vIn = q(parent, v(parent))`, the valuation reader applied to the claims amount. Thus, when the same underlying allocation is used,

`xM_j = [v(parent) / q(parent, v(parent))] * s_j`.

At the root, both incoming bases are the initial physical capital. The claims-based voting weight is therefore not automatically the normalised ownership share: it includes the valuation-reader factor. Only under an additional identity condition such as `q(parent, v(parent)) = v(parent)` do the two weights coincide. This is precisely the kind of representation map we want to formalise, not assume.

Proof obligations: define a shared incoming-unit register; prove the physical clearing projection; prove the claims issuance projection separately; prove denominator positivity at every node; derive the exact valuation-reader factor; retain price-adjusted coalition thresholds. A majority under one weighting need not remain a majority under another.

Status: exact candidate representation, not yet a Lean definition or theorem.

## 2. Physical capital and financial claims: quantity-value decomposition

These are related but not duplicate objects. Physical capital is a productive quantity; a financial claim is a right to a payoff stream.

Canonical candidate: a typed asset state `(Q_n, P_n)` with market value `M_n = P_n * Q_n`, plus a separate ownership/claim allocation over the asset. For multiple sectors, quantities and prices are sector-indexed. Claim value must be derived from rights and payoffs, not defined to equal physical capital.

Proof obligations: identify the exact physical quantity represented by each `z) coordinate; identify the meaning and timing of each `v) coordinate; prove the price map; preserve irreversibility and financing closures; do not impose Tobin's q = 1 outside the existing special case.

Status: typed-state candidate; general quantity-value identification remains open.

## 3. Goods clearing and claims clearing: common conservation schema

Physical goods/capital clearing and secondary-claims clearing both have aggregate conservation form, but different units and timing.

Canonical candidate: for typed market layer `m`, good `g`, and node `n`, define
`Residual(m,g,n) = Supply(m,g,n) - Demand(m,g,n)`.
Clearing is `Residual(m,g,n) = 0`.

The market layer distinguishes physical goods, productive capital, and financial claims. This provides one reusable interface without treating claims as physical goods.

Proof obligations: define typed market indices; derive physical and claims clearing as projections; account for issuance, redemption, transfers, and transaction costs.

Status: schema candidate.

## 4. Household, firm, and aggregate budgets: transfer-cancelling flow ledger

Household budgets, firm cash flows, investment financing, and aggregate resources are all dated flow constraints. Transfers cancel only when payer, receiver, and timing are represented.

Canonical candidate: define `NetFlow(agent, good, n) = Inflows - Outflows`. Sum over agents and prove internal transfers cancel pairwise. Real resource use, external flows, depreciation, and transaction costs remain.

Proof obligations: pair payer and receiver identities; prove transfer cancellation; separate financial transfers from real resource use; derive aggregate resources rather than assume them.

Status: promising accounting interface.

## 5. Growing-level and detrended equations: scale-covariant state

The flagship carries growing-level and detrended quantities. Existing scale-invariance results already relate level and detrended valuations.

Canonical candidate: represent `X_n = G^n * xhat_n` as a scale plus a detrended coordinate, and define transitions on that pair. Recover level and detrended equations by projection. Multiple growth factors require indexed deflators, not an unjustified scalar.

Proof obligations: prove conversions with exact timing for depreciation, investment, population and skill growth; establish positivity; prove transitions commute with detrending.

Status: partially supported; general multi-scale state remains open.

## 6. History trees and Markov state transitions

The flagship is indexed by full shock histories. The Markov theorem uses a state transition. They connect only if the state retains a sufficient statistic for future transitions and payoffs.

Canonical candidate:
`X_n = (sector stocks, ownership register, compute capacity, institutional state, price coordinates, shock sufficient statistic)`
and
`X_{n+1} = F(X_n, action_n, shock_{n+1})`.

If shock probabilities depend on full history, the sufficient statistic must encode that dependence. Dropping history without proof is invalid.

Proof obligations: establish state sufficiency for production, budgets, payoffs, governance and shock probabilities; prove the flagship path follows the transition; prefer a meaningful finite-dimensional statistic over storing all history.

Status: integration target; full flagship embedding remains open.

## 7. Governance, investment, and production: shared transition, distinct predicates

Production, investment, ownership trades, and voting jointly determine the next state. Their decisions can share one transition, but their optimality and voting predicates are not interchangeable.

Canonical candidate: one action tuple
`a_n = (household choices, firm choices, investment, claims trades, governance decisions)`
and one transition
`X_{n+1} = F(X_n, a_n, shock_{n+1})`.

Attach separate predicates for household optimality, firm feasibility/profit, market clearing, investment complementarity, and governance best response/constitutional constraints. A unified equilibrium is these predicates on one shared state and action.

Proof obligations: identify common primitives and institutional process; derive each action coordinate from the same witness; prove claims-weighted governance conditions; establish a common-witness theorem.

Status: directly aligned with the current Core Closure integration audit.

## 8. Equilibrium and viability: equilibrium-restricted transition

The Markov viability framework selects actions satisfying an equilibrium predicate while keeping the state inside a safe set.

Canonical candidate: define `E(X) = {a | Equilibrium(X,a)}`, then define the viable set as states from which an action in `E(X)` keeps every admissible-shock successor in the set.

This does not claim every feasible state is viable.

Proof obligations: define the flagship equilibrium predicate on the common state/action; prove nonempty equilibrium actions on the relevant path or kernel; prove shock-robust successor viability; retain kernel membership as a hypothesis unless nonemptiness is separately proved.

Status: abstract theorem exists; full flagship instantiation remains open.

## Priority order

1. Ownership-share normalization: shortest exact bridge and directly useful for governance.
2. Typed quantity-value representation: prevents conflating productive stocks and financial claims.
3. Common market-conservation schema and transfer-cancelling flow ledger.
4. Scale-covariant state connecting levels and detrended results.
5. Common state/action transition for production, household choice, investment, claims and governance.
6. Equilibrium-restricted viability after the common transition exists.

## Acceptance test

A proposed third equation is accepted only if:

1. It is defined on the same underlying object or an explicitly typed common state.
2. Each legacy equation follows as a projection, normalisation, or special case.
3. Positivity, clearing, measurability, and timing assumptions are explicit.
4. Meaningful differences in prices, units, rights, and institutions are preserved.
5. It is not circularly defined using the old equations as its only content.
6. Lean proofs compile and recover the legacy results from the canonical interface.

## Authorship

Author: Shehzad Ahmed
