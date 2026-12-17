# Stage 1721 -- GovernanceBallotEquilibrium

# Governance ballot equilibrium at derived shares (Stage 1721)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1716 closure drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
equilibrium predicate and imports no neighbouring stage.

**Headline.** `governance_ballot_equilibrium_PARTIAL` sets the
ballot weights of the Stage 1337 governance data to the derived
ownership successor shares
`OwnershipShareMap.shareSuccessor par con γi x` (constant across
constitutions) and composes
`MarkovPerfectGovernanceExistence.admissible_equilibrium_exists`,
`equilibrium_value_bound` and `adoption_dichotomy` at that data:
a mixed stationary voting equilibrium with invariant law, value
bound and adoption dichotomy, at vote weights that are derived
shares, not a supplied weight field. Admissibility of the weights
is derived from `OwnershipShareMap.successor_simplex_floor`.

**Kill criterion applied.** Quotas, proposal/agenda, payoff and
discount remain supplied fields of `GovernanceData`, and payoff is
not derived from derived incomes `m_i` in this statement.
Deriving them would need new supplied fields identifying payoff
with the economic tuple, so per the kill criterion the stage
stops at PARTIAL and does not conjoin this ballot tuple with the
Stage 1656 compute tuple or any income tuple.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `par`, validity, constitution bounds, issuance `γi`, current shares `x` on the simplex | Supplied |
| Quotas, proposal, payoff, discount, payoff bound and their admissibility inequalities | Supplied fields/hypotheses; kill-criterion residual |
| Vote weights `= shareSuccessor par con γi x`, on the simplex | Derived (Stage 1257 successor; `successor_simplex_floor`) |
| Ballot equilibrium, invariant law, value bound, adoption dichotomy | Derived in-proof (Stage 1337 theorems named above) |
| Payoff/menu derived from derived incomes; identification with Stage 1656 tuple; constitution-varying weights | Not claimed; PARTIAL residual |

**NEGATIVE.** Ballot equilibrium need not be unique
(`negative_equilibrium_not_unique`, Stage 1337): derived weights
do not select a unique adoption rule.

**Non-vacuity.** Concrete admissible ballot data at equal derived
weights `![1/2, 1/2]`, quota `1/2`, zero payoff, discount `1/2`.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline on the stationary witness parameters with constitution floor `0`, issuance `1/4`, unit shares, quotas `1/2`, identity proposal, zero payoff, discount `1/2`. `discount_drop_NEGATIVE` sets discount `2` and payoff bound `1`, dropping `discount < 1`; the value-bound leg is unsatisfiable. No hollow leg; quotas, proposal, payoff and discount are supplied as stated.

**Status: PARTIAL (COMPOSE). Ballot equilibrium at derived
ownership-share weights; agenda/payoff/quotas supplied, no
identification with the economic tuple claimed.**
