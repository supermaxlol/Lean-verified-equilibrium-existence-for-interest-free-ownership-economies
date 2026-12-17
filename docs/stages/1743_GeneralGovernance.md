# Stage 1743 -- GeneralGovernance

# General governance (Stage 1743)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no neighbouring stage.

**Headline.** Governance existence in the base is general over the
governance data: for arbitrary finite governance states/agents,
weights, quotas, proposal map, payoff and discount satisfying the
admissibility package, a mixed stationary voting equilibrium with
an invariant law exists (`general_governance_exists_PARTIAL`, base
`admissible_equilibrium_exists`), and every such equilibrium obeys
the adoption dichotomy -- proposals beating the status quo are
adopted with probability `1`, status-quo-beating proposals with
probability `0`, interior mixing only at indifference
(`general_governance_dichotomy_PARTIAL`, base `adoption_dichotomy`).

**Kill criterion applied.** Weights, quotas, proposals, payoffs and
discount are supplied data, and admissibility is a supplied package:
deriving vote weights from derived ownership shares at derived
incomes, or the menu/amendment rule from the joint tuple, would
need new supplied identification fields. Per the kill criterion
this stage stops at PARTIAL; governance is general over data, not
yet solved inside the equilibrium tuple.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Governance data `d` (weights/quotas/proposal/payoff/discount), admissibility | Supplied |
| Mixed stationary voting equilibrium + invariant law | Derived (`admissible_equilibrium_exists`) |
| Adoption dichotomy at any equilibrium | Derived (`adoption_dichotomy`) |
| Weights = derived shares; menu endogenous; uniqueness | Not claimed; PARTIAL residual |

**NEGATIVE.** Two boundaries, both base exhibits transported:
`no_pure_ballot_NEGATIVE` (matching pennies has no pure ballot
equilibrium -- mixing is necessary in general) and
`equilibrium_not_unique_NEGATIVE` (two pure-adoption equilibria at
the same data -- generality does not select).

**Non-vacuity.** `witness_concrete`: the non-uniqueness exhibit
itself -- equilibria with adoption identically `0` and identically
`1` at identical data.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the existence headline at the concrete base `cycleData` with discharged admissibility. `discount_drop_NEGATIVE` drops the admissibility discount bound at concrete `Fin 1` data with discount `1` and constant payoff `1`; no equilibrium exists there because the value equation reads `V = 1 + V`. Hollow legs: the first two dichotomy legs are structure-field projections (`adopt_of_beats` and `reject_of_beats` of the supplied equilibrium), so the dichotomy headline is PARTIAL as derivation; the existence headline is the derived leg.

**Status: PARTIAL (BRIDGE). Data-general governance existence and
dichotomy at supplied data/admissibility; derived-share ballots
remain open.**
