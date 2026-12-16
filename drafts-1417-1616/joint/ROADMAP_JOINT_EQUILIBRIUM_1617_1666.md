# Joint Endogenous Equilibrium: Stages 1617–1666

## Objective

Close the boundary identified in the Stage 1028 / 1106–1119 review:
a viable reproduction trajectory and separately optimising subsystems are
not yet one endogenous dynamic equilibrium. The target is a common
fixed point `(S*, a*, p*)` in which household consumption, saving,
labour and ownership choices, firm production and investment, ownership
issuance, dividends, wages, prices, market clearing, financial claims,
institutions and infinite-horizon viability are jointly determined.

## Non-negotiable rules

- Build on the existing base. Import and compose exact modules/theorems;
  duplicate material becomes bridge/interface only or is dropped.
- Every stage: NEGATIVE, non-vacuity witness, supplied-vs-derived table,
  honest PROVED/PARTIAL/OPEN/NEGATIVE label, qualified `#print axioms`.
- No supplied saving share, household saving fraction, non-labour income,
  return sequence, price, issuance rule or Euler supergradient may be
  hidden inside a capstone claim. Each is either derived in the joint
  system or listed as supplied with the label downgraded.
- Compilation alone passes no gate. A stage closes only on
  0-error/0-warning local/lane verdict plus overlap/reuse audit.
- Draft separate on branch `drafts-1417-1616` successor work; no main
  integration or publish without explicit instruction and full gates.

## Exact base to compose

- Stage 1028 `productive_ownership`: ten-property assembly conditional
  on supplied `s`, `kappa_i`, `m_i`.
- Stage 1106 `saving_pinned`: stationary Euler saving share.
- Stage 1107: dividend income inside stationary labour supply.
- Stage 1116: log-owner saving under supplied positive returns.
- Stage 1117: owner optimality along generated return path; nonconstant
  transition saving share.
- Stage 1118: Markov shocks, full depreciation, transversality.
- Stage 1119: concave decentralisation conditional on Euler
  supergradients and transversality.
- Stages 1317–1324: canonical state, household/firm optimality,
  endogenous factor prices, admissible domain, viability kernel.
- Stage 1331: infinite reproduction. ESC 1342–1346. Governance/P9.
- Drafts 1417–1616: post-wage, Full Formula joint Gamma/endogenous
  rules/rights, TEER coordination 1557–1566, finance 1567–1576,
  institutions 1577–1586, viability/existence 1587–1596.

## Milestone 41 — Joint correspondence and fixed-point setup (1617–1626)

| Stage | Module | Question |
|---:|---|---|
| 1617 | `JointEquilibriumTuple` | One canonical `(S,a,p)` tuple: capital, ownership, household resources, finance, institutions, actions, prices. |
| 1618 | `SuppliedPrimitiveAudit1028` | Exact supplied-vs-derived audit of `s`, `kappa_i`, `m_i` in Stage 1028 and downstream uses. |
| 1619 | `HouseholdBestResponseCorrespondence` | Consumption, saving, labour, portfolio and ownership best responses as one correspondence. |
| 1620 | `FirmBestResponseCorrespondence` | Production, factor demand, investment and retained-earnings best responses. |
| 1621 | `IssuanceAndOwnershipCorrespondence` | Issuance supply, investment finance and next ownership distribution as one correspondence. |
| 1622 | `MarketClearingResidualMap` | Goods, labour, capital-service and claim residuals whose zero is clearing. |
| 1623 | `FinanceInstitutionConsistencyMap` | Stock-flow, solvency, recognition, enforcement and governance consistency residuals. |
| 1624 | `JointDomainCompactConvex` | Earned compactness/convexity of the joint state-action-price domain; no truncation caps disguised as economics. |
| 1625 | `JointCorrespondenceRegularity` | Nonempty convex values and upper hemicontinuity, or exact failure boundaries. |
| 1626 | `SubsystemSolutionsNeedNotCompose` | NEGATIVE capstone: household, firm and issuance solutions can exist with no common fixed point. Gate A. |

Gate A: the joint object and residuals are exact; no supplied primitive
is hidden; subsystem-vs-common-solution distinction is machine-checked.

## Milestone 42 — Household transition closure (1627–1636)

| Stage | Module | Question |
|---:|---|---|
| 1627 | `DividendLabourTransition` | Extend 1107 dividend-in-labour from stationary state to transition path. |
| 1628 | `EndogenousNonLabourIncome` | Derive `m_i,t` from ownership dividends and transfers inside the same state. |
| 1629 | `TransitionSavingRule1117Bridge` | Feed 1117 nonconstant saving rule into household budget and aggregate saving. |
| 1630 | `DerivedHouseholdSavingFractions` | Derive `kappa_i,t` from optimisation, wealth, patience and constraints. |
| 1631 | `DerivedAggregateSavingShare` | Derive `s_t` from household rules; recover 1106 stationary pin as limit/special case. |
| 1632 | `JointConsumptionLabourPortfolio` | Consumption, hours, saving and ownership portfolio chosen jointly, not sequentially supplied. |
| 1633 | `EndogenousTransversality` | Transversality from equilibrium prices/wealth dynamics, with boundary failures. |
| 1634 | `EulerSupergradientExistence` | Prove or bound existence of 1119 supergradients for the planner/equilibrium optimum. |
| 1635 | `HeterogeneousPatienceHouseholdClosure` | Heterogeneous patience/wealth without representative-household collapse. |
| 1636 | `HouseholdClosureFixedPoint` | Household block fixed point with dividends, wages, returns and ownership consistent. Gate B. |

Gate B: `s`, `kappa_i`, `m_i` are derived in transition, or the exact
remaining supplied object is named and the label stays PARTIAL.

## Milestone 43 — Firm, issuance and ownership closure (1637–1646)

| Stage | Module | Question |
|---:|---|---|
| 1637 | `EndogenousInvestmentDemand` | Firm investment demand from production, depreciation, prices and finance terms. |
| 1638 | `IssuanceSupplyFromSaving` | New ownership supply generated by derived household saving, not a supplied issuance rule. |
| 1639 | `InvestmentFinanceIdentityJoint` | Issuance plus retained earnings equals investment in the same equilibrium tuple. |
| 1640 | `OwnershipTransitionJoint` | Next ownership distribution from issuance, transfers, inheritance and dilution. |
| 1641 | `DividendWageDerivationJoint` | Dividends and wages derived from one production/ownership state. |
| 1642 | `SupplierParticipationJoint` | Maintenance/supplier participation derived from recognised payment versus cost. |
| 1643 | `EndogenousPriceClearingJoint` | Prices clear goods, labour, capital services and claims simultaneously. |
| 1644 | `StockFlowSolvencyJoint` | Balance sheets, reserves, liabilities and no-double-counting inside the fixed point. |
| 1645 | `RetainedEarningsDistributionJoint` | Reinvestment, reserves and distribution chosen consistently with ownership value. |
| 1646 | `FirmIssuanceOwnershipFixedPoint` | Firm/issuance/ownership block common fixed point. Gate C. |

Gate C: investment is financed by derived saving/issuance and ownership
reproduces without an externally supplied financing rule.

## Milestone 44 — Joint dynamic equilibrium theorem (1647–1656)

| Stage | Module | Question |
|---:|---|---|
| 1647 | `FiniteHorizonJointEquilibrium` | Finite-horizon common fixed point for household, firm, issuance, prices, finance, institutions. |
| 1648 | `InfiniteHorizonJointLimit` | Infinite-horizon limit with transversality and viability preserved. |
| 1649 | `StationaryJointEndogenousEquilibrium` | Stationary joint equilibrium recovering 1028/1106/1107 as special cases. |
| 1650 | `TransitionJointEquilibriumPath` | Non-stationary equilibrium path: the economy chooses the reproduction path. |
| 1651 | `JointEquilibriumUniquenessConditions` | Contraction/monotonicity conditions for uniqueness; exact failure outside them. |
| 1652 | `JointEquilibriumMultiplicityNegative` | NEGATIVE: multiple/no joint equilibria under named parameter/institution regimes. |
| 1653 | `EquilibriumSelectionViabilityKernel` | Which joint equilibria lie inside the reproductive viability kernel. |
| 1654 | `JointEquilibriumStability` | Local/global stability and basin boundaries of the joint fixed point. |
| 1655 | `StochasticJointEquilibriumPartialDepreciation` | Extend 1118 beyond full depreciation inside the joint system. |
| 1656 | `JointEndogenousEquilibriumCapstone` | Primary theorem: common endogenous dynamic equilibrium with supplied-vs-derived table. Gate D. |

Gate D: the capstone either proves the joint fixed point with derived
household/firm/issuance/price objects, or states the exact open
hypothesis and remains PARTIAL. Conjunction of subsystem theorems is
not accepted as closure.

## Milestone 45 — Institutions, generality and release (1657–1666)

| Stage | Module | Question |
|---:|---|---|
| 1657 | `GovernanceInsideJointEquilibrium` | Governance rules and enforcement inside the same fixed point. |
| 1658 | `ClaimConversionPowerJoint` | P9 productive/institutional/constitutional power and claim conversion at equilibrium. |
| 1659 | `ContestabilityEquilibriumBoundary` | Contestability conditions that keep equilibrium reproductive; capture NEGATIVE. |
| 1660 | `MultiSectorJointEquilibrium` | Multi-sector/input-output joint equilibrium without redefining the core tuple. |
| 1661 | `HeterogeneousJointEquilibrium` | Heterogeneous households, firms, owners and institutions. |
| 1662 | `PostWageJointEquilibriumRegime` | Post-wage/autonomous-capital regime as a joint-equilibrium special case. |
| 1663 | `ComparativeDebtOwnershipJointEquilibrium` | Ownership versus debt/grant finance under matched joint-equilibrium assumptions. |
| 1664 | `JointEquilibriumIdentification` | Observable implications and falsifiers distinguishing joint equilibrium from viable-path existence. |
| 1665 | `JointEquilibriumFlagshipTheorem` | Flagship theorem and paper-ready statement with boundaries and negative atlas. |
| 1666 | `JointEndogenousEquilibriumRelease` | Release gate: full build, zero warnings, axiom audit, manifest/docs, identity, DOI. Gate E. |

Gate E: release only after green full build, zero warnings, axiom audit,
release check, manifest/docs sync and identity verification.

## Stopping points

- 1636: household transition closure.
- 1646: firm/issuance/ownership closure.
- 1656: primary joint endogenous equilibrium theorem.
- 1666: institutional/general/release completion.

## Workflow

Draft in 3–4 rolling batches while 1417–1616 lanes/local/fixers run.
Each batch: overlap audit first, exact reuse named, local/lane compile
immediately, errors/warnings fixed same round, resync immediately,
commit fix batches to the separate drafts branch as Shehzad Ahmed only.
Checkpoint strict clean, supplied-vs-derived closure count, lane
utilisation, local current file, errors/warnings by class, reuse
compose/bridge/drop counts, branch head and named blocker.
