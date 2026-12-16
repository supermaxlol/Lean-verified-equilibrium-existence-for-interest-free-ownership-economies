# Post-Wage Productive Ownership Economy

## Proposed research programme: Stages 1417–1466

This is a dedicated research branch: the **Post-Wage Productive Ownership
Economy**. It connects directly to the existing work on endogenous
reproduction, ownership, ESC finance and institutional coordination, but
introduces a different fundamental problem:

**How does an economy distribute legitimate claims on production when human
employment is no longer necessary for most production?**

Production, ownership and distribution can become increasingly separated.
Output may remain positive even as human labour approaches zero, while
households still need purchasing power.

This is not a prediction that wages will disappear. It is a theoretical
regime to investigate, alongside intermediate automation scenarios.

## Position in the programme

- This branch begins its conceptual and mathematical foundations as soon as
  the Stage 1331 core (infinite reproducing economy) is stable. It does not
  require finishing every generalisation of the earlier programme first.
- It runs as a **separate branch**, distinct from the main closure and
  general-theory programmes, so its state, assumptions and labels never
  silently mix with theirs.
- The larger direction: first construct an endogenous productive-ownership
  economy; then establish whether that economy can reproduce itself even
  when human labour is no longer its primary source of production or
  household income.
- Standing rules carry over: every stage closes a named gap, lists the
  earlier stages it composes, carries at least one NEGATIVE result and a
  non-vacuity witness, takes its label from the Lean itself, and lists any
  hypothesis changed during a fix. Not every stage becomes a Lean file:
  simulation, empirical, legal and institutional work is distinguished as
  such rather than presented as theorem.

## Three questions, answered separately

1. **Production:** Can an economy produce positive output without human
   labour?
2. **Distribution:** Can households maintain claims on output without
   employment income?
3. **Coordination:** Can ownership, prices, investment, governance and
   settlement jointly sustain the economy?

Proving the first does not prove the second or third. This separation is
the central problem of the branch.

For most of industrial economic history, human labour has been both a
productive input and the primary mechanism through which most households
obtain income. There is no economic law requiring these two functions to
remain connected. Automation could separate them. When that happens, the
fundamental question is no longer simply how to create enough jobs for
everyone; it becomes how people obtain legitimate economic claims on a
productive system that no longer needs their labour.

Scarcity does not disappear in this regime. Land, energy, minerals,
computing resources, desirable locations and human attention may remain
scarce, so pricing, markets, contractual obligations and allocation
mechanisms still matter. A post-wage economy is not necessarily a moneyless
economy.

## Core mathematical model

Introduce a new common state for this branch:

    S_t = (K^AI_t, K^H_t, R_t, E_t, X_t, B_t)

Where:

- `K^AI`: autonomous productive capital.
- `K^H`: conventional productive capital.
- `R`: natural resources.
- `E`: energy and computational inputs.
- `X`: ownership distribution.
- `B`: institutional and financial state.

Production:

    Y_t = F(K^AI_t, K^H_t, R_t, E_t, L_t)

The post-wage regime investigates:

    L_t -> 0,   Y_t > 0

Household income:

    I_{h,t} = W_{h,t} + D_{h,t} + R_{h,t} + T_{h,t}

where `W` is wages, `D` is dividends from ownership, `R` is rental and
other property income, and `T` is government or institutional transfers
(taxes netted where relevant). In the zero-wage regime:

    W_{h,t} = 0

so

    I_{h,t} = D_{h,t} + R_{h,t} + T_{h,t}

The important innovation is to make ownership income endogenous:

    D_{h,t} = Claims(X_{h,t}, Y_t, contracts_t)

Ownership, output and institutional rules jointly determine household
claims. Those claims then influence consumption, saving, investment and
future productive capacity. This creates a feedback system:

    Autonomous productive capital
      -> Production and verified economic events
      -> Ownership claims and distribution
      -> Household consumption and saving
      -> Investment and capital reproduction

The next period's productive state is determined endogenously.

The organising principle shifts accordingly:

    Traditional:  Human labour -> Wages -> Purchasing power
    Post-wage:    Productive activity -> Verified economic state
                  -> Ownership claim -> Distribution

A productive event does not need to be performed by a human for economic
rights to arise. This is where recognition, evidence, contracts, ownership
and settlement become central: trustless execution does not mean trustless
truth, and that applies to machine-generated events as much as to
human-generated ones.

## Research questions

A serious mathematical model should investigate:

1. **Automation dynamics:** How does autonomous capital replace or
   complement human labour?
2. **Ownership dynamics:** Who accumulates ownership of autonomous
   productive assets?
3. **Distribution dynamics:** How do households receive claims on
   production without wages?
4. **Demand dynamics:** Can distributed claims sustain consumption and
   investment?
5. **Reproduction dynamics:** Can the economy maintain and expand its
   productive capital without conventional employment income?
6. **Institutional stability:** Can ownership, governance and distribution
   remain viable under concentration, shocks, resource constraints and
   conflicting claims?

Agent-based modelling and cadCAD are natural complements for simulating
the transition between ownership and distribution systems dynamically,
rather than assuming an ideal distribution mechanism from the beginning.
Simulation results are not proofs and are labelled as such.

## Milestone 21 — Automation and the changing production function

Stages 1417–1421

| Stage | Proposed topic | Research objective |
| ----- | -------------- | ------------------ |
| 1417 | `AIProductiveCapital` | Formalise AI agents, robots, compute and autonomous production as productive capital. |
| 1418 | `HumanMachineTaskSubstitution` | Model which tasks are automated, complemented or retained by humans. |
| 1419 | `EndogenousAutomationChoice` | Derive firms' automation decisions from costs, productivity and constraints. |
| 1420 | `LabourShareTransition` | Characterise wages, labour demand and the labour share as automation progresses. |
| 1421 | `ZeroHumanLabourProduction` | Establish conditions under which positive production is possible with zero human labour. |

**Target:** A general production framework in which human labour is no
longer assumed to be indispensable.

Note the empirical qualification: declining labour share does not
necessarily mean declining wages for every remaining worker, and current
evidence shows substantial task reorganisation with limited large-scale
displacement so far. The milestone studies the limiting regime without
claiming it has arrived.

## Milestone 22 — Autonomous capital formation and reproduction

Stages 1422–1426

| Stage | Proposed topic | Research objective |
| ----- | -------------- | ------------------ |
| 1422 | `AutonomousCapitalInvestment` | AI-directed investment and capital allocation. |
| 1423 | `MachineMaintenanceAndDepreciation` | Maintenance, replacement, obsolescence and physical capital survival. |
| 1424 | `AutonomousEnergyAndComputeSupply` | Energy and computational infrastructure as endogenous production inputs. |
| 1425 | `AutonomousCapitalFinancing` | Finance investment from actual retained production and ownership-based savings. |
| 1426 | `SelfReproducingAutonomousProduction` | Establish conditions for autonomous productive capacity to reproduce itself. |

**Target:** The productive system must maintain and replace its own
machinery, infrastructure and computational capacity. Automation cannot be
modelled as a costless, permanently available input.

## Milestone 23 — Household income without employment

Stages 1427–1431

This is the first major post-wage milestone.

| Stage | Proposed topic | Research objective |
| ----- | -------------- | ------------------ |
| 1427 | `HouseholdIncomeWithoutWages` | Derive household budgets when labour income is absent or negligible. |
| 1428 | `OwnershipDividendDistribution` | Derive household income from ownership claims on productive assets. |
| 1429 | `UniversalProductiveOwnership` | Study mechanisms for distributing productive ownership broadly. |
| 1430 | `NonEmploymentHouseholdEquilibrium` | Establish household consumption and saving equilibrium without employment income. |
| 1431 | `PostWageFiniteEquilibrium` | Assemble autonomous production, ownership-based income, household decisions and market clearing in one finite-horizon economy. |

**Target:** A mathematically specified economy in which people can obtain
purchasing power without employment.

The critical point is that universal productive ownership must be derived
as an institutional arrangement, not assumed to arise automatically from
automation.

## Milestone 24 — Ownership distribution and concentration

Stages 1432–1436

| Stage | Proposed topic | Research objective |
| ----- | -------------- | ------------------ |
| 1432 | `AutonomousCapitalOwnershipDynamics` | Model how ownership of AI capital evolves over time. |
| 1433 | `OwnershipConcentrationUnderAutomation` | Characterise concentration under unequal initial ownership and returns. |
| 1434 | `EndogenousOwnershipExpansion` | Study new share issuance, cooperative ownership and participation. |
| 1435 | `IntergenerationalProductiveOwnership` | Inheritance and ownership distribution without wages as the primary acquisition route. |
| 1436 | `StableBroadBasedOwnership` | Establish sufficient conditions for persistent broad-based ownership. |

**Target:** Explain whether an autonomous productive economy naturally
concentrates ownership or can sustain broad participation under specific
institutional rules.

## Milestone 25 — Aggregate demand and distributional closure

Stages 1437–1441

This is one of the most important research sections.

| Stage | Proposed topic | Research objective |
| ----- | -------------- | ------------------ |
| 1437 | `PostWageAggregateDemand` | Derive aggregate consumption and investment from non-wage household income. |
| 1438 | `OwnershipIncomeAndMarketClearing` | Connect dividends, household purchasing power and goods-market clearing. |
| 1439 | `DistributionDemandStability` | Characterise demand stability under alternative ownership distributions. |
| 1440 | `LiquidityWithoutEmploymentIncome` | Derive household liquidity demand, payments and settlement without wage dependency. |
| 1441 | `PostWageGeneralEquilibrium` | Establish joint household, firm, ownership, financial and goods-market equilibrium. |

**Target:** Determine whether distributed productive claims can sustain a
clearing economy, and identify conditions under which concentrated
ownership creates distributional instability.

The important discipline here is not to assume that falling wages
automatically cause an aggregate-demand collapse. The model must derive
the result from household budgets, ownership income, investment, prices
and transfers.

## Milestone 26 — The transition from wage-based to post-wage economics

Stages 1442–1446

| Stage | Proposed topic | Research objective |
| ----- | -------------- | ------------------ |
| 1442 | `AutomationTransitionPath` | Model gradual automation from a conventional employment economy. |
| 1443 | `WageToOwnershipIncomeTransition` | Derive the transition from wage income to productive ownership income. |
| 1444 | `PostWageCapitalAccumulation` | Establish capital accumulation and investment across transition regimes. |
| 1445 | `PostWageInfiniteReproduction` | Prove infinite-horizon reproduction under specified viability conditions. |
| 1446 | `PostWageDynamicEquilibriumCapstone` | Integrate the complete dynamic transition and steady-state economy. |

**Target:** A single economy that can move from labour-dependent production
to highly automated production without assuming away the transition.

## Milestone 27 — Alternative institutional distribution systems

Stages 1447–1451

| Stage | Proposed topic | Research objective |
| ----- | -------------- | ------------------ |
| 1447 | `ConcentratedPrivateOwnershipRegime` | Baseline model with concentrated autonomous productive capital. |
| 1448 | `UniversalOwnershipRegime` | Household and citizen ownership of productive assets. |
| 1449 | `PublicProductiveCapitalRegime` | Public trusts and publicly owned autonomous productive infrastructure. |
| 1450 | `MixedOwnershipRegime` | Private, cooperative, mutual and public productive ownership together. |
| 1451 | `InstitutionalDistributionComparison` | Compare the regimes under matched production, technology and resource assumptions. |

**Target:** A proper comparative institutional theory rather than assuming
universal ownership is always optimal.

The four regimes correspond to the basic scenarios: concentrated private
ownership (surplus to a small number of owners; concentration, market
power and insufficient purchasing power among non-owners), universal
productive ownership (surplus distributed through ownership claims),
universal basic services and income (public guarantee financed and
accountably allocated), and shared ownership with reduced human working
hours (a transitional arrangement). These are different institutional
responses to the same underlying problem: how people obtain claims on
production.

## Milestone 28 — ESC infrastructure for autonomous production

Stages 1452–1456

This is where the Event–State–Contract framework becomes particularly
important.

| Stage | Proposed topic | Research objective |
| ----- | -------------- | ------------------ |
| 1452 | `AutonomousProductionEventRecognition` | Verify production events generated by autonomous systems. |
| 1453 | `MachineAssetOwnershipAndClaims` | Link machines, productive output and ownership rights. |
| 1454 | `AutonomousContractFormation` | Establish contractual claims generated by machine-mediated production. |
| 1455 | `AutonomousEvidenceAndAccountability` | Address evidence manipulation, AI errors, responsibility and appeals. |
| 1456 | `PostWageESCSettlementEquilibrium` | Integrate production recognition, contracts, ownership and settlement. |

**Target:** A system where economic rights arise from recognised productive
activity rather than requiring a human worker to generate the initial
claim.

This directly extends the recognition, rights, contracts, financing,
ownership and settlement architecture in the existing research. For an
autonomous factory producing a given output, the system must establish
whether the units were actually produced, which assets and resources
contributed, who owns the factory and its equipment, which parties hold
contractual claims on the output, how the surplus is distributed, and who
is responsible when the system makes a mistake or causes damage.

## Milestone 29 — Stability, resilience and economic governance

Stages 1457–1461

| Stage | Proposed topic | Research objective |
| ----- | -------------- | ------------------ |
| 1457 | `PostWageOwnershipGovernance` | Governance over autonomous productive infrastructure. |
| 1458 | `AutonomousProductionSystemicRisk` | Failure propagation across AI production and ownership networks. |
| 1459 | `PostWageDistributionalViability` | Establish minimum viability conditions for households and institutions. |
| 1460 | `AutonomousEconomyCrisisRecovery` | Recovery following major production, energy, compute or institutional shocks. |
| 1461 | `PostWageConstitutionalEquilibrium` | Establish governance stability and economic viability jointly. |

**Target:** An economy that does not merely produce without wages but remains
governable, accountable and resilient.

## Milestone 30 — General theory and independent validation

Stages 1462–1466

| Stage | Proposed topic | Research objective |
| ----- | -------------- | ------------------ |
| 1462 | `PostWageEconomicIdentification` | Derive observable predictions and identify model parameters. |
| 1463 | `PostWageComparativeSimulation` | Simulate different automation and ownership-transition scenarios. |
| 1464 | `PostWageEmpiricalValidation` | Compare predictions with automation, ownership and income data. |
| 1465 | `PostWageFormalTheoryCapstone` | Assemble the general mathematical theory and its negative results. |
| 1466 | `PostWageProductiveOwnershipRelease` | Publish the theory, verification record, empirical results and institutional limitations. |

**Target:** Turn the post-wage economy from an interesting possibility into
a mathematically specified and empirically examinable research programme.

## Stopping points

| Milestone | What can be claimed |
| --------- | ------------------- |
| **1431** | A finite-horizon post-wage economy exists under stated assumptions. |
| **1446** | A dynamic, infinitely reproducing post-wage economy exists under stated conditions. |
| **1466** | A broader theory of post-wage productive ownership has been assembled and independently evaluated. |

**Stage 1446 is the primary mathematical objective.**

That is the point at which it becomes possible to demonstrate something
much more interesting than a thought experiment: a productive economy in
which labour is no longer necessary for household income, productive
assets continue to reproduce, and economic claims are allocated through
ownership and institutional rules.

## Conclusion

The objective of this branch is to formally establish whether a
self-reproducing economy can exist where production is largely automated,
ownership is broadly distributed, and human economic participation is not
conditional on employment.

That question is worth studying independently of whether complete
automation arrives in ten, thirty or a hundred years. It involves
production theory, macroeconomics, property rights, institutional
economics, mechanism design and political economy, and it extends the
programme's central question — whether production, productive ownership,
household saving, investment, governance and settlement can be jointly
determined by real economic activity — into the regime where human labour
is no longer the economy's primary productive input or its primary
distribution mechanism.
