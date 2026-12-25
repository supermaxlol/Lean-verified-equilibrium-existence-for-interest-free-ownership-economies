# Next census. People who arrive and leave. Many goods and growth.

Source is main `06fcdc17dc432718baed9c4204576642e5505b83`.
Draft check workflow at main matches `5adff22a`.
No workflow change is needed.
This file is read only.
No Lean file is edited.
It asks what can be reused next.
The target is `CompleteLoopVoteTreeJoin.complete_no_last_date`.
Table A covers people born, entering, or leaving.
Table B starts at stages 872 to 880.
Table B then covers the relevant later sector work.
Headline theorems are listed.
Witness and NEGATIVE theorems are listed only where they block reuse.
Duplicate bridge theorems are named once.
They are not counted twice.

Counts are as follows.
Table A has 16 theorems.
Table B has 28 theorems.
Stages 872 to 880 give 15 of the Table B theorems.
Later relevant work gives 13 of the Table B theorems.
The total is 44 theorems.

## How to read the tables

Dates means the time set in the statement.
Risk means shock risk in the statement.
None means no shock is in the statement.
Wanted means the theorem assumes what an extension must produce.
R means a wanted range or band.
P means a wanted path.
Pr means a wanted price, wage, or return.
No means it does not assume that object.
Yes means it does assume that object.
Part means it assumes part of that object.
Reuse means reuse in `complete_no_last_date`.
A blocker is the first missing join.

## Bundles used in the hypothesis column

A bundle name below stands for every field listed here.
No field is hidden by the bundle name.

PF bundle. Types `I`, `J`, and `G` are finite.
They are nonempty.
`G` and `J` have decidable equality.
Horizon `T` is a natural number.
Economy `E` has utility `U`.
Each `U i` is continuous.
Each upper set of `U i` is convex.
Endowment `omega i t g` is positive for all `i`, `t`, and `g`.
Founding share `theta0 i j` is positive.
Founding shares sum to one for each `j`.
Matrix `A g g'` is nonnegative.
Float `mu` is above zero and below one.
Output set `Y t j` is compact and convex.
Zero is in `Y t j`.
Every output in `Y t j` is nonnegative.

Closed bundle. It is the PF bundle with one change.
Endowment is only nonnegative.
It may be zero everywhere.

Fund bundle. Contribution rate `tau i` is nonnegative.
It is below one.
Evidence share `sigma i` is nonnegative.
Evidence shares sum to one.

Hawkins bundle. Type `n` is finite.
It has decidable equality.
`Productive A` means `A` is nonnegative.
It also gives a positive vector `r`.
It gives `A` times `r` below `r` in every entry.

Self bundle. Type `G` is finite.
`Productive A` gives a positive vector `xb`.
It gives `A` times `xb` below `xb` in every entry.
Nonnegativity of `A` is a separate hypothesis where listed.

Demography data. Economy `e` has ten real fields.
They are fertility, child survival, adult survival, and old survival.
They are household formation and household dissolution.
They are net migration, migration cost, and child cost.
The last field is fixed household cost.
The structure imposes no sign condition.
Each row lists the sign conditions it adds.

Lifecycle data. Household `e` has fourteen real fields.
They are young wage, young hours, peak wage, and peak hours.
They are pension, gross return, discount, and leisure weight.
They are ownership share, revenue, and wage share.
They are consumption floor, initial wealth, and capital value.
The structure imposes no sign condition.

Dynasty data. Economy `e` has eight real fields.
They are gross return, saving rate, estate tax, and heir count.
They are wage income, transfer, entrant dilution, and household count.
The structure imposes no sign condition.

VoteBase bundle. Data `D` has primitives `P`.
It has first shares `x0`, risk numbers `sigma`, and labour `ell`.
It has production data `prod` and work cost `work`.
It has numbers `dc`, `bc`, `tlo`, and `thi`.
It has a voting rule.
`Regular P` gives positive patience and positive technology.
It gives capital share in zero to one.
It gives depreciation at most one and positive first capital.
It gives positive first shares summing to one.
It gives positive labour bound and compute share in zero to one.
It gives positive unit compute cost.
It gives nonnegative capacities with positive total.
`MktReg prod` gives positive capital, compute, and labour shares.
Their sum is at most one.
It gives the compute exponent below one.
It gives positive running cost.
It gives positive, monotone, and continuous demand, base, and output maps.
It gives output below the top map.
It gives rent as compute share less running cost.
It gives rent sign by capacity shortage.
It gives the marginal condition at demand.
`TopReg prod` gives top output at demand at least full output.
It gives top output over capital tending to infinity at zero.
It gives that ratio tending to zero at infinity.
Base fields give patience below one and `sigma` above one.
Labour is nonnegative and sums to one.
Depreciation is in zero to one.
Levy cap `lbar` is nonnegative.
Split bounds obey zero at most `tlo`, `tlo` at most `thi`, and `thi` at most one.
Worst levy on capital is below capital share.
Worst levy on wages is below labour share.
VoteBase fields give nonnegative first shares summing to one.
Each household has labour or first shares.
Work cost is nonnegative at positive capacity and capital.
Work costs sum to the stated share of output.
`dc` is in zero to one and `bc` is positive.
Quota is at least one half.
Vote weights are continuous in claims.

EntryEq bundle. It gives clearing at the active set.
Inactive operators dispatch zero.
No inactive operator gains by entry at any clearing price.
Active rent covers salvage over the horizon.

Firm data. Population `P` has five maps on firms.
They are productivity, fixed cost, capacity, entry cost, and salvage.
The structure imposes no sign condition.

Network bundle. Network `N` has input matrix `A`.
It has factor requirements `B`, factor supplies, and final demand.
Admissible means `A` is nonnegative and productive in the Self sense.
It means `B`, supplies, and final demand are nonnegative.

JointClearing bundle. It gives goods feasibility.
Wage equals marginal labour product.
Rent equals marginal capital product.
Compute price equals unit cost.
Household compute spending equals price times quantity.
Firm compute quantity is its optimum at that price.

Hyp bundle. Types are finite households.
Weights `mu i` and incomes `m i` are nonnegative.
Leisure weights `phi i` are positive.
Capital share `alpha` is in zero to one.
Technology `A` is positive.
One named household has zero income.
That household has positive weight.

InfOK bundle. Levy is nonnegative and at most `lbar` at every node.
Financing is open or closed at every node.
Closures come at most `k` in a row.
Node chances are positive.
Root chance is one.
Child chances sum to the parent chance.

## The core theorem

File `formal/CompleteLoopVoteTreeJoin.lean` has the target.
Theorem `complete_no_last_date` is at line 167.
Types `St`, `I`, `kappa`, and `J` are finite.
`St` and `I` are nonempty and have decidable equality where stated.
It takes the VoteBase bundle.
Each household has labour or patience strong enough at worst return.
Unit levy cost `u` is nonnegative.
The institution starts viable.
Every shock chance is positive after every history.
Chances sum to one after every history.
Levy cost is at most `lbar` at every node.
Closures come at most `k` in a row.
It gives positive floors for capital and capacity.
It gives a plan and claims on the whole shock tree.
It gives vote equilibrium with no last date.
It gives the chain and settlement at every node.
Capital stays in one band at every node.
Capacity stays in one band at every node.
Households are the same fixed finite set at every node.
Goods are one output good with capital and capacity.
No person is born, enters, or leaves the household set.
No sector vector is in the plan.
That is the gap this census measures.

## Table A. People born, entering, or leaving

| File | Theorem | Proves | Every hypothesis | Dates | Risk | Wanted R/P/Pr | Reuse and blocker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `formal/OLGMoney.lean` | `OLGMoney.exists_iff` | A stationary money equilibrium exists exactly under the Samuelson condition. Each generation is born young and then old. | Utility derivative is `c` to power `-gamma` for positive `c`. `gamma`, `beta`, growth `G`, young endowment, and old endowment are positive. | Every generation. Two ages each. Stationary. | None. | No / Yes / Yes. Stationary path and money return `G` are built in. | Reuse the birth and death timing only. It has one type, one good, no production, no votes, and no tree. |
| `formal/DemographyAndMigration.lean` | `DemographyAndMigration.population_accounting` | Next population equals population plus births less deaths. The open form adds net migrants. Growth and stationarity are exact sign tests. | Demography data only. No sign condition is imposed. Stocks are arbitrary reals in the statement. | One step. It can be read at each date. | None. | No / No / No. | Reuse as the population law at each node. It gives no household set, no claims, no labour supply, and no equilibrium. |
| `formal/DemographyAndMigration.lean` | `DemographyAndMigration.generation_dynamics` | Adult population follows the net reproduction rate each generation. It shrinks below one, is fixed at one, and grows above one. | Demography data. Net reproduction rate is positive. Positive adult stock is added inside the sign legs. | All generations `n`. | None. | No / Part / No. The rate is supplied by fertility and survival. | Reuse for a population band test. A rate above one breaks a fixed labour total. A rate below one can empty the labour base. |
| `formal/DemographyAndMigration.lean` | `DemographyAndMigration.household_formation_dynamics` | Steady households are a fixed point. The gap to steady households shrinks by one less dissolution rate each step. | Demography data. Formation rate is positive. Dissolution rate is positive. Fixed household cost is positive. | One step and steady state. | None. | Yes / Part / No. Steady household count is the stated target. | Reuse for household count only. It does not give who the new households are. It gives no shares, votes, or budgets. |
| `formal/DemographyAndMigration.lean` | `DemographyAndMigration.migration_flows` | Migration gain is wage gap less cost. No move gains inside the cost band. Flow conserves total population. Destination capital per person falls and source capital per person rises. | Demography data only for the first legs. Capital, flow, and destination stock are positive inside the dilution leg. Flow is below source stock there. Adults are positive inside the sign leg. | One step. | None. | No / No / Part. Wages are given numbers. | Reuse for entry and exit accounting. Wages must come from the core. Migrants need claims and votes on arrival. |
| `formal/LifecycleHouseholdEconomy.lean` | `LifecycleHouseholdEconomy.wealth_hump` | Wealth rises from young to peak and into retirement. It then falls in retirement under the stated draw. | Lifecycle data. Gross return is at least one. First wealth is nonnegative. Net saving is positive at ages zero and one. Retirement consumption beats income plus the stated wealth draw. | Ages zero to three only. | None. | No / Part / Part. Return and wage profile are supplied. | Reuse age income shape only. Three ages do not give a new cohort each date. No cohort overlaps another in equilibrium. |
| `formal/IntergenerationalOwnershipReproduction.lean` | `IntergenerationalOwnershipReproduction.path_closed_form` | Heir wealth has a closed form around steady wealth. Gaps shrink by persistence each generation. Wealth tends to steady wealth when persistence is nonnegative. | Dynasty data. Heir count is positive. Persistence is below one. Persistence nonnegative is added inside the limit leg. | All generations `n`. Limit at infinity. | None. | Yes / Part / Part. Steady wealth is defined from supplied return and saving. | Reuse for inherited claims of entrants. Return, wage, and saving must come from the core. Heirs are not new voters in the statement. |
| `formal/IntergenerationalOwnershipReproduction.lean` | `IntergenerationalOwnershipReproduction.ownership_share_reproduction` | Equal share is fixed. Share gaps shrink by tax plus dilution each generation. Shares sum to one when the count matches. Shares tend to equal share in the stated range. | Dynasty data. Household count is nonzero. Share sum and count match are added inside the sum leg. Tax plus dilution in zero to one is added inside the limit leg. | All generations `n`. Limit at infinity. | None. | Yes / Part / No. Equal share is the stated target. | Reuse for entrant dilution of shares. Household count is fixed in the target. A growing count needs a new target each date. |
| `formal/Inheritance.lean` | `Inheritance.division_vanishes` | Equal division among at least two heirs sends one line share to zero. | Heir divisor `k` is at least two. First share `x` is arbitrary. | All generations. Limit at infinity. | None. | No / Part / No. Division rule is supplied. | Reuse as a warning. Birth with division alone does not keep entrant shares positive. |
| `formal/Inheritance.lean` | `Inheritance.levy_converges` | An estate levy shared equally sends each share to one over `N`. | Levy rate is positive and at most one. `N` and first share `x` are arbitrary reals. | All generations. Limit at infinity. | None. | Yes / Part / No. Equal share is the stated target. | Reuse for a levy that funds entrants. `N` is fixed. The core levy is on output and votes decide its split. |
| `formal/EntrantDilutionRace.lean` | `EntrantDilutionRace.issuance_race_threshold` | Claims per person fall by claims growth over population growth. They fall strictly when population grows faster. | First claims and population are positive. Claims growth is positive. Population growth is above claims growth. | One step. | None. | No / No / No. | Reuse as the entrant funding test. New claims must grow with people or shares dilute. Issuance in the core is tied to investment. |
| `formal/CompleteLoopExitInfinite.lean` | `CompleteLoopExitInfinite.exit_no_last_date` | The core equilibrium exists. Any one household can stop holding claims at any node. It consumes its claims and income there. It consumes income after. Labour gives positive consumption at every node. | Same hypotheses as `complete_no_last_date`. VoteBase bundle. Labour or strong patience for each household. Nonnegative unit levy cost. Viable start. Positive chances summing to one. Levy cap and closure row bound. | Whole shock tree. No last date. | Yes. Every shock can come after every history. | No / No / No. Bands and prices are produced. | Direct reuse. Leaving means leaving claims. The person stays in the household set and keeps labour income. |
| `formal/CompleteLoopGroupExit.lean` | `CompleteLoopGroupExit.group_exit` | A working group takes out its claims at a node. Goods balance at that node. For each next shock, those who stay have a new vote equilibrium with no last date. Claims left are the new first claims. Leavers hold no claims in the new economy. | Finite shock, household, compute, and enterprise types. Shock and household types are nonempty. VoteBase bundle for `W`. InfOK bundle. Each household has labour or strong patience. Node links hold at the leaving node. Capacity there is positive. Leavers have labour. Stayers have labour or claims there. Claims left are positive. | Whole shock tree after the leaving node. | Yes. Chances and closures are in InfOK. | Part / No / No. A band is produced for those who stay. Node links at exit are assumed. | Closest reuse for leaving. Labour of leavers still counts in the new economy. Removing their labour is the blocker. |
| `formal/CompleteLoopGroupExit.lean` | `CompleteLoopGroupExit.everybody_leaves_NEGATIVE` | If everybody leaves, no vote equilibrium goes on. | Finite types with household type nonempty. Decidable equality on enterprises. Regular primitives. Production is the fixed labour form. Node, plan, claims, and next shock are given. | After one leaving node. No last date is denied. | Part. One next shock is named. | No / No / No. | Blocker. At least some claims and some labour must stay. A date where all old people leave needs entrants already inside. |
| `formal/EntryExitJoint.lean` | `EntryExitJoint.entry_exit_joint_PARTIAL` | Inactive operators dispatch zero. Active rent covers salvage. Entry rent is at most entry cost at any clearing price. A marginal active operator forces salvage at most zero. | EntryEq bundle. Horizon `T` is positive. Operator and input types are finite. Operators have decidable equality. Costs, capacities, entry costs, salvage, input shares, endowment, spending, active set, price, quantity, and dispatch are given. | One active set. Horizon only amortises costs. | None. | No / No / Yes. Price and clearing tuple are supplied. | Firms only. It does not give entry of people. Existence of the tuple is assumed. |
| `formal/HeterogeneityEntryExitESC.lean` | `HeterogeneityEntryExitESC.heterogeneity_entry_exit_esc_PARTIAL` | Entry set is unique at given prices. Entrants cover entry cost and nonentrants do not. Entry set sits inside active and stay sets. ESC receipts and wages match active capacity and input use. | Firm data. Capacity is nonnegative. Entry cost is nonnegative. Salvage is at most entry cost. Prices, horizon, opening stocks, recognition path, and date are given. | One date `t`. Recognition path is given for all dates. | None. | No / Part / Yes. Prices and recognition path are supplied. | Firms only. It gives who is in at given prices. It gives no clearing price and no people. |

Table A finding. No theorem gives a new household set each date in equilibrium.
Demography gives counts and flows.
OLG gives birth and old age in a stationary money economy.
Lifecycle gives three ages for one household.
Inheritance gives shares across generations.
Core exit gives leaving claims with labour staying.
Firm entry gives active sets at supplied prices.
The missing object is a dated household set inside the vote tree.
Each entrant needs labour, claims, patience, risk number, and vote weight.
Each leaver needs a rule for claims and labour removal.
Claims must still sum to capital at each node.
Labour shares must still sum to one or the wage rule must change.
Vote weights and quota must be defined for the new set.
The band proof must survive population growth or decline.

## Table B part one. Stages 872 to 880

| File | Theorem | Proves | Every hypothesis | Dates | Risk | Wanted R/P/Pr | Reuse and blocker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `formal/ProducedCapitalPath.lean` | `ProducedCapitalPath.produced_capital_equilibrium_exists` | Finite horizon equilibrium with many goods. Inputs at one date become goods at the next through matrix `A`. Enterprises maximise spot value. Households optimise over all nonnegative plans. Goods clear each date. Shares clear each transition. | PF bundle. Semi strict quasi concavity of each utility. | Dates zero to `T`. Finite only. | None. Perfect foresight. | No / No / No. Prices and plans are produced. Terminal share price is in the price set. | Reuse goods timing and clearing form. Finite horizon and positive endowments block direct use. No votes, levy, compute, or shocks. |
| `formal/FundedProducedPath.lean` | `FundedProducedPath.funded_equilibrium_exists` | The stage 872 equilibrium holds with a fund in each date budget. Fund wealth identity holds. Fund pays out what it collects. | PF bundle. Fund bundle. Semi strict quasi concavity of each utility. | Dates zero to `T`. Finite only. | None. Perfect foresight. | No / No / No. Prices and plans are produced. | Reuse fund pooling at a node. Rates are fixed by household. Core levy split is voted and state dependent. |
| `formal/ClosedProducedPath.lean` | `ClosedProducedPath.closed_equilibrium_exists` | The many goods equilibrium holds with zero outside endowments allowed. Household wealth is positive each date. | Closed bundle. Semi strict quasi concavity. Survival holds. At each date some enterprise can produce a positive amount of every good. | Dates zero to `T`. Finite only. | None. Perfect foresight. | No / No / No. Prices and plans are produced. | Best finite goods base. Enterprise output sets are primitive. They are not derived from matrix `A` and labour. No last date is missing. |
| `formal/HawkinsSimon.lean` | `HawkinsSimon.hawkins_simon` | Productive matrix is the same as invertible one less `A` with nonnegative inverse. | Hawkins types. Matrix `A` is nonnegative. | No dates. | None. | No / No / No. | Reuse as the sector productivity test. It is static. It gives no dated plan. |
| `formal/HawkinsSimon.lean` | `HawkinsSimon.leontief_unique` | Each nonnegative final demand has exactly one nonnegative gross output. Gross output equals inputs plus final demand. | Hawkins types. `A` is productive. Final demand is nonnegative. | No dates. One production round. | None. | No / No / No. Gross output is produced and unique. | Reuse to solve sector quantities at a node. Final demand must come from households and investment. Factor supply is not checked. |
| `formal/HawkinsSimon.lean` | `HawkinsSimon.price_unique` | Each nonnegative value added vector has exactly one nonnegative price vector. Price equals input cost plus value added. | Hawkins types. `A` is productive. Value added is nonnegative. | No dates. | None. | No / No / Part. Value added is supplied. Prices are produced. | Reuse for sector prices. Wage, rent, levy, and compute rent must supply value added. |
| `formal/SelfReproduction.lean` | `SelfReproduction.leontief_solution` | A productive technology meets each nonnegative consumption vector with a nonnegative gross output. | Self type. `A` is nonnegative. `A` is productive. Consumption is nonnegative. | No dates. One production round. | None. | No / No / No. | Same use as stage 875. Existence only here. Uniqueness is in stage 875 and stage 1070. |
| `formal/SelfReproduction.lean` | `SelfReproduction.reproduction_path` | One stock reproduces itself forever. Each date stock splits into inputs and consumption. Next stock is the same stock. Labour use is named. | Self type. `A` is nonnegative. `A` is productive. Consumption is nonnegative. Labour coefficients are arbitrary reals. | All dates. Constant stock. | None. | Yes / Yes / No. Constant stock and consumption are the path. | Reuse physical feasibility of a stationary sector stock. No household choice, price, vote, levy, or shock. Labour supply is not checked. |
| `formal/SelfReproduction.lean` | `SelfReproduction.ownership_prices` | Nonnegative sector prices exist. Price is return marked input cost plus wage times labour coefficient. | Self type. `A` is nonnegative. Return `pi` is nonnegative. Marked up matrix is productive by rows. Wage is nonnegative. Labour coefficients are nonnegative. | No dates. One price vector. | None. | No / No / Yes. Return and wage are supplied. | Reuse price equation form. Core return and wage must be produced at each node. |
| `formal/SelfReproduction.lean` | `SelfReproduction.no_reproduction` | No nonnegative stock meets consumption when a test vector blocks it. | Self type. Test vector `q` is at most `q` times `A`. Value of consumption at `q` is positive. | No dates. | None. | No / No / No. | Blocker test. Productivity cannot be dropped for positive consumption. |
| `formal/ReproducibleFundedEconomy.lean` | `ReproducibleFundedEconomy.joined_economy` | Funded closed equilibrium, inverse matrix, unique quantities, unique prices, and reproduction hold side by side for one `A`. | Closed bundle. Fund bundle. Semi strict quasi concavity. Survival at each date. Matrix `A` is productive in Hawkins sense. | Equilibrium dates zero to `T`. Reproduction leg has no dates. | None. Perfect foresight. | No / Part / Part. Reproduction stock is separate from equilibrium path. | Do not read as one path. The equilibrium path is not proved to be the reproduction path. That identity is the blocker. |
| `formal/StationaryOwnershipEquilibrium.lean` | `StationaryOwnershipEquilibrium.stationary_ownership_equilibrium` | Stationary many goods equilibrium exists. Stock reproduces a fixed basket. Labour, goods, and ownership clear. Stationary plans beat feasible debt free paths. | Finite goods and households. Households nonempty. `A` nonnegative and productive. Patience in zero to one. Patience times one plus return equals one. Marked up matrix productive by rows. Wage positive. Labour coefficients positive. Basket nonnegative with positive total. Labour supply positive. Ownership shares nonnegative and sum to one. | All dates. Stationary. | None. | Yes / Yes / Yes. Stationary path, wage, and return link are supplied. | Reuse basket clearing and optimality bound. Fixed basket, fixed labour, and supplied return link block core use. |
| `formal/BalancedGrowth.lean` | `BalancedGrowth.positive_balanced_growth` | A productive technology supports positive growth forever. Stock and consumption are positive in every good at every date. | Goods finite and nonempty. `A` nonnegative. `A` productive. | All dates. Growth factor is constant. | None. | No / Yes / No. Balanced path form is the conclusion. Rate is produced. | Reuse physical growth feasibility. No labour growth, households, prices, votes, or shocks. |
| `formal/BalancedGrowth.lean` | `BalancedGrowth.no_balanced_growth` | No nonnegative stock supports balanced growth when a test vector blocks it. | Goods finite. Test vector is at most growth marked test vector times `A`. Value of consumption at test vector is positive. | Balanced path dates. | None. | No / Part / No. Growth factor and consumption are given. | Blocker test. Growth rate is capped by technology. |
| `formal/GrowingFundedEquilibrium.lean` | `GrowingFundedEquilibrium.growing_funded_equilibrium` | Growing many goods equilibrium with a fund exists. Stock, labour, goods, and fund reserve balance each date. Growing plans beat feasible debt free paths. | Finite goods and households. Households nonempty. `A` nonnegative. Growth rate nonnegative. Growth marked `A` productive. Patience in zero to one. Patience times one plus return equals one plus growth. Return marked matrix productive by rows. Wage positive. Labour coefficients positive. Basket nonnegative with positive total. Labour and ownership and evidence shares are nonnegative. Ownership and evidence shares sum to one. Fund share is in zero to one. | All dates. Constant growth. | None. | Yes / Yes / Yes. Growth, wage, labour growth, and return link are supplied. | Closest sector growth equilibrium. It is deterministic and balanced. Core needs node by node shocks, votes, levy, and compute. |

## Table B part two. Relevant later work

| File | Theorem | Proves | Every hypothesis | Dates | Risk | Wanted R/P/Pr | Reuse and blocker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `formal/ProductiveNetwork.lean` | `ProductiveNetwork.network_output` | Each nonnegative final demand has exactly one nonnegative gross output in a productive network. | Goods finite. `A` nonnegative. `A` productive in Self sense. Final demand nonnegative. | No dates. | None. | No / No / No. | Clean node solver for sector quantities. Demand and factor supply must come from the core node. |
| `formal/ProductionChains.lean` | `ProductionChains.chain_tendsto` | Gross requirement of a chain tends to final output over one less coefficient. | Coefficient is nonnegative and below one. Final output is arbitrary. | Tiers tend to infinity. | None. | No / Part / No. One coefficient chain is supplied. | Reuse bound intuition only. One scalar chain is not a sector matrix. |
| `formal/ProductionChains.lean` | `ProductionChains.deep_chain_unbounded` | With coefficient one, gross requirement passes any bound for deep enough chain. | Final output is positive. Bound is arbitrary. | Some finite tier count. | None. | No / Part / No. | Blocker. Unit input coefficient breaks a finite band. |
| `formal/SectorInvestment.lean` | `SectorInvestment.log_allocation` | Log return investment split by weights beats every positive split of the same total. | Sectors finite. Weights positive. Rival split positive. Rival split sums to total `S`. Total is positive. | One date. | None. | Yes / No / Part. Total and return weights are supplied. | Reuse allocation rule only. Returns are not sector prices from production. No goods clearing. |
| `formal/NetworkPrices.lean` | `NetworkPrices.network_prices` | Owner wealth is constant at the patience return. Exactly one wage and price vector meet sector price equations and unit basket cost. | Goods finite. `A` nonnegative. Patience positive and at most one. Return marked matrix productive. Labour coefficients nonnegative. First owner wealth positive. Every unit wage price vector gives positive basket value. | Owner wealth at all dates. Prices at one state. | None. | No / Part / Part. Return is set by patience. Wage and prices are produced. | Reuse numeraire and price uniqueness. One patience number replaces many households. No labour supply choice. |
| `formal/JointGoodsLabourComputeClearing.lean` | `JointGoodsLabourComputeClearing.joint_clearing_consistent` | Factor payments exhaust output. Factor incomes exhaust net output. Compute spending is its Euler share. Consumption plus investment equals factor income. Input bill equals compute spending. | Compute inputs and enterprises finite with decidable equality on enterprises. Technology, capital, and labour are positive. Compute share is in zero to one. Compute price is positive. JointClearing bundle holds. All scalar quantities and input prices and requirements are given. | One date. | None. | No / No / Yes. Clearing tuple and prices are supplied. | Reuse accounting identities at a node. It does not produce the tuple. It is one good. |
| `formal/JointGoodsLabourComputeClearing.lean` | `JointGoodsLabourComputeClearing.existence_conditional` | Clearing wage, rent, price, compute, consumption, and investment exist by construction in slack regime. | Same finite types. Technology, capital, and labour are positive. Compute share is in zero to one. Unit compute cost is positive. Household compute spending equals Euler share at firm optimum quantity. | One date. | None. | No / No / Part. Spending consistency is assumed. Prices are produced. | Reuse slack compute price. Spending consistency is the equation to prove in the core. |
| `formal/MultiSectorProductionNetwork.lean` | `MultiSectorProductionNetwork.gross_exists_unique` | An admissible network has exactly one nonnegative gross output serving final demand. | Sector and factor types finite. Network bundle holds. | No dates. | None. | No / No / No. Final demand is data. Gross output is produced. | Best sector quantity solver. Factor feasibility is separate. Prices and household demand are absent. |
| `formal/MultiSectorProductionNetwork.lean` | `MultiSectorProductionNetwork.feasible_iff_unique_gate` | Feasible gross output exists exactly when the unique serving output fits every factor supply. | Sector and factor types finite. Network bundle holds. | No dates. | None. | Yes / No / No. Factor supplies are the gate. | Reuse as the node feasibility test. Labour and compute supplies must be produced by the core. |
| `formal/InputOutputRequirementMatrix.lean` | `InputOutputRequirementMatrix.headline` | Productive matrix gives positive net output for some nonnegative gross output. | Goods finite with decidable equality. Matrix nonnegative. Matrix productive in Hawkins sense. | No dates. | None. | No / No / No. | Duplicate bridge to stage 875. No new reuse beyond stage 875. |
| `formal/MultiSectorJointEquilibrium.lean` | `MultiSectorJointEquilibrium.multi_sector_joint_equilibrium_bridge_supplied_bundle` | Unique sector gross output dominates final demand. Scalar joint clearing identities hold beside it. | Sector, factor, and compute input types finite. Network bundle holds. Technology, capital, and labour positive. Compute share in zero to one. Compute price positive. JointClearing bundle holds. | One date for clearing. No dates for network. | None. | No / No / Yes. Scalar clearing tuple is supplied. | Side by side only. Sector output is not identified with scalar output, consumption, or investment. That identification is the blocker. |
| `formal/BalancedGrowthPath.lean` | `BalancedGrowthPath.bgp_exists` | Balanced growth path exists in one good economy. Capital, wage, and output grow at supplied rate. Labour, rent, issuance, and shares are constant. | Households finite and nonempty. Hyp bundle. Saving share positive. One plus growth positive. Depreciation plus growth positive. Depreciation below one. Issuance adjustment in zero to one. Type weights positive. Growth, saving, and depreciation are given. | All dates. Constant growth. | None. | Yes / Yes / Part. Growth rate and technology path are supplied. Wage path form is produced. | Reuse detrending idea. Technology growth is exogenous. Population growth is not formalised there. One good only. |
| `formal/BalancedGrowthPath.lean` | `BalancedGrowthPath.converge_growth` | Every growth equilibrium tends to the balanced path in detrended terms. Capital growth factor tends to one plus growth. | Same hypotheses as `bgp_exists`. A detrended stationary state is given. A growth equilibrium path is given. | All dates. Limit at infinity. | None. | Yes / Yes / Part. Stationary state and equilibrium path are supplied. | Reuse convergence form only. Core has shocks and votes. No convergence to one path is claimed there. |

## Findings for reuse in the core

People finding one. Counts are ready.
Population accounting is exact.
Generation dynamics is exact.
Household formation is exact.
Migration flow conservation is exact.
None of these gives a household set at a node.

People finding two. Shares across generations are ready in scalar form.
Division alone sends a line to zero.
A levy can send shares to equal share.
Entrant dilution has an exact threshold.
None of these joins entrant claims to capital at a node.

People finding three. Leaving claims is ready.
One household can leave claims on the whole tree.
A group can leave claims and the rest can go on.
Labour of leavers still stays in both results.
Removing labour is not proved.
Everybody leaving is impossible in the stated core form.

People finding four. Firm entry is not people entry.
Entry sets are proved at supplied prices.
Clearing price existence is not proved there.
A person needs consumption, labour, claims, and a vote.
A firm needs none of those in the same form.

Goods finding one. Sector quantities are ready at one node.
Productive matrix gives unique gross output.
Factor gate gives exact feasibility.
Sector prices are unique for supplied value added.
Final demand, factor supply, and value added must come from the core.

Goods finding two. Finite many goods equilibrium is ready.
Stage 874 allows zero endowments.
It has household optimisation and goods clearing.
It is finite horizon and perfect foresight.
It has no shocks, votes, levy rule, or compute capacity.
Enterprise output sets are not derived from the input matrix.

Goods finding three. Infinite sector equilibrium is balanced only.
Stage 878 is stationary.
Stage 880 grows at a supplied constant rate.
Both use a fixed basket.
Both supply wage and return link.
Neither has node shocks or votes.

Goods finding four. Growth feasibility is ready.
Productive technology supports some positive balanced growth.
The rate is capped by technology.
Labour must grow or labour coefficients must fall.
That labour join is not in stage 879.
Stage 880 supplies labour growth.
Stage 1022 supplies technology growth.

Joint finding. The two extensions meet at labour and claims.
New people change labour supply and vote weights.
New sectors change final demand and factor use.
Growth changes the band that capital and capacity must stay in.
A fixed band cannot hold positive growth forever.
A growing band needs a stated growth factor at each node.
Population growth needs claims growth at the same rate to avoid dilution.
Sector growth needs factor growth at the same rate to pass the gate.

## Blockers in order

Blocker one is the dated household set.
Define households present at each node.
Define birth, entry, death, and exit as set changes.
Define labour, patience, risk number, first claims, and vote weight for entrants.
Define claim payment and labour removal for leavers.

Blocker two is claim and labour accounting at set change.
Claims of present households must sum to capital.
Labour shares of present households must sum to one.
Or the wage rule must use total labour mass.
Vote quota and weights must be defined after each change.

Blocker three is sector demand at a node.
Household consumption must be a goods vector.
Investment must be a goods vector.
Levy and compute use must enter final demand or factor use.
Gross output must then pass the factor gate.

Blocker four is sector prices at a node.
Value added must come from wage, rent, levy, and compute rent.
Prices must feed household budgets.
Return on claims must come from sector output.
The supplied return link in stages 878 and 880 must be removed.

Blocker five is the band under growth and shocks.
Capital band must grow, shrink, or be detrended.
Capacity band must do the same.
Closure rows and levy cap must still hold after detrending.
Patience condition must hold for entrants who never work.

Blocker six is existence with no last date.
Finite horizon stage 874 does not give the tree result.
Balanced stage 880 does not give the tree result.
A new fixed point must join plans, claims, votes, sectors, and set changes.
That is the main new theorem.
The census pieces can supply accounting, quantity solving, price solving, and blockers.
They do not supply that fixed point.
