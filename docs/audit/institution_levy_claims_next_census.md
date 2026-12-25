# Second next census. Institution, levy, claims, jumps, outcomes, groups, prices, recognition.

Source is branch head `5d993584d44fa352bf19a728ce5da700db70c5c4`.
Its base is main `06fcdc17dc432718baed9c4204576642e5505b83`.
This file sits beside `people_goods_next_census.md`.
It is read only.
No Lean file is edited.
Only what Lean states is listed.
Headline theorems are listed.
Witness and NEGATIVE theorems are listed only where they block reuse.
Duplicate bridge theorems are named once.
They are not counted twice.

Counts are as follows.
Table A has 8 theorems.
Table B has 8 theorems.
Table C has 6 theorems.
Table D has 5 theorems.
Table E has 7 theorems.
Table F has 5 theorems.
Table G has 6 theorems.
Table H has 6 theorems.
The total is 51 theorems.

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
Reuse means reuse in the complete loop with no last date.
A blocker is the first missing join.

## Bundles used in the hypothesis column

A bundle name below stands for every field listed here.
No field is hidden by the bundle name.
The VoteBase and InfOK bundles are as in the first census.
They are repeated in short form here.

VoteBase bundle. Data has primitives, first shares, risk numbers, and labour.
It has production data and work cost.
It has split bounds and a voting rule.
Regular primitives give positive patience and technology.
Capital share is in zero to one.
Depreciation is at most one.
First capital and labour bound are positive.
First shares are positive and sum to one.
Compute share is in zero to one.
Unit compute cost is positive.
Capacities are nonnegative with positive total.
Market regularity gives positive factor shares summing to at most one.
Demand, base, and output maps are positive, monotone, and continuous.
Rent and marginal conditions hold as stated there.
Top regularity gives the two limit conditions stated there.
Patience is below one and risk numbers are above one.
Labour is nonnegative and sums to one.
Levy cap is nonnegative.
Split bounds obey zero, lower, upper, one in order.
Worst levy shares are below factor shares.
Each household has labour or first shares.
Work cost conditions and quota at least one half hold.
Vote weights are continuous in claims.

InfOK bundle. Levy is nonnegative and at most the cap at every node.
Financing is open or closed at every node.
Closures come at most `k` in a row.
Node chances are positive.
Root chance is one.
Child chances sum to the parent chance.

Viability bundle. `InstitutionalViability x` is five legs.
Evidence leg is provenance sound and admissible evidence.
Authority leg is coverage, separation, and independent verification.
It also gives a common standard, capture share below one half, and budget cover.
Appeal leg is meaningful appeal.
Revision leg is append only archive and valid amendment.
It also gives decision provenance in the successor archive.
Access leg is path eligibility and resilient participation.
It also gives alternative access and the critical gate.

SameCharter bundle. Only date and governance may differ.
Evidence integrity, verification, and observed date may differ.
Successor archive, standard, and facilities may differ.
Budget and the four administration costs may differ.
All other fields are the same as the viable start.

Passing bundle. No lasting cost surge comes.
Each extra bill is at most reserve `R`.
No extra bill comes on a cut date.

Lasting bundle. Each extra bill is at most reserve `R`.
No extra bill comes on a cut.
Lasting surges on each history are at most `N`.

Keeps bundle. Each levy is at most `hi`.
A state with budget below one administration gets at least two administrations.

InProportion bundle. All patience values are equal.
All curvature values are equal.
First claims equal labour for each household.

PriceCapacity bundle. No household type grows.
Compute demand at first capital and unit cost fits total capacity.

FeedbackClosure bundle. From each good state with prescribed shares, one derived step exists.
The step lands in the good set.
Constitution and access are the governance successors.
Next shares are the prescribed next shares.

## Table A. Bad institution start, staying in, viability kernels, OWRV links

| File | Theorem | Proves | Every hypothesis | Dates | Risk | Wanted R/P/Pr | Reuse and blocker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `formal/CompleteLoopWitnesses.lean` | `CompleteLoopWitnesses.nonviable_start_NEGATIVE` | Captured governance is not viable. The institution survives with chance zero. | No hypothesis. The state is the canonical state with captured governance. | All dates in the survival claim. | Yes. Survival chance is zero. | No / No / No. | Blocker. A bad charter start is not repaired by the core. Repair needs a charter change first. |
| `formal/InstitutionStaysIn.lean` | `InstitutionStaysIn.any_shock` | One covered full repair puts the institution back in order. No list of shocks is needed. | Start is viable. Shocked state keeps the same charter. Levy `f` covers two administrations less budget. | One step. | Yes. Any shocked state with same charter. | No / No / No. | Reuse after a bad date. It does not repair a bad charter. Charter powers stay fixed. |
| `formal/InstitutionStaysIn.lean` | `InstitutionStaysIn.charter_NEGATIVE` | If one office holds all powers, no action and no shock gives viability next. | One named office is a canonical holder. It holds all powers in the matrix. Action and disturbance are arbitrary. | One step. | Yes. Any disturbance. | No / No / No. | Blocker. Separation of powers must come before levy repair. Money does not fix capture. |
| `formal/CompleteLoopJoins.lean` | `CompleteLoopJoins.complete_start_in_kernel` | The complete core start is in its OWRV kernel. Every kernel state fits compute demand in capacity. | Primitives are regular. PriceCapacity bundle holds. Institution start is viable. | All horizons in kernel sense. | Part. Kernel moves are named. No shock law is in this statement. | No / No / Part. Unit compute cost is in PriceCapacity. | Direct reuse. Kernel membership is derived here. It needs viable start and PriceCapacity. |
| `formal/CompleteLoopWitnesses.lean` | `CompleteLoopWitnesses.start_outside_kernel_NEGATIVE` | Dropping PriceCapacity can put the start outside the kernel. | No hypothesis. It is one concrete economy. Output coefficient is high. | Start state. | None. | No / No / No. | Blocker. Viable institution alone is not enough. Growth and capacity must also fit. |
| `formal/CompleteLoopJoins.lean` | `CompleteLoopJoins.kern_eq_successorKernel` | The OWRV kernel of the ESC system is the image of the successor viability kernel. | Parameters, governance menu, and domain bounds are given. Types are finite with nonempty household and enterprise types. | All dates in kernel sense. | None. Moves are selections. | Yes / Part / No. Bounds and menu are supplied. | Reuse as the OWRV link. It does not identify that kernel with the vote tree band. |
| `formal/GeneralViabilityKernel.lean` | `GeneralViabilityKernel.general_viability_kernel_PARTIAL` | Every post fixed set sits in the kernel. Membership is an infinite derived path in the domain. | Finite types with nonempty household and enterprise types. Parameters, menu, and bounds are given. Set `S` sits in its predecessor set. State `s` is given. | All dates. | None. | Yes / Part / No. Bounds are supplied. Path is produced. | Reuse kernel maximality. Bounds are not derived. Tuple path identification is missing. |
| `formal/OWRVUpkeepBridge.lean` | `OWRVUpkeepBridge.sustainable_iff` | A compute project kernel is nonempty exactly when replacement fits and rent covers upkeep. | Price `q` is positive. Loss, band, and replacement cap are nonnegative. | All dates. | None. Constant prices. | Yes / No / Yes. Band and rent are supplied. | Reuse upkeep test. It is one project. It has no votes, levy, or shocks. |

Table A finding. Repair from a bad date is proved.
Repair from a bad charter is disproved in the capture case.
Kernel membership is derived for the complete core start.
That derivation needs viable start and PriceCapacity.
OWRV and successor kernels match for the ESC system.
No theorem joins that kernel to the vote tree equilibrium band.

## Table B. Levy size, administration cost, reserve vote, voting rule and quota vote

| File | Theorem | Proves | Every hypothesis | Dates | Risk | Wanted R/P/Pr | Reuse and blocker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `formal/CompleteLoopAmendSizeExact.lean` | `CompleteLoopAmendSizeExact.size_exact_equilibrium` | Equilibrium with no last date votes on split, investment, and exact levy size. Least size keeping financing open is unbeaten. Smaller sizes beat it and close financing after a quiet date. | Finite shock type with decidable equality and nonempty types. VoteBase bundle. All labour is positive. Rule is majority rule. Start is viable. Budget is at most one administration. No lasting surge. Chances are positive and sum to one. Unit cost is positive. Two administrations fit under levy cap. | Whole shock tree. No last date. | Yes. Every shock after every history. | Part / No / No. Menu is restricted to sizes keeping financing open. | Closest levy size vote. Menu restriction is not itself voted. Hours and output do not move with size here. |
| `formal/CompleteLoopAmendSizeExact.lean` | `CompleteLoopAmendSizeExact.unrestricted_menu_NEGATIVE` | With zero on the menu, zero wins at first date and closes financing. | Same hypotheses as size exact equilibrium. Administration cost is positive. | First date in a no last date equilibrium. | Yes. | No / No / No. | Blocker. Own dues voting does not guard the lower end. A guard rule is still needed. |
| `formal/CompleteLoopRepairReserve.lean` | `CompleteLoopRepairReserve.reserve_buys` | A passing extra bill leaves financing open exactly when bill is at most reserve. Next levy is one administration plus bill. | Start is viable. Administration cost is positive. Budget is at most one administration plus reserve. No lasting surge. History and next shock are given. Next shock is not a cut. | One step after any history. | Yes. Shock type is general. | No / No / No. Reserve size is a rule input. | Reuse reserve accounting. Reserve is not voted here. Each reserve size works separately. |
| `formal/CompleteLoopRepairReserveInfinite.lean` | `CompleteLoopRepairReserveInfinite.reserve_no_last_date` | Vote equilibrium with no last date under passing bills and a reserve. Capital and capacity stay in bands. Stock is at most one administration plus reserve. | Finite nonempty shock type. VoteBase bundle. Each household has labour or strong patience condition. Unit cost nonnegative. Start viable. Budget at most one administration plus reserve. Passing bundle. Chances positive and sum to one. Levy cap covers two administrations plus reserve. | Whole shock tree. No last date. | Yes. Passing bills may come often. | Yes / No / No. Bands are produced. Reserve is supplied. | Reuse with reserve rule. A vote on reserve size is missing. Lasting surges are missing. |
| `formal/CompleteLoopAmend.lean` | `CompleteLoopAmend.amended_loop_keeps` | Any procedure rewriting levy rule inside Keeps limits keeps finite tree vote equilibrium and chain. One band serves all such procedures. | VoteBase bundle. Unit cost nonnegative. Then for each finite shock type, start viable, no reachable lasting surge, chances nonnegative and sum to one, cap fits, first rule in Keeps, procedure keeps Keeps. | Finite trees of every length. | Yes. Finite shock trees. | Yes / No / No. Band is produced. Limits are supplied. | Reuse rule change form. Procedure is any function. Who votes for which rule is separate. No last date form is missing. |
| `formal/CompleteLoopAmendGuard.lean` | `CompleteLoopAmendGuard.raise_never_carries` | A motion lowering no dues and opening no shut gate does not carry. | Quota is at least one half. Next claims are nonnegative. Curvature above one. Discounted prices positive. Plans are best. Shut gates stay shut. Dues change term is at most zero for all. | One motion at one node. | Part. Prices over tree are given. | No / No / Yes. Prices and returns are given. | Reuse upper limit guard. It does not guard lower limit. Whole economy comparison is missing. |
| `formal/CompleteLoopAmendForever.lean` | `CompleteLoopAmendForever.voters_guard_the_limit` | Motion to end levy for good carries at no low stock node. This needs non decisive impatient set. | Finite nonempty shock type. VoteBase bundle. All labour positive. Top power condition holds. Start viable. No lasting surge. Chances positive and sum to one. Unit cost nonnegative. Cap fits. Levy rule in Keeps. Inside conclusion, stock below two administrations and impatient set not decisive. | Whole shock tree. No last date. | Yes. | Part / No / No. Keeps limits are supplied. | Reuse lower limit guard. Only ending for good is covered. Quota itself is not voted. |
| `formal/CompleteLoopAmendShare.lean` | `CompleteLoopAmendShare.vote_decides_share` | Same economy gives opposite small owner share move under claims votes and work votes. | No hypothesis. It is one concrete two date economy. | Two dates. | None. | No / No / No. | Shows voting rule matters. Nobody votes on the rule. Long run is not claimed. |

Table B finding. Levy size can be voted with a guarded menu.
Reserve size is still a rule, not a vote.
Levy rule can be rewritten inside limits on finite trees.
Upper and lower limits have separate guards.
No theorem votes on quota itself in the core.
No theorem votes on voting weights in the core.
Rule choice changes shares in the concrete case.

## Table C. New claims allocation, grants, part sold

| File | Theorem | Proves | Every hypothesis | Dates | Risk | Wanted R/P/Pr | Reuse and blocker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `formal/VotedOwnership.lean` | `VotedOwnership.issue_simplex` | Issuance keeps shares nonnegative and summing to one. | Household type finite and nonempty. Issuance rate and pro rata part are in range. First shares are a distribution. | One issuance step. | None. | No / No / No. | Reuse allocation accounting. Part pro rata and part equal is the rule form. Price and production are absent. |
| `formal/VotedOwnership.lean` | `VotedOwnership.equal_part_floor` | Equal part gives each household at least the stated floor after issuance. | Household type finite and nonempty. Issuance rate nonnegative. Pro rata part nonnegative. First shares nonnegative. | One issuance step. | None. | Yes / No / No. Floor formula is conclusion. | Reuse grant floor. Floor is zero if pro rata part is all or issuance is zero. |
| `formal/GrantSaving.lean` | `GrantSaving.joint_floor` | With saving step then issuance, each share stays above floor from date one. | Household type finite and nonempty. Issuance and pro rata part in range. Patience positive. First shares are a distribution. | All dates from one. | None. | Yes / Part / No. Saving path form is supplied. | Reuse grant with saving. Borrowing limit binding path is not this path. |
| `formal/GrantKeepsEveryone.lean` | `GrantKeepsEveryone.grant_contrast` | Without grant, less patient share tends to zero. With any equal grant part, it does not. | Household type finite and nonempty. Issuance positive. Pro rata part in zero to below one. Patience positive. First shares distribution. More patient household starts positive. | All dates. Limit. | None. | No / Part / No. Joint path form is supplied. | Reuse grant need. Where shares settle is not claimed. Core claims also pay consumption. |
| `formal/VotedOwnership.lean` | `VotedOwnership.low_beats_iff` | Lower pro rata rule beats higher exactly when weight below equal share exceeds weight above. | Household type finite and nonempty. Issuance positive. Lower rule below higher rule. Weights and shares given. | One vote on next share. | None. | No / No / No. | Reuse allocation vote test. Voters are myopic. They see next share only. |
| `formal/IssuanceLevers.lean` | `IssuanceLevers.floor_zero_iff` | Grant floor is zero exactly when all is pro rata or issuance rate is zero. | Household count positive. Issuance rate nonnegative. | One step formula. | None. | No / No / No. | Blocker test. Part sold pro rata alone gives no floor. Equal part must be positive. |

Table C finding. New claims split is proved as share accounting.
Equal grant part gives a positive floor.
All pro rata gives concentration to patient households.
Vote on split is myopic in that model.
No theorem sells part of new claims for goods in the core.
No theorem prices the grant part in the core.
Issuance tied to investment still needs that join.

## Table D. Lasting jumps and hours vote

| File | Theorem | Proves | Every hypothesis | Dates | Risk | Wanted R/P/Pr | Reuse and blocker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `formal/CompleteLoopRepairLasting.lean` | `CompleteLoopRepairLasting.lasting_no_last_date` | Vote equilibrium with no last date under bounded lasting jumps and passing bills. Bands hold. Uses of output are named. | Finite nonempty shock type. VoteBase bundle. Labour or strong patience for each household. Unit cost nonnegative. Start viable. Budget at most one administration plus reserve. Lasting bundle. Chances positive and sum to one. Cap covers highest levy. | Whole shock tree. No last date. | Yes. Lasting jumps bounded per history. | Yes / No / No. Bands produced. Jump bound supplied. | Closest lasting jump result. Each lasting jump doubles cost. Bound `N` is essential. Levy size is a rule. |
| `formal/CompleteLoopRepairLasting.lean` | `CompleteLoopRepairLasting.lasting_open_iff` | Financing stays open on lasting jump date exactly when reserve covers bill plus two old administrations. | Start viable. Administration cost positive. Budget at most one administration plus reserve. Bills at most reserve. No bill on cut. History given. Next shock is lasting surge. | One step after any history. | Yes. | No / No / No. | Reuse reserve size test. Large reserve is needed to stay open. Closure rows are the fallback. |
| `formal/CompleteLoopRepairSurge.lean` | `CompleteLoopRepairSurge.endless_surge_NEGATIVE` | With endless lasting surges, financing is shut from some point on under any bounded levy. | Start viable. Administration cost positive. Levy rule bounded by some bound. One shock is lasting surge. | Repeated surge dates. | Part. Same surge repeated. | No / No / No. | Blocker. Unbounded lasting jumps break any bounded levy. Cap must rise or cost must fall. |
| `formal/CompleteLoopHoursVoteJoin.lean` | `CompleteLoopHoursVoteJoin.hours_loop` | Vote on levy split moves hours with no last date. Plans, votes, chain, settlement, and bands hold. | Household type nonempty. Split core bundle holds. Labour or strong patience for each household. Unit cost nonnegative. Closure row bound given. Then each finite shock type, viable start, positive chances summing to one, levy cap, closure rows. | Whole shock tree. No last date. | Yes. Every shock after every history. | Yes / No / No. Bands produced. Split bounds supplied. | Direct hours vote reuse. Lasting cost jumps are not in this statement. Levy size vote is not joined here. |
| `formal/CompleteLoopHoursLasts.lean` | `CompleteLoopHoursLasts.claims_hold` | Under wear condition, saving stops claims falling below needed compute demand share. | Wear bundle holds. Capital and claims positive. Levy and other terms nonnegative as listed in statement. Return, wage, output, and saving inequalities hold as listed there. | One step. | None. | Part / No / Yes. Returns and wages are given numbers. | Reuse scarcity step. Wear condition is sufficient only. Same hours response for all is assumed in file. |

Table D finding. Lasting jumps are covered only with a bound.
Passing bills are covered with reserve.
Hours vote is covered with no last date.
No single theorem joins lasting jumps, reserve vote, levy size vote, and hours vote.
That join is the blocker.

## Table E. Stability, steady state, one or many outcomes

| File | Theorem | Proves | Every hypothesis | Dates | Risk | Wanted R/P/Pr | Reuse and blocker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `formal/CompleteLoopOneOutcome.lean` | `CompleteLoopOneOutcome.several_outcomes` | For each split on ballot, a vote equilibrium has that split at every node. | Finite nonempty shock type. VoteBase bundle. InfOK bundle. Labour or strong patience. InProportion bundle. Split in ballot interval. | Whole shock tree. No last date. | Yes. InfOK chances. | Part / No / No. Split is chosen first. | Shows many outcomes. Households in proportion is strong. Split does not move dues there. |
| `formal/CompleteLoopOneOutcome.lean` | `CompleteLoopOneOutcome.one_outcome` | Any two good vote equilibria have same claims, capital, capacity, and consumption. | Shock type nonempty. VoteBase and InfOK bundles. InProportion bundle. Tangent condition. Levy split condition at each node. Split bounds equal. Levy bound at each node. Two good equilibria given. | Whole shock tree. | Yes. InfOK chances. | Part / Yes / No. Two equilibria are given. | Reuse uniqueness case. Split is fixed. Compute never short form is used. |
| `formal/CompleteLoopOutcomes.lean` | `CompleteLoopOutcomes.unanimity_many` | Under unanimity, each split on ballot is an outcome. People may differ. | Finite nonempty shock type. VoteBase and InfOK bundles. Labour or strong patience. No proper subset is decisive. Split in ballot interval. | Whole shock tree. No last date. | Yes. | Part / No / No. Split chosen first. | Shows quota matters. High quota can freeze split. Selection rule is missing. |
| `formal/CompleteLoopOutcomes.lean` | `CompleteLoopOutcomes.same_compute_same_outcome` | Same split and same compute path give same claims, capital, and consumption. Compute may be short. | Shock and household types nonempty. VoteBase and InfOK bundles. Financing open at all nodes. InProportion bundle. Return fall condition and size condition. Positive band floors. Two banded equilibria with same split and capacity. | Whole shock tree. | Yes. | Yes / Yes / No. Band and two paths given. | Reuse uniqueness step. Different split can still differ. Different compute vote can still differ. |
| `formal/CompleteLoopPlanUnique.lean` | `CompleteLoopPlanUnique.plan_unique` | Two best plans at given numbers are the same plan. | Curvature positive and not one. Utility is CRRA form. Node chances positive. Returns and incomes given. Both plans keep limits and consume positive. Both catch up with every such plan. | Whole shock tree. | Yes. Positive node chances. | No / Yes / Yes. Returns, incomes, and plans given. | Reuse household uniqueness. It does not give economy uniqueness. Numbers may differ. |
| `formal/CompleteLoopLongShare.lean` | `CompleteLoopLongShare.idle_ratio` | Two owners who never work with same patience and curvature keep first claims ratio at every node. | VoteBase and InfOK bundles. Vote equilibrium given. Both labour zero. Patience equal. Curvature equal. Node given. | Every node. | Yes. InfOK chances. | No / Yes / No. Equilibrium given. | Stability warning. Small idle owner does not catch up. Share of all claims can still move. |
| `formal/JointEquilibriumStability.lean` | `JointEquilibriumStability.joint_equilibrium_stability` | Basin path components converge to stationary tuple. Slope endpoints fail by identity or two cycle. | Finite types with nonempty household and enterprise types. Parameters, menu, bounds, and stationary tuple supplied. Derived basin supplied with slope region. Off stationary stock given for boundary legs. | All dates. Limit. | None. | Yes / Yes / Part. Stationary tuple and basin supplied. | Reuse stability form. Basin membership is not derived. Vote tree shocks are absent. |

Table E finding. One outcome and many outcomes both occur.
Split ballot and quota decide much of the choice.
Household plan uniqueness does not give economy uniqueness.
Steady convergence is proved in a supplied basin model.
No theorem gives stability of vote tree equilibrium after a shock.
Selection among splits is the blocker.

## Table F. Group changes at several dates

| File | Theorem | Proves | Every hypothesis | Dates | Risk | Wanted R/P/Pr | Reuse and blocker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `formal/CompleteLoopGroupExit.lean` | `CompleteLoopGroupExit.group_exit` | Working group takes out claims at a node. Goods balance there. For each next shock, stayers have new vote equilibrium with no last date. | Finite nonempty shock type. VoteBase and InfOK bundles. Labour or strong patience. Node links at leaving node. Capacity positive there. Leavers have labour. Stayers have labour or claims. Claims left positive. | Leaving node, then whole tree. | Yes. Each next shock. | Part / No / No. New band produced. Node links assumed. | Closest group change. Leavers keep labour in economy. Labour removal is missing. |
| `formal/CompleteLoopGroupExit.lean` | `CompleteLoopGroupExit.exit_again` | Economy after group exit meets VoteBase and InfOK again. Another group may leave later. | VoteBase and InfOK bundles. Claims at node nonnegative. Capacity positive. Leavers have labour. Stayers have labour or claims. Claims left positive. Next shock given. | One exit, then conditions for next. | Yes. Next shock given. | No / No / No. | Reuse repeated exit. Each exit needs claims left positive. Bands may fall each time. |
| `formal/CompleteLoopExitInfinite.lean` | `CompleteLoopExitInfinite.exit_no_last_date` | Each household can stop holding claims at any node in complete equilibrium. Labour households consume positive after. | Finite nonempty shock type. VoteBase bundle. Labour or strong patience. Unit cost nonnegative. Start viable. Chances positive and sum to one. Levy cap and closure rows. | Any node, then subtree. | Yes. | No / No / No. | Reuse single exit right. Others and returns stay as in equilibrium. Group price effects are separate. |
| `formal/CompleteLoopGroupExit.lean` | `CompleteLoopGroupExit.everybody_leaves_NEGATIVE` | If everybody leaves, no vote equilibrium goes on in core technology. | Enterprise type decidable equality. Household type nonempty. Primitives regular. Production is fixed labour form. Plan, claims, node, and next shock given. | After leaving node. | Part. One next shock. | No / No / No. | Blocker. Some claims and labour must stay. Full turnover needs entrants inside first. |
| `formal/CompleteLoopGroupExit.lean` | `CompleteLoopGroupExit.idle_leave_NEGATIVE` | If a household with no labour leaves claims, no vote equilibrium goes on with it. | Group contains that household. Its labour is zero. Next shock given. Plan and claims given. | After leaving node. | Part. One next shock. | No / No / No. | Blocker. Idle owner exit needs income after exit. Grant or wage must replace claims. |

Table F finding. Group exit can repeat at later nodes.
Conditions are checked again after exit.
Labour of leavers still stays.
Entry of a new group is not proved.
Full turnover is disproved without entrants.
Idle owner exit is disproved without other income.

## Table G. Claim price differs from capital, issue, and buyback

| File | Theorem | Proves | Every hypothesis | Dates | Risk | Wanted R/P/Pr | Reuse and blocker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `formal/CompleteLoopJoins.lean` | `CompleteLoopJoins.b2_claim_price` | Issuer optimal issuance exists exactly at claim price one. Return at that price is core growth return. | Primitives given. Claim price given. Issuer optimal means no issuance amount beats chosen amount in price gap term. | One issuance choice. | None. | No / No / Yes. Price is tested, not produced. | Blocker for price away from book value. Issuer choice has no optimum then. Bounds on issuance would change it. |
| `formal/CompleteLoopClaims.lean` | `CompleteLoopClaims.book_value_exact` | Claim demand clears exactly at price one. Demand at one is patience share of wealth. Optimum there is core plan form. | Household type finite and nonempty. Patience in zero to one. Wealth positive. Claim payoff positive. | Two dates. | None. | No / No / Part. Wealth and payoff supplied. Price produced as clearing value. | Reuse book value market. No outside income is key. Tree dates need joining. |
| `formal/CompleteLoopClaims.lean` | `CompleteLoopClaims.exchange_not_book_value_NEGATIVE` | With positive next income floor, exchange price is below one. | Patience in zero to one. Payoff, income floor, and wealth positive. One owner equilibrium given with stated holdings. | Two dates. | None. | No / No / Yes. Equilibrium price given. | Shows price can differ from capital value. Income floor moves price. Core has no such floor for owner. |
| `formal/ResalePrice.lean` | `ResalePrice.law_one_price` | Buyer using both new and installed units pays same price in both channels. | New amount positive. Installed amount positive. Buyer cost is least among splits of same total. | One purchase. | None. | No / No / Yes. Prices given. | Reuse issue and resale link. It needs both channels used. Frictions are absent. |
| `formal/NavPricedIssuance.lean` | `NavPricedIssuance.nav_persist` | With value growth above one, issue price path makes first endowments persist in shares. | First units total positive. Contributions total positive. First value positive. Value growth factor above one. | All dates. Limit. | None. | No / Part / Yes. Value path form supplied. | Reuse price effect on dilution. Exact limit constant is not given. Contributions are not chosen. |
| `formal/OwnershipBasedFinancialIntermediation.lean` | `OwnershipBasedFinancialIntermediation.redemption_at_nav_neutral` | Redeeming units at net asset value pays exact share and leaves value per unit unchanged. | Total assets positive. Units outstanding positive. Redeemed units nonnegative and below outstanding. | One redemption. | None. | No / No / Part. Asset value supplied. | Reuse buyback at value. Buyback below or above value is not covered. Reserve limit is separate. |

Table G finding. Book value is exact in core claim market form.
Price below book value appears with outside income floor.
Issuer optimum fails away from book value without bounds.
Resale and issue prices match when both channels are used.
Buyback at net asset value is neutral.
No theorem joins issue price, resale price, and buyback price in vote tree.
That three price join is the blocker.

## Table H. Definitions and recognition change, feedback to financing and production

| File | Theorem | Proves | Every hypothesis | Dates | Risk | Wanted R/P/Pr | Reuse and blocker |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `formal/ModularClassification1823.lean` | `ModularClassification1823.modular_classification_differs` | Bank and employer classify same farmer differently. Recognition can approve while financing is conditional. | No hypothesis. Canonical farmer, evidence, rulebooks, and gates are concrete. | Date ten in canonical path. | None. | No / No / No. | Reuse definition difference. It is one concrete actor. General classifier join is missing. |
| `formal/ClassificationFeedback1854.lean` | `ClassificationFeedback1854.classification_feedback_canonical` | Restricted access leaves data unchanged and ineligible. Approved financing raises income and repayment to eligible. | No hypothesis. Canonical and financed states are concrete. Feedback steps are plus five income and plus two repayment. | One step. | None. | No / Part / No. Feedback increments supplied. | Reuse feedback form. Increments are not derived from production. Prices and output are absent. |
| `formal/EndogenousClassificationLoop1855.lean` | `EndogenousClassificationLoop1855.endogenous_loop_persists` | Restricted loop persists at every iterate. Data, income, repayment, and conditional financing stay. Employer still says eligible. | No hypothesis. Canonical restricted state is concrete. Fresh evidence each period in model. | All iterates from date ten. | None. | No / Part / No. Feedback parameters supplied. | Reuse persistence warning. It is canonical regime only. General self confirming claim is not made. |
| `formal/StateChangeVsClassification1856.lean` | `StateChangeVsClassification1856.four_sources_separated` | Genuine change, standards change, prior decision, and measurement each move classification alone. | No hypothesis. Concrete data, criteria, and feedback states. | One step cases. | None. | No / No / No. | Reuse attribution test. Interactions are not covered. Real data attribution is open. |
| `formal/StateChangeVsClassification1856.lean` | `StateChangeVsClassification1856.classification_only_attribution_NEGATIVE` | Classification alone cannot name source. Low data and distorted measurement both give ineligible. | No hypothesis. Concrete data and measurement error. | One classification. | None. | No / No / No. | Blocker. Record must keep data, criteria, decision, and measurement apart. Label alone loses source. |
| `formal/GovernanceProductionFeedback.lean` | `GovernanceProductionFeedback.governed_equilibrium_of_feedback_closure` | Feedback closure gives governed equilibrium with subgame perfect governance path. | Finite types. Parameters valid. Bounds given. Governance game given. Good set inside invariant states. Start in good set with prescribed shares. FeedbackClosure bundle. Capital floor positive. Compute floor nonnegative. | Finite horizon game dates. | None. | Yes / Yes / Part. Bounds, game, shares, and closure supplied. | Closest production feedback join. Closure is assumed. Recognition change inside vote tree is missing. |

Table H finding. Same actor can be classified differently by mandate.
Recognition approval does not give financing.
Restricted financing can reproduce low classification.
Standards change and measurement change can look the same.
Production feedback is proved under assumed closure.
No theorem lets recognition definition change inside vote tree.
No theorem derives feedback increments from output, levy, and claims.
That join is the blocker.

## Blockers in order

Blocker one is bad charter repair.
Capture must be undone before levy repair works.
Who may undo it is not in Lean here.

Blocker two is voting on reserve, quota, and weights.
Levy size vote needs a guarded menu.
Reserve and quota are still rules.

Blocker three is part sold new claims.
Equal grant floor is proved in share model.
Sale for goods at a price is not joined to core issuance.

Blocker four is joining lasting jumps with hours vote.
Each part exists.
One theorem with both is missing.

Blocker five is outcome selection.
Many splits can be outcomes.
Quota can freeze a split.
No selection rule is proved.

Blocker six is group entry and labour removal.
Group exit can repeat.
New group entry with claims and votes is missing.

Blocker seven is three claim prices.
Issue, resale, and buyback prices are separate results.
One market with all three in vote tree is missing.

Blocker eight is recognition feedback in production.
Classification feedback is concrete and supplied.
Definition change feeding financing and output in core is missing.
