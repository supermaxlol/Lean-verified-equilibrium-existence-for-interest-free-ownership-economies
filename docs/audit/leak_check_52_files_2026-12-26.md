# Leak check of 52 files, groups A and B, worst first

Date: 2026-12-26. No edits were made for this check.

Paying lines at main 49bf9c62: VoteAt.goods
formal/CompleteLoopVoteTreeChain.lean:315-317 (eats + carried + investment
+ levy + running = output + undepreciated capital); VoteSplit
formal/CompleteLoopVoteTight.lean:196-202; sector uses
formal/CoreSectors.lean:683-684, issued claims formal/CoreSectors.lean:669;
GoodsNode formal/CoreGoods.lean:264-267, finalUse
formal/CoreGoods.lean:243-247.

Marks: PAID, the balance names it, line given. CANCELS, the same amount is
taken off and added back. NOWHERE, nothing pays.

| File | Quantity received | Verdict |
|---|---|---|
| CoreAgeWearSuppliers | extraMend, supplier receipts, holder return raised by extraMend | NOWHERE. No goods field; sector uses names eats, new capital, investment, levy, running, not extraMend. Cancels extra wear in the stock roll only; physical mend and supplier receipt unpaid. Header admits it. Rejected. |
| CoreMixesTastes | baskets worth total output Y, shares summing to 1 | NOWHERE, double-assigned: baskets equal final-use worth Y while sector uses already spends Y on eats, new capital, investment, levy, running. Excess Y minus total eats assigned twice. Admitted in header. |
| UnsellableGrantEquilibrium | locked hold at or above floor, witness above 1/200 | NOWHERE: hold supplied, not holdings, not bounded by capital, no issuer, can exceed capital beside the equilibrium. Grant itself CANCELS/PAID through the complete chain and split. All four theorems ring/main-only. |
| BankDepositCreation | deposits created, arbitrary amount, zero reserves | NOWHERE in goods; CANCELS as balance-sheet identity only. A bound caps the leak, does not pay it. |
| CoreFirmPower | profit, unbounded above any bound, equity/shortfall | NOWHERE: inputs and buyer supplied by nobody, contradicts sector no-profit if joined, not joined. |
| CoreFixedCostEquilibrium | profit, output, fixed cost, premium | NOWHERE: fixed cost to no recipient, buyer and inputs from nowhere. |
| CoreBorrowBeyond, FixedRateLimit, CoreBankPath | initial debt, interest, wage payment; debt and paydown; reserves, collateral, promises | NOWHERE: recurrences only, lender, depositor and debtor receipts in prose, no goods line. |
| PaymentsHours, PayUntilGone | lender part of wages; smaller of owed and due | NOWHERE receipt, admitted in the first; second has no lender variable, write-off can go negative. Fixed-total split CANCELS. |
| LandStockRent | rents summing to the supplied total, land stock | NOWHERE person: no owner type, tied split arbitrary. CANCELS against the supplied total only. |
| DestroyedCapital | capital minus destruction, shares bearing destruction | NOWHERE sink: destruction is not a named loss or eats line, claims not debited, capacity and budget bear nothing. All theorems ring/main. |
| CoreWrongSectors | stock raised by allocated investment, witness investment 1/5 for ever | NOWHERE source; allocation CANCELS, shares sum to capital. No claims issued, no eats. |
| CoreGoodsMovingPrices | basket at node prices | NOWHERE supply; cost equals spending, CANCELS. GoodsNode pays only at fixed price. |
| CompleteLoopExactLimit | lenders owed, clearable amount | Half-PAID: clearing goods caps total consumption by first goods; debtor payment absent from the clearing definition itself. |
| LevyComputeJoin, LongLivesNoHeirs, ComputeVoteEarlier, RuleChangeAdvanceVote, LeaveLabour | levy and kept rent; claim carried at par; caps and worths; bad-change bearer; taken labour | Levy plus kept CANCELS by ring, receiver NOWHERE; claim backing and heir NOWHERE; worths and cap production NOWHERE; governance bearer NOWHERE named; labour shares CANCEL, product and claim settlement NOWHERE. |
| AmendGuardInfinite, LevyGoodsPrice, HoursNoRuleRent | extra levy; levy goods cover; investment minus rent excess | Household deduction PAID, institution receipt NOWHERE; levy cover is an inequality only, dues and budget NOWHERE; excess paid by claim holders in the main capital line but not invoked in the file. |
| CoreGoodsMend | physical mend amount | PAID in sector and wear accounts, NOWHERE in GoodsNode final use; the file proves the mend-on-top NEGATIVE. Damage PAID in value, receiver mismatch in the admitted basket. |
| CoreGoodsUnlikeJoin | physical mend and hit amounts by route | PAID in value per route, NOWHERE as stock receipt or one joint balance; stocks free. |
| BorrowLimit and LoansUsed | negative claims above the limit floor, held sums to initial capital | Claims PAID/CANCELS by clearing; eating goods balance not stated for the borrowing equilibrium, no goods field. Missing proof, no excess receipt. |
| ForeseenMissed, ClaimPrice, WhoGains, GroupPlan, LossesNamedOwners, WorkersLongShare, MeasuredIncome | received plus borne equals face; demand and shortfall; gains; group transfers; borne equals loss; wage and return; measured wages | CANCELS exactly in each. NOWHERE remainders: market buyer and discount, outside income and shortfall gainer, gains when shares differ from 1 (named NEGATIVE), wage and return payer, shortfall borne by labour shares while the main kept amount holds by claim shares with no transfer theorem. |
| UniqueEdges, TasteConditions, RulesAgain, RuleEachDate, EndlessNewcomers, LeontiefCD, FixedComputeOlderLoop, ComputeCapFinancingStart | edge inequalities; utility support; worths; labour shares; prices; older-loop stock; capacity additions | No new goods quantity, or CANCELS shares and prices; worths NOWHERE in goods, given numbers; additions payer and rent receiver NOWHERE; older loop PAID conditional on assumed settlement, NOWHERE against the core. |
| PathVote, GrowthChosen, UnlikeParts, LikeParts | pledged payoff and missed payment; chosen growth; factor payments; baskets | PAID/CANCELS inherited in PathVote; goods PAID in growth, cost of the growth choice NOWHERE admitted; UnlikeParts identity PAID, no loop; LikeParts PAID, no leak. |
| SeveralChangesOneLaterDate | eats, capital, investment, levy per option | PAID, cleanest: outcome to loop split equals VoteSplit plus node goods links at every node. |
| MendDisplaced, MendRoutesBC | own-input mend; eating cut and physical hit | PAID in the goods balance at the node in both; identification and equilibrium remainders named. |
| RareWeaker, CoreMainGaps | capital, consumption, levy; bands and stocks | PAID through the economy goods balance and complete VoteSplit plus sector stocks; unowned-stock NEGATIVE is a proved gap, not a leak. |

Theorems whose new part follows by ring from the main theorem alone:
AgeWear all main theorems; MixesTastes baskets algebra; GoodsMend
conjunctions and shares; UnlikeJoin everything; BorrowLimit shift and
mixing; PathVote path votes from path loop; GrowthChosen chosen loop from
growing loop; UnsellableGrant, DestroyedCapital, HoursNoRule and RulesAgain
all; BankDeposit loan creation; FirmPower price taking; FixedCost profit
equation; WhoGains pay total; TasteConditions all direct from main;
LevyCompute levy plus kept; SeveralChanges headline direct from plan
stands. Genuine non-ring work: LoansUsed optimality, MovingPrices basket
generalisation, LevyGoodsPrice small-output limit, AmendGuard
monotonicity, WrongSectors deviation limit.

Bottom line: 14 of 16 files in one group invoke no goods balance at all.
Real unpaid receipts inside or near equilibrium statements: AgeWear,
MixesTastes, UnsellableGrant. Most other NOWHERE marks are beside-core
accounting whose headers name the missing join. The leak is in the
theorem, usually not hidden.
