# Honest table of new Lean files, 2026-12-25

Scope, stated plainly: new `formal/*.lean` modules on `closure-*` branches pushed
2026-12-25 (Dhaka) and **not on main `49bf9c62`** at check time (~23:40 Dhaka),
found by lakefile-root diff against main per branch plus lane reconciliations in
workspace. Excluded: `claude/*` branches, docs/CI-only branches, and files already
merged to main today (e.g. constitution, lasting-hours, lot, levy-size joins —
lakefile diff empty). Count: **62 unique files** on 55 branches (goods files repeat
across branches, counted once). Unsure: branches pushed after the check, any
branch not in the lane notes/fetch list, and CI verdicts — the connector has no
Actions tool, so verdicts below are only those recorded in workspace lane notes /
memory checkpoints; everything else is **unknown**, not a pass. No edits, nothing
to main.

Columns: VoteEq/no-last = headline is or joins a vote equilibrium with no last
date (not merely beside it). More? = more than a restatement of a main theorem;
the main theorem reused/restated is named. Verdict = last recorded draft-check
verdict at the branch head shown. Sorted: A keep first (core lacks it most),
B keep, C last (restatement / beside-the-core accounting).

## A — keep first: joins what the core lacks

| File (branch head) | Plain main theorem | VoteEq/no-last | More? main name | Last verdict |
|---|---|---|---|---|
| CompleteLoopLoansUsed (9ed79580) | Equilibrium where somebody actually borrows, pays what claims bring | yes | yes, BorrowLimit/shift | unknown at head; prior 96d2170b green 51789085775 |
| CompleteLoopBorrowLimit (9ed79580) | Loan limit b in core, core = b=0, claims add up | yes | yes, one_outcome | unknown at head; prior green as above |
| CompleteLoopPathVote (9ed79580) | Vote once on debt-exit path, some path unbeaten at quota ≥1−1/p | yes | yes, path_loop + plan_stands | unknown at head; prior green as above |
| CoreMixesTastes (ec0332d9) | Unlike input mixes + unlike tastes in one loop | yes | yes, sector_loop/goods_loop | unknown |
| CoreGoodsMend (838daf64) | Sector stock mending joined to many goods, node + loop | yes | yes, goods_node/wear mend | unknown (fix head) |
| CoreAgeWearSuppliers (86df9f47) | Stocks age at unlike rates, mended by named suppliers, loop | yes | yes, wear_loop | unknown |
| CoreGrowthChosen (7da9c7dd) | Fastest menu growth chosen, loop at chosen rate | yes | yes, growing_loop | unknown |
| CoreGoodsUnlikeJoin (f92a1e41) | Unlike parts+baskets+mend routes at one node; loop OPEN | no | yes, node_loop_piece/mend_from_eating | unknown, queued 51813320171 |
| CoreGoodsUnlikeParts (90e0ec28) | Unlike parts+baskets at node prices; loop piece only | no | yes, LikeParts negation | unknown |
| CoreGoodsLikeParts (27acf06e) | Exact same-mix condition for fixed sector prices | no | yes, price_moves | unknown (fix head) |
| CoreGoodsMovingPrices (a3a6ab44) | Baskets best at any node price list; fixed list fails unlike sectors | no | yes, basket_best generalised | unknown |
| CoreWrongSectors (0d10e31f) | Stocks from wrong start converge to best proportions | no | yes, sector_loop parts | green (recorded) |
| CoreEndlessNewcomers (edccad81) | Labour bound: endless joiners' floors must shrink | no | yes, Joins.sum | green (recorded) |
| CompleteLoopDestroyedCapital (99a091ad) | Destroyed capital in band iff left ≥ floor; restart vote | yes | yes, votes_from_every_start | unknown, in progress 51810106943 at 23:07 |
| UnsellableGrantEquilibrium (ef97a120) | Locked grant floor inside grant equilibrium | yes | yes, grant_no_last_date/lock_floor | unknown |
| CompleteLoopHoursNoRuleRent (79a129fb) | No-rule floor equilibrium must invest above rent somewhere | yes | yes, no_rule_NEGATIVE | unknown |
| CompleteLoopLevyGoodsPrice (c5ab6aa0) | Levy at fixed goods price safe only above capital floor band | yes | yes, infinite_react/bounded | unknown |
| CompleteLoopAmendGuardInfinite (bb1cb333) | Upper levy limit guarded with no last date, own-dues voters | no | yes, raise_never_carries/voters_guard_the_limit | unknown |
| CompleteLoopRuleEachDate (b409f6c6) | Voting rules date-by-date cycles with no last date; quota edge | no | yes, date_by_date_NEGATIVE | unknown |
| CompleteLoopRulesAgain (bf69745d) | Some terms stand at every date; date-by-date dependence NEGATIVE | no | yes, plan_stands | green (recorded) |

## B — keep: substantive remainder, beside or partly in core

| File (branch head) | Plain main theorem | VoteEq/no-last | More? main name | Last verdict |
|---|---|---|---|---|
| CompleteLoopUniqueEdges (11013035) | Exact point where one-outcome proofs stop, 3 open cases | no | yes, one_outcome | unknown |
| CompleteLoopGroupPlan (224a39c9) | No group gains by joint replan in vote equilibrium; gap dies | yes | yes, VoteEq split/invest_unbeaten | green (recorded, after red fix) |
| CoreFirmPower (ab55362a) | Better technique capped/uncapped, price power, bankruptcy books | no | yes, better_firm_NEGATIVE | green (recorded) |
| CoreFixedCostEquilibrium (f96fa7d6) | Fixed cost: free scale impossible, capped break-even price exact | no | yes, no_profit | unknown; prior 2cd21f70 failure 51810019331, fix queued 51818583519 |
| CoreBankPath (502ad824) | Bank reserve accounting, solvent iff covered | no | yes, rate_NEGATIVE | unknown; prior de8163e7 failure 51810039588 |
| BankDepositCreation (c4f9e68f) | Deposit creation bounded by reserve requirement | no | yes, settlement_waterfall_total | green (recorded) |
| CoreBorrowBeyond (0df3d6a0) | Borrowing limit D0 ≤ (M−m)/r against future wages | no | yes, rate_NEGATIVE | unknown, in progress 51810055360 at 23:09 |
| CompleteLoopExactLimit (5355d137) | Exact debt limit as supremum of clearable sizes | no | yes, too_much_debt | unknown; prior failure 51802095851, fixes after |
| CompleteLoopFixedRateLimit (5a0349b9) | Fixed-rate schedule limit, rate NEGATIVE applied | no | yes, rate_NEGATIVE | unknown |
| CompleteLoopPaymentsHours (bcf091a4) | Payments with hours, hrs/hrs_best applied | no | yes, hrs_best | unknown |
| CompleteLoopPayUntilGone (6f1b0bb0) | Pay part of wages until gone, rest written off; embedding OPEN | no | yes, face_split | green (recorded, after red fix) |
| CompleteLoopForeseenMissed (d163cb40) | Foreseen miss priced in advance; market-value settlement | no | yes, settles_unique/who_bears | unknown, in progress 51809989221 at 23:07 |
| WhoGainsLosesFullAccount (5a0aa244) | Levy split gains exactly offset losses, all households | no | yes, payT_sub | unknown, run 51810308868 |
| SeveralChangesOneLaterDate (7d40ec36) | Several rule changes effective one later date stand | no | yes, plan_stands | unknown, run 51810337481 |
| ClaimPriceDifferIrreversible (c3652fcd) | Differing people: price below book, lasting shortfall exact | no | yes, book_value_exact/one_owner_price | unknown, run 51810351743 |
| CompleteLoopTasteConditions (cb64e3a0) | Taste σ conditions exact; vote at σ≤1 OPEN | no | yes, σ_gt_one/crra_supergradient | unknown, in progress 51795126015 |
| CompleteLoopRareWeaker (ea8b2647) | Rare-or-bounded closures, one top for every shock type | yes | yes, infinite_rare | unknown |
| ComputeVoteEarlier (22604b50) | Compute cap chosen before first date stands | no | yes, some_stands | unknown, queued 51795220433 |
| FixedComputeOlderLoop (704767f5) | Fixed compute closes older loop only on knife edge | no | yes, loop_closes_on_knife_edge | unknown |
| ComputeCapFinancingStart (a6da0498) | Starting compute capacity needed when financing shuts | no | yes, clearQ/rent_witness | unknown |
| WorkersLongShareRisk (dab51c06) | Working household share contracts under own risk | no | yes, less_patient_vanishes_risk | unknown |
| CompleteLoopMeasuredIncome (b07c843f) | Measured income shortfall bounds; planning on it OPEN | no | yes, Witnessed.safe/short | unknown, head run 51810334040 pending at 23:08 |
| CompleteLoopLeaveLabour (a6ab051c) | Leavers take labour; restarted equilibrium OPEN | no | yes, group_exit/newShare | unknown, queued 51810142372 at 23:08 |
| CoreMainGaps (a7c4b2d5) | Main witness with bands kept; band/heir NEGATIVEs | yes | yes, one_economy | unknown, queued 51810186379 at 23:08 |
| RuleChangeAdvanceVote (6c793cec) | Amendment valid with no advance vote, invalid with late review | no | yes, canonical_amendment_procedure | unknown, in progress 51810026681 at 23:07 |
| LongLivesNoHeirs (de8e0d72) | Exact life length to carry claim through closures; no floor | no | yes, nobody_holds | unknown |
| LossesNamedOwners (94dcc474) | Lost stock borne by named differing owners, sums exact | no | yes, owners_bear | unknown |
| LandStockRent (768f3545) | Only binding of five stocks earns rent; total pinned, split not | no | yes, tied_equilibria_characterised | unknown |
| LevyComputeJoin (5ec4392b) | Levy on compute rent split from what claims keep | no | yes, rent_nonneg/le/mono | unknown |
| CoreGoodsMendDisplaced (1ac1a6ea) | Mend as own input: prices rise, baskets rescale | no | yes, mend_receiver_iff | unknown |
| CoreGoodsMendRoutesBC (a7fd8201) | Mend paid from eating / damage delivered, borne sums | no | yes, mend_on_top_NEGATIVE | unknown |
| CoreGoodsLeontiefCD (0e57ac53) | No fixed Leontief prices match unlike CD sectors at two levels | no | yes, price_eq/price_moves | unknown (fix head) |

## C — last: restatement or beside-core accounting, keep only if wanted

| File (branch head) | Plain main theorem | VoteEq/no-last | More? main name | Last verdict |
|---|---|---|---|---|
| CoreMainPage (a4c1198e) | Main theorem one page, VoteBase/bands opened; proves nothing new (header) | yes | **no**, one_economy | green (recorded) |
| CompleteLoopExactQuotaLimit (7f441e3e) | Quota limit sharp both sides, joined in one statement | no | **no**, some_stands + small_quota_NEGATIVE | unknown |
| CoreGoodsPriceInside (f0286c6a) | Goods price determined inside equilibrium, unique cost-covering | no | **no**, price_eq/goods_loop (uniqueness HawkinsSimon.price_unique) | unknown (fix head) |
| LandHousingEnergyWaterMaterials (d68568ff) | Five named stocks each can bind, fixed proportions | no | **no**-ish, IntermediateBottlenecks.out_le/out_attained | green (recorded) |
| CarbonFromProduction (73e595b5) | Emissions = intensity × output in landed carbon path | no | yes-small, carbon_path_closed_form | green (recorded) |
| SeparateRightsCoordinates (cc575ef7) | Rights coordinates move alone; bundle blind to title/exclusion | no | yes-small, bundleTotal/total_eq | green (recorded) |
| DefinitionsThatChange (ec6a3e9c) | Relabelling flips institutional class, material unchanged | no | yes-small, revision_after_effective/four_sources_separated | green (recorded) |
| CoreGoodsClaimCap (80b9e9e7) | Exact cap s≤1 for Mix tastes lean, sharp | no | yes-small, goods_loop/Mix | unknown; prior fa41c2c8 failure 51802581589, fix queued 51811837140 |
| CoreGoodsPartMoves (7692c49a) | Sector part moves with final use, no fixed split | no | yes-small, gross_ok/twoG_price | unknown |
| StartsSurvive (bc165c15) | Which starts survive, least reserve exact | no | yes-small, infinite_kernel_characterised/survives_iff | unknown |

Counts: A 20 + B 32 + C 10 = 62. VoteEq/no-last yes: 15 of 62. More than
restatement: 58 yes (5 of them yes-small), 4 no/no-ish. Recorded green at head:
13; recorded failure-then-fix, head unknown: 4 (FixedCost, BankPath, ExactDebt,
ClaimCap) plus goods fix heads; rest unknown/running/queued at last recorded
check. Honest limit: plain-theorem lines for B/C files are from lane
reconciliations and headers read today, not a strict read of every statement;
verdicts after ~23:10 Dhaka are largely unrecorded here and must be re-read
from Actions before any merge decision.
