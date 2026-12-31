# What has been constructed, proved and tested

As of 31 December 2026. Release v2.37 (stages up to 2040 and the complete core) has
2,024 Lean modules and 21,811 audited declarations. Main has gone on since: the retained
manifest holds 2,125 modules and 23,841 audited declarations. Historical capstones (including Stages 1656 and 1665)
retain their original PARTIAL labels, while `CoreJointTuple`, `CoreMargins` and `CoreStartsThatLast` settle
their derived saving, dividend income, scarcity compute price and initial-state viability legs beside them
(and `CoreJointTuple.unit_cost_pin_NEGATIVE` refutes Stage 1656's fixed unit-cost price pin when compute is scarce). Every audited declaration uses only the
three standard axioms.

The current working branch adds `CoreSelfGoverningLoop`, `CoreUnifiedFlagship` and `CoreCommonWitnessAccounting`. Their retained declaration audits and stated scope limits are recorded in the corresponding `docs/stages/CORE_*.md` notes; these additions do not change the latest tagged release v2.37. The roadmap for the six-module non-parametric general theory and four core closures is in
`docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`. The summary directly below was first written for v2.30 and is
updated here for release status and totals; the stage table further down summarises
Stages 388–1146 and is retained as that tranche's historical account, with Stages
1147–1784 published in v2.35 and stages 1785–2040 in v2.36 after it. The rest of the file is the
6 November account of the foundation results; those results still hold and are not repeated above.

## The complete core (v2.36 and v2.37, December 2026)

An existence theorem from primitives closes the loop from events to settlement in one economy, with
no last date and uncertain shocks (`CompleteLoopVoteTreeJoin.complete_no_last_date`). A second one
covers a vote that also changes how many hours people work (`CompleteLoopHoursVoteJoin.hours_loop`).
The limits, the results that fail and the questions still open are in
`docs/RELEASE_NOTES_2026-12-25_v2.37.md`. The core does not discharge the older capstones.

Added in v2.37:

- Lasting jumps in costs with a reserve and no last date, when what a shock brings may depend on the
  history and at most `N` jumps last along each (`CompleteLoopRepairLasting.lasting_no_last_date`).
- Owners who never work in the vote that changes hours, when they start with some claims and are
  impatient enough (`CompleteLoopHoursVoteJoin.hours_loop`, `owner_loop`).
- The long-run share of households that work, for a certain future
  (`CompleteLoopLongShareWorkers`). With real risk a less patient one comes back to holding nothing too
  (`CompleteLoopRiskRunsOut`, on main after v2.37). How much it holds in between is **OPEN**.
- One outcome or many (`CompleteLoopOutcomes`): when neither side carries the vote, one economy has an
  equilibrium for every split of the levy between claims and wages, though people differ. When compute
  is short, one path of compute gives one outcome, if households start in proportion and financing
  never closes. The vote on that path can have two answers, with no last date too (`CoreTwoAnswersForever` below). **OPEN**: when it has only one, and one outcome when people
  differ, with the split and the path of compute the same (`CoreOneWhenUnlike` below has two cases). Nodes where financing closes are covered after v2.37,
  on the same path of compute (`CoreShortAndShut` below).
- The rule on idle compute can't be dropped (`CompleteLoopHoursNoRule.no_rule_NEGATIVE`): one economy
  has an equilibrium with the rule (`rule_restores`). Without it there is none in which investment is paid
  from the rent and compute keeps its floor, and none at all when there is no floor. Whether that can happen
  at yearly numbers is **OPEN**.
- The older parts: 25 files beside the older capstones and Stages 1785 to 2040, each with a note
  `docs/stages/OLDER_*.md`. `CoreJointTuple`, `CoreMargins`, `CoreFirms` and `CoreAtTheEdges` read the
  older capstones' objects from the core. The rest answer gaps of single stages, in full or in part, by
  proof or by counterexample. No label changes.
  `docs/OLDER_GAPS.csv` lists all 411 gaps: 69 settled, 179 in part with what is missing, 11 joined by later
  stages, and 152 that need data, law or a judgement.

Added after v2.37, on main and not yet in a release. Twelve files read more from the core's equilibrium with no
last date. One of them joins named stocks, growth and families. The rest stand alone.

- **Named stocks of capital** (`CoreSectors.sector_loop`): sectors use each other's goods, each has its own
  stock, every stock has its owners, and each stock moves by its own wear and its own new capital. All stocks
  wear at one rate, and the first stocks are in the best proportions.
- **Stocks that wear at unlike rates** (`CoreWear.wear_loop`): use wears a stock as well as age, so each stock has its
  own rate at every node, borne by its own holders. The part that comes with age is still one rate for all, and unlike
  rates of that part stay **OPEN**.
- **A shock that damages one stock** (`CoreHits.hit_loop`): a shock may damage one stock of capital and leave
  the others whole. It is mended the same date, out of that date's output, everybody who holds claims shares the
  cost, and the vote on the split says how much falls on work. Damage is a bounded part of output. A stock that
  is lost and not rebuilt stays **OPEN**.
- **What a claim on one sector's stock is worth** (`CorePartPrices.parts_best`): if the holders of a stock bear
  their own stock's damage alone, claims on the stocks need unlike prices. For people alike in proportion there is
  one price for each, the parts of a claim on the whole cost one unit together, the stock that is hit less is
  dearer, and nobody gains by holding the parts unlike. One unit for every part is not a price
  (`one_price_NEGATIVE`). Nobody trades in the end. Trade between people who differ stays **OPEN**.
- **What an old claim costs where nothing new can be built** (`CorePriceWhenShut.market`): where financing is shut, goods
  can't be turned into claims. If old claims may be traded there, one costs one unit or more. It costs more where people
  would hold more than wear leaves them, and a price above one tomorrow is part of the price today. For people alike in
  proportion there is one price, and nobody trades in the end. At a price of one everybody wants more
  (`one_when_shut_NEGATIVE`). A price below one needs capital that can't be turned back into goods. The market for claims below has it.
- **The economy forgets its first capital, and not its rule** (`CoreForgetsStart`): take two copies of one economy that
  differ in first capital only, with people alike in proportion, one split and one path of compute. The one that starts
  richer stays at least as rich and eats at least as much at every node, through shocks and closures (`order_kept`). In a
  certain future with financing open both gaps go to zero (`start_forgotten`). With real risk the gaps of all dates add up
  to at most a named number under the odds at which claims are priced (`gaps_add_up`). Under the true chances this is
  **OPEN**. Two unlike splits keep capital apart for good, by at least a named amount (`split_remembered_NEGATIVE`). And with
  one start there is one outcome, now also when financing may shut (`one_outcome_with_closures`).
- **Groups that plan together** (`CoreGroupsPlan`): people alike in proportion, real risk and closures. A group may pool all it has and
  lend, give and insure among its members. At the market's numbers no such plan puts every member ahead (`group_no_gain`). Everybody
  together counts what saving does to output, the levy and pay. If the levy's split is `α / (α + ω)`, so that claims and wages bear the same
  part of their income, no joint plan of saving puts everybody ahead (`all_no_gain`). At any other split one does (`all_gain_NEGATIVE`), and the
  ballot does not find the even split, since nobody's income moves with it (`split_ballot_flat`). This is about saving only: a plan that told
  firms how much compute to use would do better, because the levy is taken before compute is paid (`less_compute_NEGATIVE`).
  Two people of unlike patience do gain by passing goods between them (`unlike_gain_NEGATIVE`). A group that plans its votes
  over many dates, or that moves prices, is **OPEN**.
- **Firms that enter, leave and fail** (`CoreFirmLives.firm_loop`): each sector has many firms, and they come
  and go. One equilibrium serves every history of firms with the same damage to the sectors, because returns to
  scale are constant and all firms that are there use one best technique. A firm fails when a shock damages it
  or when it loses its skill, and named people pay for the loss. That is not bankruptcy, since there is no debt.
  With a fixed cost each firm makes a loss (`fixed_cost_NEGATIVE`). A least size limits how many firms fit
  (`least_size_NEGATIVE`). A better technique kept to one firm lets its profit pass any bound (`better_firm_NEGATIVE`).
- **The rule on idle compute at yearly numbers** (`CoreIdleYearly.split_votes_slow_wear`): when compute is
  scarce at the start, loses a fifth a year and financing is never shut, the vote that moves hours has an
  equilibrium with no last date and no rule on the use of compute. The older condition needed about a third a
  year. A start with too much compute, and years when financing is shut, stay **OPEN**.
- **Growth** (`CoreGrowth.growing_loop`): skill and families may grow at given steady rates. When either
  does, capital passes every bound (`capital_passes`). Where growth is too fast for people's patience, what a plan is worth
  no longer settles, so the existence proof doesn't work there (`too_fast_NEGATIVE`).
- **Goods that differ** (`CoreGoods.goods_loop`): households may want different baskets.
- **Births and deaths inside families** (`CoreFamilies.families_loop`): claims pass inside the family at death.
  With no heirs, once financing has been closed for one date fewer than a life lasts, nobody holds any claim
  (`CoreShortLives.short_lives_NEGATIVE`).
- **People who join with nothing** (`CoreNewcomers.births_loop`): somebody without a family can join with work
  and no claims, after any history in which financing is open at the date before. Before that the person earns,
  uses, owns and owes nothing and has no vote. Finitely many people ever join. Total work stays one, so a
  newcomer takes over a part of it. Endless arrivals stay **OPEN**. Joining with neither work nor claims is not
  possible (`CoreNewcomers.born_with_nothing_NEGATIVE`).
- **One economy with all three** (`CoreOneEconomy.one_economy`): one equilibrium with no last date has named
  stocks, steady growth, and people born and dying in families, who own a named part of every stock. Unlike
  goods, stocks that wear at different rates and people born without a family are not in it.
- **Labour, ballots and voting rules by place and date** (`CoreByPlace.by_place`): how much each household works, the
  limits of the ballot on the split and the voting rule may follow what has happened. The core's own files carry
  these data now. Nobody chooses them. Somebody who owns nothing and has no work at the first date can't be
  in the economy at that date (`CoreByPlace.no_work_yet_NEGATIVE`), but can join later with work
  (`CoreNewcomers.births_loop`).
- **A lot on the split** (`CompleteLoopLot`): under unanimity, a draw made once before the first date can pick the
  split of the levy, with the same bounds for every draw.

Which starts last, what counts as good backing, and one link to two other repositories, also after v2.37. Twenty-three files read from the core. One more is a word for word copy from
the formula repository, and 138 of the audited declarations on main are its own, small examples among them.

- **Which starts can last** (`CoreStartsThatLast.lasts_iff`): an exact test on the first claims, capital, compute capacity, money and costs. From a
  start that passes, the loop can go on for ever whatever comes from a given list of shocks. From one that fails, nobody can rescue it (`no_rescue`). How
  large the first capital is does not matter, as long as there is some. What decides is that everybody has work or claims, and that the levy can pay
  the institution. From every start that passes there is also a vote equilibrium that lasts, when owners who never work are
  impatient enough.
- **One link between three repositories** (`CoreThreeRepos.three_agree`): the core, the viability library and the formula
  `S(t+1) = T(S(t), Γ(S(t)))` agree on which starts last, and the core's vote equilibrium is such a path. The two kernels are not one by
  definition (`kernels_differ_NEGATIVE`). Whether an equilibrium exists whose decisions read only the state of the loop is **OPEN**.
- **A rule on what counts as good backing** (`CoreBackingRule.backing_iff`): the rule names the capital that new claims may be issued against, reads
  what it loses, and is revised. With room for the losses, the loop lasts in a band above zero exactly when the dates in a row with nothing
  recognised have a bound. A rule that strikes a kind off for good after one bad loss breaks it (`one_strike_NEGATIVE`). What a rule stops
  financing it never sees again (`lock_out`). The losses are given, and the rule is not voted on.
- **A rule that reads output can leave no equilibrium** (`CoreSharpRule.sharp_rule_NEGATIVE`): whoever expects to be shut out tomorrow saves more
  today, so the rule is wrong either way. The example has three dates and starts far below a steady state. A low enough standard is safe. A gate that
  opens in part or by chance is **OPEN**.
- **Ownership as separate rights** (`CoreSeparateRights.rights_apart`): income, votes and who bears the levy may each come from a table of its own, and the loop
  still lasts. So the existence proof doesn't need votes to follow claims. Two owners with the same claims owe unlike parts of the levy at the
  first date, by who holds the votes (`votes_only`). The right to sell is used: a less patient owner sells in every such equilibrium with a certain future
  (`sale_used_NEGATIVE`). Trade in votes is **OPEN**.
- **Capital that starts in the wrong sectors** (`CoreWrongSectors.wrong_loop`): a wrong start costs a part of the first date's output, and from the second date on
  every sector has its best stock, because the core turns capital back into goods one for one. People who hold unlike parts of the stocks, and
  capital that can't be turned back, stay **OPEN**.
- **A market for claims, when capital can't be turned back into goods** (`CoreClaimsForever.claims_market`): in the core a claim is always worth one unit where financing is
  open, because old capital can be eaten. Here it only wears down and is added to, and old claims are traded at one price at every node, also where financing is
  shut. An equilibrium exists with no last date, with shocks, votes and people who differ. Every use of output is named. What a claim costs is what it brings next
  (`CoreClaimsPrice.save_eq`). It costs more than one where little capital meets shut financing (`dear_when_shut`), with an owner and a worker at yearly numbers and a very poor start. It
  can't cost one everywhere when first capital is large and some owner is not too patient (`price_one_NEGATIVE`). When financing is always open, a price of one everywhere
  gives the core back (`core_is_one`). By how much prices leave one, one outcome, and votes that count their effect on prices are **OPEN**.
- **Compute paid for from more than its own rent** (`CoreInvestMore.room_loop`): in the core new compute is paid from the rent it earns. Now a part of what
  claims earn, below one, may be added. There is still an equilibrium with votes and no last date. `old_cap_test` says exactly when an old equilibrium stays one.
  `rent_only_NEGATIVE` is a yearly example in which the old limit holds a majority of workers back. `no_limit_NEGATIVE` has two dates: if a majority may charge
  the owners any amount, there may be no equilibrium. Who sets the part is **OPEN**.
- **The complete loop with log utility and below log** (`CoreAnyCurvature.loop_any_curvature`, `loop_log`, `CoreBelowLogForever.loop_below_log`): the core first asked for curvature above one. Each household may now have any curvature of one
  and above, log among them, with votes, real shocks, failed repairs and no last date (`CoreAnyCurvature`), and any curvature between zero and one (`0 < σ < 1`) with no last date when every household works (`CoreBelowLog`, `CoreBelowLogForever`). With log nothing is asked of an owner who never works beyond `β < 1`.
  Curvature zero fails where a unit saved is worth more than a unit eaten (`linear_NEGATIVE`). A household that does not work is now covered at every positive curvature, log included, finite and with no last date (`CoreBelowLogAble`, `CoreMixedLog`, both **PARTIAL** in named respects: the bounds floor stays worker-conditional and below-log-conditional, the bands need a nonempty tree, and `InfOK` is supplied with no last date).
- **One outcome when compute is short and financing is shut** (`CoreShortAndShut.one_outcome_short_shut`): people in proportion, one split of the levy and one
  path of compute. Compute may be short and financing may shut, a bounded number of times in a row. Two outcomes in one band of capital are then the
  same. In the yearly example short and shut meet at the first node only. The vote need not settle the path of compute (next point).
- **The vote on new compute can end in two ways** (`CoreTwoAnswers.two_answers_NEGATIVE`): one owner and two workers, two dates. The workers decide and the owner pays
  for nearly all of it. In one outcome nothing is invested. In the other all the rent of compute is, and everybody eats less, at both dates. The numbers are not
  yearly: the workers are very impatient.
- **So it can with no last date** (`CoreTwoAnswersForever.two_answers_for_ever_NEGATIVE`): four people with one vote each. In one outcome nothing is spent on new compute at the
  first date. In the other all the rent of compute is, and less capital is carried on. It holds when new compute is dear enough and the workers' first claims are small in
  proportion, and the core's yearly technology with a yearly owner meets the givens. The workers' patience is some number above zero, not a yearly one. The outcomes differ in the first vote only.
  What people eat is not compared.
- **One ballot on two questions** (`CoreJointBallot.core_survives`): one ballot may set the split of the levy and the investment in compute together. Where a group that decides agrees on both
  questions, nothing new is carried. Where two sides are both needed, a package with more compute is carried when one more unit of compute is worth more than its cost to the two sides together, and only then.
  This asks for a levy at that date, room to invest more, and a split inside the menu.
  `package_NEGATIVE` has yearly numbers with two owners and two workers and three votes needed: no single ballot changes the plan, and a package has all four for it at every date. Voters take prices as given,
  so it need not be better for people in the end. Whether some outcome always survives such ballots is the next entry.
- **With two questions on one ballot, no outcome may be left** (`CoreNoSurvivor.no_survivor_NEGATIVE`): an economy of three people, one vote each, with no last date. Votes on one question at a time have an outcome. If one
  ballot may set both, a majority changes the first date of **every** outcome whose capital and compute stay in a band above zero. That majority may find no winner on two questions is an old result (Plott 1967, McKelvey 1976).
  Here it happens inside this economy, with its prices, capital and owners. It is a reason for the core's rule of one question at a time. One voter must be very impatient, and new compute cheap to build. Which economies keep an
  outcome is **OPEN**.
- **Wages paid on a reading that may be wrong** (`CorePayFromReading.same_economy`): wages are paid on a measured output, and claims get what is left. A wrong reading is then a shift of the levy between work and
  claims, so the core's results hold for every pattern of errors smaller than the levy (`pay_from_reading`). Readings may be 0.8% wrong at every date in a yearly example. Goods are never missing. A safe reading errs low, and whoever is
  paid on it bears that, here work. In a young economy a first reading 62% too high leaves no equilibrium (`young_NEGATIVE`). Errors larger than the levy are **OPEN**.
- **One outcome when people differ** (`CoreOneWhenUnlike.one_outcome_owners_workers`): owners in proportion among themselves, and workers who start with
  nothing and are impatient enough. With real risk, one split of the levy and one path of compute, there is at most one outcome in a band of capital,
  and the workers never save. How impatient has no formula, and in the example their patience may be far below any yearly number. `exactly_one` shows that it exists, for one owner who also works and compute that is never short.
  In a certain future the same holds for any division of claims, among the outcomes in which everybody holds claims at every date
  (`one_outcome_any_division`). Whether people who differ can have two outcomes is **OPEN**.
- **A plan that later voters open again** (`CoreBrokenPromise.promise_broken_NEGATIVE`): people vote once on a promise about who will bear the levy. When the vote is
  carried by owners who never work, every promise that puts more than the least on claims is overturned as soon as they vote on it again.
  A later vote changes one date and takes later returns as given.

Rules that people choose, and who ends up owning, also after v2.37. Thirty-eight files
read from the core with no last date. Each has its limits in its header.

- **The voting rule** (`CompleteLoopConstitution.charter_stands`): people make one choice, once, before the first
  date, from a finite list of `m` rules. If the first vote needs at least `1 - 1/m` to carry, some rule on the list is beaten by
  no other. That bound on votes is Greenberg's and Nakamura's (1979). A vote held again
  at a later date is **not covered**.
- **A change that comes later** (`CompleteLoopRulePath.one_change_stands`): people vote once, in advance, on a dated change of the voting rule or the
  ballot, and everybody foresees it. Both plans have an outcome and every household's worth is a finite number. The plan is kept: nobody can reopen the
  vote. If people vote at each date instead, the choices can go round in a circle for some given worths. Whether the core itself brings such worths is **OPEN**.
- **Sharing the risk of wages** (`CompleteLoopPool`): households pool a part of their wages, and vote once on how much. It moves parts of one wage
  bill, so a fall in all wages can't be pooled away. Whether each would join by choice is **OPEN**.
- **The levy, the reserve and hours** (`CompleteLoopHoursVoteLasting`, `CompleteLoopAmendSizeHours`,
  `CompleteLoopConstitutionHours`): the vote on the levy moves hours, also with jumps in cost that last, and the
  size of the levy and the reserve can be voted on. Voters who look at one date only always cut the reserve.
- **An equal grant** (`CompleteLoopGrant`): the loop runs when everyone foresees the grant. It puts a floor
  under what people use, and none under what they own if it may be sold.
- **A part of the grant that can't be sold** (`CompleteLoopLock.locked_grant`): out of each date's grant everybody has to keep a small fixed amount of claims for
  good. There is an equilibrium with shocks, votes and no last date that everybody foresees, and nobody's part of all claims falls below a floor again. The
  grant pays for it. At given returns the lock never makes a household better off, and the less patient come back to exactly what is locked. In the
  yearly example about one part in eighty of a first grant is locked, and the floor is one part in 100,000 of all claims. A lock of the whole grant is **OPEN**.
- **An honest reader** (`CompleteLoopHonestReader`): nobody is assumed honest. No hand can buy a wrong reading that agrees
  when what readers can expect to lose is more than what the hand can take.
- **Who keeps what** (`CompleteLoopWhoKeeps`, `CompleteLoopLongShareRisk`): with equal patience two owners who never work keep
  the ratio of their claims after every history. A less patient one loses its part of all claims, with real risk too.
- **The less patient worker and risk** (`CompleteLoopRiskRunsOut`): saving against risky wages doesn't save a less patient worker's claims. With
  financing open, after every history some future of at most `N` dates brings it back to holding none, with votes, levies, a grant that may be sold and
  any curvature. With small loans it comes back to owing all it may, and with a locked part of the grant to exactly what is locked. The chance to stay
  away from that for `q N` dates is at most `(1 - ε^N)^q`, where `ε` is the least chance of a shock. With equal patience it is false. How much it holds
  in between is **OPEN**.
- **A start out of order** (`CompleteLoopOutOfOrder`): with shocks that take no money and raise no cost, an exact
  test of which starts survive a cap on the levy. When one office holds every power the charter has to change first.
- **Debts that are too large** (`CompleteLoopDebtOverhang`): such debts leave no equilibrium, and the same start with
  ownership in place of the debts has one. The idea is A. Ndiaye's (arXiv 2612.10055), for an economy without production. The proof
  here is for the core. The sizes are hundreds of years of output at yearly numbers, and the exact limit is **OPEN**.
- **Loans that can't be paid** (`CompleteLoopMissedPayments`): when everybody keeps some part of its claims, loans of any size that fall due at
  the first date settle in exactly one way. Lenders bear all that is missed, each by the size of its loan, and the loop goes on. **PARTIAL**: misses
  at later dates that lenders foresee are not covered. Where financing is shut a sale of claims finds no buyer.
- **From debt to ownership** (`CompleteLoopDebtToOwnership.path_loop`): old loans are frozen. Debtors hand over pledged claims, then pay a part of
  their wages up to a given date, and the rest is written off. Nobody pays more than it owes, and everybody foresees the payments. After that,
  incomes and rules are the core's own. Lenders lose what is written off. **PARTIAL**: the parts
  of wages are set low enough that nobody can overpay on any history, so a loan that could be paid over time may still be partly written off. To
  pay until the debt is gone and then stop is **OPEN**, and so are chosen hours. That interest stops is a rule from outside.
  After the last payment an economy starts that meets the core's conditions and has an equilibrium with no last date (`CompleteLoopPathVote.new_start`).
- **A vote on the way out of debt** (`CompleteLoopPathVote.path_votes`): people choose once between paths that differ in what is pledged and how long wages
  are paid. With two paths one half is enough. One lender with most of the claims can decide alone.
- **A limit on loans** (`CompleteLoopBorrowLimit`): the core is the case of limit zero. Who owes, owes claims, so the lender shares good and bad years. If no household ever holds fewer than
  a fixed number of claims, the core's equilibrium stays one for every limit. Loans don't help a household that never works and owns nothing, when returns keep growing.
- **Somebody borrows** (`CompleteLoopLoansUsed`): an equilibrium with no last date in which a worker owes at every date, in closed form, for a class of economies with no shocks.
- **Small loans in every economy of the core** (`CompleteLoopBorrowForever.small_limit_loop`): when each limit is a small enough part of what a household
  can earn, there is an equilibrium with no last date, with shocks and votes. How small depends on the economy and is not computed. While financing is shut the limits wear down as
  capital does. A loan is a loan of claims and not one with a fixed interest. Limits that are not small are **OPEN**.
- **Back to the core** (`CompleteLoopBorrowZero.back_to_core`): as small limits go to zero, equilibria with loans in one band have a part that converges, date by date
  and history by history, to an equilibrium in which nobody may owe.
- **Loans with a fixed interest, as a comparison** (`CompleteLoopFixedLoan`): the core has none. In every equilibrium of the core in its band there is an interest at which nobody
  wants to lend, when nobody may owe (`priced_core`). People alike in proportion don't use such a loan even when they may. Without shocks it is the same as a loan in claims at the
  return on capital, so somebody can owe at a fixed interest (`fixed_witness`, about 4% a year). Loans here are always safe, so nothing is missed.
- **The same with real shocks, votes and no last date** (`CompleteLoopFixedForever.fixed_small_limits`): when each limit on what is due is a small enough part of what a household can earn, there
  is an equilibrium with a price for the loans after every history. How small is not computed.
- **Somebody owes, again and again** (`CompleteLoopFixedUsed.somebody_owes`): two households work, may both owe, and differ in patience. Then in every such equilibrium somebody owes within a
  number of dates after every history, while financing stays open. A yearly example has patience `0.96` and `0.94` and a levy that moves by chance (`owes_witness`). With limits at zero nobody owes
  (`no_limit_NEGATIVE`). When all have the same patience it is **OPEN**.
- **The first charter decides who pays, for good** (`CoreFirstCharter.first_charter_decides`): people may vote on the voting rule again at every node. Take one town: owners who never work,
  and workers who start with nothing and are much less patient. Under votes by claims the levy falls on work at every node, in every outcome. Under votes by heads it falls on claims, when workers are more
  than half of the heads. Neither rule is ever voted out (`CoreRuleKeepsItself`). People, technology, shocks and first claims are the same. The charter changes who bears the levy and what people eat.
  It does **not** change who owns: the workers own nothing under either, because they are impatient. When owners are most of the heads too, the charter decides nothing (`owners_most_heads_NEGATIVE`).
  Voters take prices and capital as given. The workers' patience in the yearly example is some number above zero, and may be far below any yearly number. Workers who save and owners who work are in the next entry.
- **When everybody works and saves** (`CoreAboveStays.first_charter_working`, **PARTIAL**): two classes with one patience. The upper class starts with more claims for each unit of work, does at least half of the
  work, and is less than half of the heads. In every outcome that keeps the accounts it holds more than its part of the work at every node, with shocks and shut financing. Votes by claims leave the levy on
  work at every node. Votes by heads put it on claims. A yearly example has 60% of the work and 90% of the first claims in one household. These are votes on the split at each node. Whether the group also
  keeps the voting *rule* is a stronger question, and with only a little more than its part of the work it does **not** (`CoreSellFirst.replan_NEGATIVE`): its members gain by selling some claims before the
  levy falls on claims. The next entry has a gap that is enough. The vote on new compute is not looked at, and how much each class owns under the two charters is not compared.
- **Far enough above, a group keeps the rule** (`CoreGapHolds.firm_keeps`): a group is decisive at every node, and each member holds enough more than its part of the work. Then no path of splits makes it give up the rule,
  however its members plan their claims anew. The gap that is enough grows in step with the levy. In one yearly economy at rest, with a levy of 1% and half of the work, 70% of all claims is enough and 50.002% is not
  (`gap_witness`). Between the two it is **OPEN**. Shocks and closures are in the theorem, but its condition is shown only at rest.
- **Two first rules, and each keeps itself** (`CoreBothKeep.both_charters_keep`): three households who all work and may all save, at yearly numbers. In a town that votes by claims the levy falls on work at every node, and nobody
  with the votes gains from giving up the rule. In a town that votes by heads the same holds with the levy on claims. People, technology, work and the parts of all claims are the same. The **amount** of capital is not: each town is
  where it rests, and there are no shocks. The majority eats less at rest under its own rule than in the other town. Voters take prices and capital as given, so they don't count this. In the economy of the entry above, 67% of all claims
  is enough in place of 70% (`two_thirds_keep`).
- **What a locked rule costs** (`CoreLockCost`): the majority can keep a rule that leaves it with less (`heads_keep_costs_NEGATIVE`). In the town that votes by heads the majority eats 0.45% to 0.49% less at rest than in the town that votes by
  claims, and the first household 0.94% to 0.97% less. The levy on claims lowers capital, and wages fall with it. When capital's part of output is below labour's, a household without claims ends with less than under a levy on work
  (`rest_shifts_all`). That such a levy falls on wages in the long run is old (Chamley 1986, Judd 1985). One bound holds for every household between two rests (`rest_bound`), and at given prices on any path (`little_to_lose`). Both shrink
  with the width of the ballot. A narrower ballot also makes a lock easier to hold (`narrow_range`). The way from one rest to the other is **OPEN**.
- **The locks survive foresight, for a small levy** (`CoreForesight.foresight_keeps_heads_rule`, `foresight_keeps_claims_rule`): voters foresee the full path of capital, wages and returns after a change. At yearly numbers, for any levy up to 0.2% of output, motions to move the levy or to change the voting rule itself fail in both towns. Two foreseen vote dates on the rule are proved next (`CoreLaterVotes`), while re-voting at every date stays **OPEN**.
- **Two foreseen vote dates on the rule** (`CoreLaterVotes.two_votes_keep_heads_rule`, `two_votes_keep_claims_rule`): the charter is voted at date `0` and again at any later date `T`. Class ordering between claims and work holds under any node-varying schedule of voting rules (`above_stays_withRules`). Switching to votes by claims at date `0` leaves the rich household with more than half of all claims at every node of date `T` (`no_undo_claims_at_T`), so the head-majority cannot vote the rule back at date `T`. Keeping either initial charter defeats switching at date `T` under continuation foresight for any levy up to 0.2%. At a 1% levy (`promise_overturned_at_T_NEGATIVE`), all three households eat more at rest with the levy on work, yet `headsRule` from date `T` onward always puts the levy back on claims.
- **A clause that wealth can't close** (`CoreOpenClause.clause_open`): a clause on changing the rule that counts heads, or anything else that claims don't move, stays open to every group above its quota. A
  clause by claims is open to nobody but all together. No clause is open to two groups with no member in common (`no_neutral_clause_NEGATIVE`). That people obey the clause is assumed.
- **A lock is not a law of rising concentration** (`CoreShareFormula.share_formula`): with one patience, no risk and claims for all, everybody's part of all claims moves away from or back to its part of the
  work by one common factor. A larger owner who alone holds the rule for ever can leave the smaller one's part exactly where it was (`share_still_NEGATIVE`).

## Where we stood before the core (stages up to 1784)

**In one sentence:** we have built, and a computer has checked, an integrated productive-ownership
economy, within a stated class of models, that runs on ownership instead of interest. It clears its
markets, rebuilds its own capital, grows, and decides how new ownership is shared. It has formal
extensions into ESC finance institutions, stochastic economics and governance. Every step is proved,
and so are the places where it fails.

What has been proved, from the ground up:

1. **Markets clear with no interest rate.** A competitive equilibrium exists with positive prices,
   binding budgets and exact clearing. The first welfare theorem holds.
   For the second, only a nonzero separating price is proved. Time value comes from patience,
   not from a lending rate. This holds with many households, incomplete markets, many dates and
   production (Stages 183–390).
2. **One economy holds all the pieces at once.** Households, enterprises, competing funds, energy
   allocation, reserves and secondary share trading sit in one simultaneous equilibrium. It runs
   over time with perfect foresight and no debt or forward contracts (Stages 846, 852, 869).
3. **The economy rebuilds its own capital.** Goods are made from goods. Outside endowments can be
   zero. A productive technology reproduces its inputs from one initial stock, and the exact
   condition for this (Hawkins–Simon) is proved (Stages 872–877).
4. **It is a lasting equilibrium, and it grows.** Over an infinite horizon the reproduction path is
   an equilibrium in which every household does as well as it possibly can. The economy grows at a
   positive rate while a fund owns part of the capital and carries it forward as a reserve
   (Stages 878–880).
5. **It decides who owns the future.** Patient savers gain ownership under pro rata issuance. An
   equal part in issuance puts a floor under everyone. A rule that responds to concentration
   settles near equal shares, which no fixed rule can do. When households vote on the rule, the
   vote picks one fixed rule and never switches, and who gets the votes decides the outcome.
   With the no-borrowing limit imposed, saving is derived from each household's problem: the most
   patient household holds all capital, the others consume their grant and sit exactly on the
   issuance floor. Without the limit the resting share is unique for any patience. The grants are
   now wages paid from production, capital wears out, and at the stationary state one statement
   holds production, wages, optimal saving, ownership and the reinvestment that rebuilds the stock.
   Tied savers saving the same fraction converge to equal shares from any start, and with any
   number of savers at fixed saving fractions the share path reaches the unique split from every
   start at a geometric rate (Stages 356, 881–994).
6. **One theorem holds the productive economy together.** Household types choose their hours and
   labour clears at every date. Output comes from technology `A K^α L^(1-α)` and equilibrium
   labour. Investment is financed by issuing ownership units at the unit price `(1 - δ) K_t`, and
   no interest-bearing claim exists. For this economy, with `λ < 1`, the infinite-horizon
   equilibrium exists and is unique, there is exactly one stationary equilibrium, and every
   equilibrium converges to it from any start. Every share keeps a positive floor. With the
   saving share `s*` the limit is the patient Ramsey state and ownership returns `1/β`. With
   technical change at the given rate `g` there is a balanced growth path (Stage 1028,
   `productive_ownership`, Stages 984–1028). This is proved with a constant saving share `s`,
   given saving fractions `κ_i` and given incomes `m_i` in the hours decision. Those are its
   limits.
7. **The given parts start to be chosen.** Saving and dividend income in hours now come from
   households' problems at the stationary state (Stages 1106–1107). Along the transition, owners'
   saving is derived and optimal for the returns the economy produces (1116–1117). Under shocks,
   saving `αβ` beats every plan (1118), and for any concave utility the optimum is a market
   equilibrium when Euler conditions hold (1119). Around the core, v2.30 adds uncertainty, evidence,
   Event-State-Contract finance, productive networks and governance, and joins the ESC chain to
   production and issuance (1040–1105). Later stages run through Stage 1784 in v2.35,
   including post-wage economies (1417–1466), the Full Formula (1467–1516), TEER
   (1517–1616) and joint endogenous equilibrium (1617–1666) and the closure programme
   (1667–1784); the Stage 1656 joint
   capstone and Stage 1665 flagship are PARTIAL, with the supplied-versus-derived
   residuals stated in their module headers, so one unconditional dynamic equilibrium
   joining all of these is not claimed.

**Why this is not nothing.**

- **Scale.** Main has 2,106 Lean modules and 23,302 audited results, each resting
  only on the three standard axioms of mathematics. To our knowledge this is one of the
  largest machine-checked bodies of economic theory. Anyone can rebuild it from source.
- **It removes the loan.** The classical existence theorems of Arrow, Debreu and McKenzie always
  kept the loan contract. This work takes it out and still gets equilibrium, efficiency, growth
  and capital reproduction.
- **It proves its own limits.** Each positive result comes with a proved failure case: where debt
  appears, where date-by-date budgets lose efficiency, where reproduction fails, where no fixed
  issuance rule works. A reviewer can see exactly where the claims stop.

**Not yet claimed.** In the integrated economy the saving share `s`, the saving fractions `κ_i`
and the incomes `m_i` used in the hours decision are given numbers. The fixed point that makes
them the outcome of households' own problems at equilibrium prices is not built (Stage 1028,
PARTIAL). Stages 1656 and 1665 are likewise
PARTIAL and do not discharge that fixed point unconditionally. Optimal saving is proved
for one representative household with bounded utility
(Stages 1020–1021); for log utility with `δ < 1` an optimal plan is not shown to exist. Growth is
at the given rate `g`, and for this technology saving cannot change it (Stage 1022). The floor
under every share is paid by the equal grant, which is a value transfer (Stage 1013); with
`λ = 1` the floor and the unique split are lost. Welfare is proved for a representative
household only. The Stage 874 equilibrium is not shown to be the reproduction path (Stage 1019).
Voters in Stage 882 look one date ahead. Nothing here is a calibration, a legal opinion or a
Shariah ruling.

## Since 6 November 2026: Stages 388–1146 (historical tranche table)

Every module listed is in `formal/`. Through Stage 983 each builds in a fresh CI `lake build` of the whole library
with 0 errors and no `sorry`, and every audited declaration uses only `propext`, `Classical.choice` and
`Quot.sound`. Stages 984–1039 (v2.29) and 1040–1119 (v2.30) pass the same check in the CI build of the release branch, with axiom logs
in `evidence/axioms/`. Stages 1120–1146 and all later stages through 1784 are
integrated and published in v2.35; the table below ends at Stage 1146 and is
retained as that tranche's historical account. Stage-by-stage
statements and limits are in `docs/stages/`; the full status table is `docs/INTEGRATION_STATUS.md`.

| Layer | What is now proved | Boundary |
|---|---|---|
| Sequential incomplete markets and path uniqueness (388–395, v2.5) | Two-date equilibrium with incomplete markets and heterogeneous CRRA; consumption floors; strict rationalisation; uniqueness of the equilibrium path under issuance. | Stated preference and issuance classes. |
| Integrated cycle (396–489, v2.6–v2.7) | Formation, escrow, equilibrium at every date, loss waterfall, limited liability, reinvestment, governance, evidence-gated execution and disputes composed into one run on every shock path; multi-issue existence and uniqueness for log, CRRA and CES households. | Production plans, shock laws and evidence are supplied; tested storage is not a proof of real storage. |
| Productive loop (490–762, v2.8) | Project choice, capacity and effort, output, reserves, losses, payouts, votes and reinvestment each determined inside the model; event-tree equilibrium with incomplete markets for every risk aversion; path uniqueness; Fisher markets with different beliefs. | Several links are proved one at a time; see `INTEGRATION_STATUS.md` §2c. |
| Funded cycle (763–794, v2.9) | A reserve fund `B` in the state: households receive `ω_h ρ B`, the fund pays admitted claims, takes contributions and owns a production tranche whose dividend enters its next balance. Formation, funded cycle and dated dispute register in one theorem from primitives. | The tranche share `g` is assigned by rule, not bought at a market price. Under joint failure the dividend is zero (proved limit). |
| Forward valuation (795–800, v2.10) | Buyers at formation price the whole later payout stream as a fixed point `V = C(a(V))`; date-1 and later-date claims derived; reduced date equilibrium continuous in incomes, savings and primitives; per-unit issue claims priced forward. Fund floor pathwise under recurrent productive dates (796) and in expectation under any shock law (798). | Uniqueness of the fixed point needs an extra contraction condition. Recurrence (796) and the probability bound `p` (798) are assumed, not derived. A certificate that reads the state can make the gated path jump (`cert_breaks`), so valuation needs a certificate that reads only the date's evidence and shock. |
| Fund constitution (801–806, v2.11) | The payout share is chosen unanimously (unique payout-maximising share under a reserve target); joining is voluntary under fair shares; the tranche is bought at a reserve-safe price the seller accepts; reliability derived from production and evidence error rates; incentive-compatible claims and the least covering cap; a constitution meeting all of these at once, paying the most any covering constitution can. | Steady state or in expectation; the reserve target `T` and honest claims `E` are primitives; the constitution is not unique and not shown welfare-optimal. |
| Ownership against debt (807–817, v2.12) | For one energy-to-compute project financed both ways: a worse shock, a supply-chain default or a depreciation causes debt default and (if guaranteed) public cost, while an ownership claim never defaults; ownership moves bad-state risk to the investor; a collateral gap opens iff obsolescence outpaces amortisation; the least retention `δ̄/y` keeps capacity, while debt above the net yield exhausts it; net foreign exchange differs by state but not in expectation, with the least foreign share explicit; an optimal energy allocation exists, is certified by a shadow price and is chosen unanimously by members. | Revenue verifiable; prices, exchange rates and the energy price exogenous; linear returns per use; members risk-neutral over value for unanimity; no market clearing across funds. |
| Constitution from primitives (818–828, v2.13) | One theorem derives the contributions (household optima), the dividend, the seller's valuation and the Nash tranche price (production and patience), verification and the false-claim threshold (one evidence test), the expected claims `E` and the least reserve `T*` (loss law), with a stated welfare objective that the chosen test maximises for every member, and connects 804, 805 and 806. Companions: any continuous test family, members of different patience, repeated shocks, other second-date income; 817 restated with feasible shares. | Steady state and one shock in the main theorem; `C` and `T` derived as a set; welfare objective stated; companions proved separately; not a dynamic general equilibrium; the energy fund not yet connected to the constitution. |
| Joint constitution and energy fund (829–831, v2.14) | Under the every-path criterion the capacity is `C = Lmax` and the reserve is never drawn; the companions (any continuous test family, different patiences with a unanimous tranche price, other income with a self-fulfilling return, repeated claims) hold in one theorem; the energy project's capacity and home dividend feed the constitution date by date, with all claims paid, capacity kept and no default on every depreciation and claims path. | The every-path criterion is stated; in 831 the cash yield `y` and the foreign share `β` are given; 830 and 831 are separate theorems; exogenous prices and exchange rates; no transition between steady states. |
| One theorem (832, v2.15) | The constitution and the energy fund in one statement: cash yield from the optimal energy allocation, least foreign share for the investor's required receipt, contributions at the return including the energy dividend, with the evidence test, tranche, capacity state, claims and reserve. | Primitives, the reserve `T > 0` and the every-path criterion stated; no uniqueness, price formation or transition. |
| Uniqueness, several funds, transition (833–837, v2.16) | The 832 constitution's numbers are unique (allocation and test need not be); several funds with an explicit optimal split and returns fulfilled in every fund at once; a time-varying claims bound with the exact phase-in condition `k (L1 − L0) ≤ T`; step uniqueness with several states and increasing returns; forward uniqueness without a contraction. | Several-fund returns not shown unique and their inflows given; best phase-in length not derived; 836 bound sufficient only; 837 conditions not shown for the 788 cycle. |
| A general dynamic economy (838–840, v2.16) | The constitution across a change of regime (ownership share never short, phase-in iff `k (L1 − L0) ≤ T`); Arrow–Debreu on dated goods with several enterprises owned through shares and no debt: equilibrium exists, is efficient, and derives energy prices, energy values and the real exchange rate; with a budget at every date and ownership the only link between dates, equilibrium exists with clearing at every date and owners solvent at every date. | No uniqueness, stability or convergence; finite horizon; no money or nominal exchange rates; 840 not shown efficient, its per-date normalisation is a convention; the 832 constitution not yet derived as this economy's equilibrium. |
| The constitution as an equilibrium, and the dynamic questions (841–845, v2.17) | In the 840 equilibrium with the energy fund as an enterprise: the 815 allocation at equilibrium prices, `(R − 1) S = n` with `R ≥ 1` for every enterprise calling capital, pro-rata funding, non-negative dividends, solvency at every date; uniqueness under gross substitutes and convergence of price adjustment; an infinite horizon with date budgets; money with unique price levels and nominal exchange rates; unique several-fund returns under a small-inflow condition. | Contributions pro rata, not the voluntary `S(R)`; investor's exact `Q`, evidence inflow and reserve not derived; no efficiency; no goods carried between periods; fiat money worthless in a finite horizon, cash in advance supplied; 842 conditions on excess demand supplied; 845 condition sufficient only. |
| Integrated ownership economy, debt/efficiency/FX dynamics, and mathematical boundaries (846–851, v2.18) | One simultaneous Kakutani equilibrium couples voluntary household contributions to competing funds, enterprise production (including the 815 energy fund), fund ownership acquisition, physical claims reserves, IC evidence payouts and date-by-date clearing under one endogenous `(p, v)`, with exact clearing under strict monotonicity and an active 2-household CARA witness (846); ownership vs. debt at endogenous equilibrium revenues, infinite-horizon integrated path with physical storage and endogenous fund-ownership inheritance, and sharp Pareto-efficiency boundary including concrete counterexample `ineffEconomy` (847); foreign investor required receipt `Q` and `NetFX` at endogenous revenues, cash-in-advance nominal price levels/FX, neutrality, finite-horizon fiat worthlessness, and exact `PFin` uniqueness/stability under gross substitutes (848); unconditional impossibility of exact finite concave SMD rationalisation for continuous non-Lipschitz demand (849); Stage 746 unbounded log rewards closed for every `R ≥ 1` (850); sharpness of Stage 836's `Σ k_h < 1` bound, multi-state antitone forward uniqueness + boundary counterexample, and non-CRRA `LogPlusOverlap` uniqueness under `RRA ≤ 1` (851). | Primitives, evidence curves and cash-in-advance supplied; no cross-period perfect foresight in `integrated_dynamic_path`; date-by-date budgets can fail Pareto efficiency (847); `LogPlusOverlap` uniqueness not claimed for `RRA > 1`; gross substitutes not derived from general preferences; fiat money worthless in finite horizon. |
| Ownership liquidity, nonlinear risk sharing, entry/scale, adversarial evidence, price of time and scale invariance (852–857, v2.19) | Secondary direct equity trading inside Stage 846 with endogenous First Welfare under spanning/interior holdings and sharp inalienable-income and incomplete-span failures (852); default-free nonlinear sharing strictly Pareto-dominating linear equity on endogenous revenues, with reserve floors and the exact capacity boundary (853); endogenous entry/exit and unique scale with selective-entry witness, and competitive non-existence under indivisible fixed costs (854); stake-slashing and challenges at Stage 846 prices with exact external-briber threshold and a unified collusion-proof equilibrium, plus unchallenged-collusion and bribery-breaks limits (855); price of time derived from real ownership returns with no exogenous rate and no unique implied risk-free rate in incomplete equity-only markets, and salam efficiency with the El-Gamal equivalence boundary (856); Drèze shareholder-MRS valuation restoring exact per-date rescale invariance after Stage 846 unit weights proved not invariant (857). | Primitives supplied throughout; no efficiency without spanning/interior holdings (852); no unbacked default-free promise above the revenue minimum (853); no price-taking equilibrium guaranteed under fixed costs (854); unchallenged collusion persists at any stake (855); an intertemporal price of time remains (856); shareholder unanimity fails outside spanning (857). |
| Certified computation, convergence, fund competition, risk/mechanism/fairness engines, and four sharp boundaries (858–870, v2.20) | Radii-polynomial certified equilibrium balls in `ℝⁿ` (858); Boyd–Wong and monotone box convergence (859); supermodular competing funds, Topkis comparative statics and potential games (860); undiscounted average-reward reserve control under minorization (861); convex order and Kelly equity-only growth (862); cooperative Core and Shapley fund allocations (863); strategy-proof VCG funding and stable matching (864); `α`-fair distribution and fair-division bounds (865); interest-free market-making and common-knowledge agreement (866); several-fund uniqueness unconditional, so Stage 845's bound is not necessary (867); `LogPlusOverlap` uniqueness boundary sharp at `RRA = 1` with three equilibria beyond it (868); cross-period perfect-foresight equilibrium with storage and ownership inheritance, Euler equations and stationary infinite-horizon optimality (869); strict gross substitutes derived from heterogeneous CES `σ_i ≥ 1` with exact `σ < 1` failure (870). | Ports are Lean 4.35 adaptations with original bridges (see `NOTICE.md`); certification/uniqueness only inside the stated balls and conditions; no average-reward convergence without minorization (861); no `LogPlusOverlap` uniqueness for `RRA > 1` (868); no general perfect-foresight uniqueness (869); no gross substitutes for `σ < 1` (870). |
| Produced capital, zero outside endowments and reproduction (872–877, v2.21) | Perfect-foresight equilibrium with a general input-output matrix `A`, Stage 869 as `A = diag γ` (872); a pass-through fund with rates `τ` and evidence shares `σ` in every date budget, balanced at every date (873); equilibrium with zero outside endowments at every date under survival, by a `1/(n+1)` limit (874); Hawkins–Simon: `A` productive iff `1 - A` has a non-negative inverse, unique quantities and prices (875); a stationary reproduction path from one initial stock, ownership prices with a residual return `π`, and the exact failure boundary (876); all of these stated together for one `A` (877). | The equilibrium path of 874 is not proved to be the reproduction path of 876; finite horizon only; the fund keeps no reserves across dates; enterprise capacity `Y` is a primitive. |
| Stationary equilibrium and balanced growth (878–879, v2.22) | Over an infinite horizon with `β (1 + π) = 1`, the reproduction path of 876 is an equilibrium: labour, goods and ownership clear at every date and each household's stationary plan beats every feasible debt-free path (878); a productive technology grows at a positive rate forever, with an exact failure boundary (879). | No convergence from 874 to 878; one basket and fixed labour; balanced growth is not shown to be an equilibrium. |
| Growing funded equilibrium and reciprocal rules (880–881, v2.22) | With labour growth `γ` and `β (1 + π) = 1 + γ`, an equilibrium grows forever while a fund owns part of the capital and carries it as a reserve (880); an issuance rule that responds to concentration settles within the band and pro rata, which no fixed rule does; the concentration index is not an exact macro state when patience differs (881). | Growth rate given; one threshold rule; no convergence from 874 |
| Voted ownership (882, v2.23) | Shares are a distribution; the saving rate equals patience, and pro rata compounding drives less patient shares to zero while an equal part floors them; a myopic majority vote on the issuance mix picks the most mixed rule or pure pro rata by weight below versus above the mean, and never switches. | Myopic voters; patience given; joint path with issuance not solved |
| Votes looked ahead, priced issuance, and the joint path (883-894, v2.24) | Forward voters still pick constant plans (883); issuance sold at a unique clearing price, fair-sale neutrality when the price is fair (884); saving and issuance on one joint path with grants counted as wealth, using the unconstrained saving step (885); two households: exactly one resting share, reached from every start, with a geometric rate bound (888, 892); any number with equal patience reaches equal shares geometrically (893); price-taking bidders pick exactly the no-arbitrage price (887); strategic votes today gain nothing whoever votes later, also share-weighted (890-891); horizon plans converge with exact gaps (886, 889). | Strategic coalitions and votes that move shares outside issuance not modelled; unequal patience with three or more households open; the rate bound is not sharp; horizon convergence at stationary prices only. |
| Cash shortfalls, transfers, credit, rank and changing rules (895-906, v2.24) | A cash shortfall is an exact zero-sum transfer (895) split by cash shares (896), linear in cash with an exact ceiling (899), closed exactly by interest-free credit `B*` (900); rank order, weak and strict, is kept for any patience (897, 901) and under rules that change every date (906); changing rules converge under equal patience (898, 905); without the grant a less patient share tends to zero, with any equal grant nobody vanishes (903-904); horizon gaps vanish (902). | Interest-bearing credit and who supplies credit not modelled; convergence with unequal patience under changing rules open; nothing claimed when the richer household is less patient. |
| Saving with no borrowing and the ownership it produces (907-918, v2.25) | The limit `a_t ≥ 0` is imposed and saving is derived: an Euler test proves optimality (907); consuming the grant is optimal when grants grow fast enough (907, 913); extra wealth is spent down by an explicit one-date plan (915); in the stationary state the most patient household holds all capital and the others consume their grants (908), with the return and the unique capital stock set by production (916, 917); the share path from these choices is constant from date 1 with non-savers exactly on the floor (909, 910), strictly below their unconstrained resting shares (918); the unconstrained resting point is unique for any patience, equal exactly when patience is equal (911, 912); the holder's welfare is strictly higher (914). | Convergence with unequal patience and three or more households open; under no borrowing, ties at top patience, several savers, longer spend-down plans and convergence from arbitrary wealth open; grants are given, not wages. |
| Wages, depreciation, the closed loop, ties and convergence (919-942, v2.26) | Grants are wages from production and resources clear, also with unequal labour (921, 925); with depreciation the stock is unique and consumption is output less replacement (922, 923); at the stationary state production, wages, optimal no-borrowing saving, ownership and reinvestment hold in one statement (927); only the most patient hold capital in a stationary state (924); under a tie any split is stationary and resting ownership is a continuum (919, 930); tied savers saving the same fraction converge to equal shares from any start, and do not under purely pro-rata issuance (939-942); factor shares, issuance levers, labour-weighted issuance, large-economy limits and comparative statics (928, 929, 931-938); longer spend-down plans (920, 926). | Convergence from arbitrary wealth in general open; tied savers with unequal saving fractions open; resource accounting off the stationary state open; labour supply given. |
| Transition paths and partial depreciation (943-952, 959-960, v2.27) | Resources balance at every date from any holdings by aggregation of budgets (943); with full depreciation the αβ-investment path converges to the stationary stock from any start, meets Euler and transversality, and no feasible path beats it (945-948); decentralised with one holder and wages, while workers may want to save off the stationary state (949, 950); with partial depreciation a fixed saving share converges to its rest stock from any start, saving α maximises rest consumption, and the optimal full-depreciation path is the fixed-share αβ path (951, 952, 959, 960). | Optimal policy with partial depreciation open (fixed share only); several saving households along a transition open. |
| Labour chosen, and which tie split (944, 953-958, 955-956, 961-962, v2.27) | Closed loop with unequal given labour (944); households choose hours against leisure with a corner and an income effect, holders work less (953, 954); wage-only households choose wage-independent hours, so given weights are derived (957), and the stationary holder works less, or not at all at low wages (958); with unequal saving fractions under pro-rata issuance the most frugal saver takes everything (955, 956), while an equal part gives two savers a unique steady split with the more frugal above half (961, 962). | Joint fixed point of hours, wages and ownership open; convergence to the two-saver split from any start open; more than two savers with unequal fractions open. |
| Two savers converge, many savers settle uniquely (963-964, 967-973, v2.28) | The two-saver share map is increasing and keeps shares in [0,1], and the path reaches the unique split from any start (963, 964); for any number of savers with fixed saving fractions the stationary split reduces to one number (967), exists (968) and is unique (969), orders shares by saving fraction with the equal-issuance floor (970), is equal exactly when saving is equal (971), is unmoved by a common saving shock (972), and every share is capped below 1 with the saving mass between the smallest and largest fractions (973). | Convergence to the many-saver split from any start (n>2) and any rate open; saving fractions fixed; no closed-form split in the fractions alone. |
| Chosen labour solved jointly, and Ramsey optimality (965-966, 974-983, v2.28) | Total labour with the holder's feedback is pinned down interior or corner (965, 974); at the stationary state labour, wages and capital are solved together and output accounts exactly (966, 975); the holder works exactly under a deep-parameter threshold independent of productivity (976, 978), and the joint stationary state is unique (977); with partial depreciation Euler plus transversality suffices for optimality (979, 980), the patient stock is optimal from its own start (981), lies below the golden-rule stock (982), and consumption rises/falls along an Euler path exactly below/above it (983). | Joint loop off the stationary state and approach to it open; optimal path from K0≠k* at δ<1 (existence/convergence) open, sufficiency only (980). |
| Many savers converge (984-994, v2.29) | The share map is a positive matrix then rescaling, keeping total ownership one (984); the simplex is invariant and the fixed point is the split of 967-969 (985); a Lyapunov ratio shrinks by `ρ < 1` each period (986); the split is stable (987) and reached from every start at a geometric rate (988); the rate lies between `θ` and `θ κ_max/κ_min` (990); with changing fractions paths forget their start (991); with the log rule `κ = β` the joint path of 885 converges, ordered by patience (992); tied savers at one fraction go to an equal split (993); possible, reachable and resting splits coincide (994). | `γ = 0` or `λ = 1` gives several resting splits (989); exact asymptotic rate, convergence of each path with moving fractions, unequal fractions among tied savers open. |
| Ramsey with depreciation (995-1002, v2.29) | Finite-horizon optimum exists (995), is unique (998) and meets the Euler equation at interior dates (997); an infinite optimum exists for bounded utility (996); monotone policies converge from either side and the only interior Euler limit is `K*_δ` (999, PARTIAL); comparative statics and exact speed at `δ = 1` (1000); limits of `K*_δ` (1001); decentralisation for one household (1002). | optimal policy and speed for `δ < 1` open; log utility not covered by 995-998; `α` effect not signed (1000). |
| Labour along the transition (1003-1009, v2.29) | Hours for every type (1003), aggregate supply (1004), factor prices off the stationary state (1005), one clearing labour level for given capital (1006), corners and comparative statics in capital (1007), the joint `(K, L)` transition (1008), and convergence to the 974-978 state exactly when `s = s*`, with the 978 corner solved (1009, PARTIAL). | incomes held fixed along the path; optimal saving and moving holder income open; `δ = 0`, `s = 0`, `s ≠ s*` fail (1009). |
| The integrated economy (1010-1017, v2.29) | One household state (1010); hours and saving sufficiency (1011, PARTIAL); profit maximisation and investment financed by issuing units at value (1012); `λ = 1` financing gives the many-saver map with no transfer (1013); finite-horizon equilibrium exists and is unique (1014, PARTIAL); a unique stationary equilibrium (1015); global convergence for the stated economy (1016, PARTIAL); distribution and representative welfare (1017, PARTIAL). | Constant `s`, given `κ_i` and `m_i`; the equal grant is a transfer (1013); `δ = 1` breaks financing; optimal saving, dividend income in hours and many-household welfare open. |
| Finite to infinite horizon (1018-1023, v2.29) | Capacity in 874 derived from technology and labour (1018); the stationary state is an 876 reproduction iff `s < 1` (1019, PARTIAL); horizon-`T` equilibria converge in the product topology (1020); Bellman contraction and value function for bounded utility (1020 supplement); infinite-horizon equilibrium exists, is unique and converges (1021, PARTIAL); unique continuous optimal policy for bounded strictly concave utility (1021 supplement); balanced growth at the given rate `g` (1022, PARTIAL); failure boundaries (1023). | Supplements adapt parts of LeanEconomics (Apache 2.0); 874 path as the reproduction path open; convergence not uniform in `t`; endogenous growth NEGATIVE for this technology; log utility open. |
| One end-to-end theorem (1024-1028, v2.29) | The canonical economy (1024); existence, uniqueness, stationary equilibrium, global convergence, derived output, floor and balanced growth collected (1025, PARTIAL); decentralisation and transfers (1026, PARTIAL); uniqueness, stability and signed comparative statics on the domain `λ < 1` (1027); `productive_ownership`, ten components (1028, PARTIAL). Core scope frozen at 1028. | Saving share, fractions and hours incomes given; welfare representative only; `λ = 1`, `δ = 0`, `δ = 1`, `δ + g ≤ 0` fail (1027). |
| Extensions (1029-1039, v2.29) | Repeated contributions (1029); secondary trading clears only at value (1030); strategic issuance (1031); interest-free funding against ownership finance (1032); reserves with exit at net asset value (1033); CRRA saving with overlap (1034); Stone-Geary complements unique inside capacity (1035); forward valuation by contraction (1036); fiat money without frictions is worth zero (1037, NEGATIVE); non-stationary equilibria (1038); boundary atlas B01-B52 (1039). | Forward-looking contributions open (1029); positive fiat value only with a supplied service flow (1037, PARTIAL); optimal class in 1038 not decentralised (PARTIAL); atlas covers theorem-level boundaries of 984-1038 only. |
| Uncertainty (1040-1049, 1108, 1110, 1118, v2.30) | Markov kernels and shocks (1040, 1041); log saving under uncertainty (1042, PARTIAL); beliefs, incomplete and contingent markets (1043-1045); exchange existence (1046, PARTIAL); stationary laws for every finite kernel (1047, 1110); risk welfare and stability boundaries (1048, 1049); stochastic production with saving `αβ` (1108, PARTIAL), optimal against every plan meeting transversality (1118). | Existence with production and many households open (1046); `δ < 1` under shocks open (1108); other CRRA levels with labour reacting to risk open (1042). |
| Evidence and trust (1050-1059, v2.30) | Accuracy, deterrence iff `G ≤ aF`, proper scoring, audit budgets, unravelling, correlated attesters, appeals, safety invariants, reputation (1050-1058); financing accounting (1059, PARTIAL). | One equilibrium for evidence quality, audit rates and financing open (1059). |
| ESC finance (1060-1069, v2.30) | Primitives, histories, quorum admission, recognition, rights, contracts, lifecycle, claims and waterfalls, disputes and finality (1060-1068); every payment traces to a formed contract, a recorded admitted event, consent and a final unreversed event (1069). | Recognition is not truth (a dishonest quorum can make a false event paid); 1069 PARTIAL for the roadmap goal. |
| Productive networks (1070-1079, v2.30) | Unique gross output, chains, bottlenecks, replacement, sector investment, cross-ownership values, factor allocation, resilience (1070-1078); network equilibrium with ownership prices and the income identity (1079, PARTIAL). | `π` and `w` given (1079); one theorem with all choices together open. |
| Governance (1080-1089, v2.30) | Control vs cash-flow rights, quotas, Nash bargaining, Herfindahl bounds, caps, access, inheritance, levies, payout floors (1080-1088); joined by conjunction (1089, PARTIAL). | Rules as households' own choice, ranking whole systems open. |
| Verification tools (1090-1099, v2.30; intended side branch, verification tooling, not under the Stage 1290 capstone and not a missing link) | Certified bounds, error bounds, intervals, robustness (1090-1093); no single best constitution (1094, NEGATIVE); refinement of two functions (1097); atlas of 22 NEGATIVE boundaries (1099). | 1095, 1096, 1098 are data/simulation, outside Lean; refinement beyond two functions open. |
| ESC in the productive economy (1100-1105, v2.30) | Events to states, states to rights, contracts to production, dynamic settlement (1100-1104); the end-to-end institutional-finance theorem (1105, PARTIAL). | Settled amount assumed equal to investment; disputes need not terminate. |
| Household choice and CRRA (1106-1107, 1109, 1111-1117, 1119, v2.30) | `s = s*` and dividends in hours at the stationary state (1106, 1107); stationary equilibrium is the reproduction path at `s*` (1109, PARTIAL); CRRA precaution, tree, continuity, tree optimality for `γ ≠ 1`, retention loop (1111-1115); log owner's rule optimal for any returns (1116); owners' transition saving in closed form, constant share NEGATIVE off the stationary state for `δ < 1` (1117, PARTIAL); optimum = equilibrium for any concave utility given Euler supergradients (1119, PARTIAL). | `κ_i` not pinned at the Euler equality; convergence of the owner path for `δ < 1`; supergradients for the Class B optimum; one dynamic equilibrium joining ESC, production, households and governance. |
| Closing v2.30 gaps (1120-1124) | Network return and wage from owners and a numeraire (1120, PARTIAL); settlement equal to investment in the cases stated (1121, PARTIAL); owners' choice pins saving weights (1122, PARTIAL); owners' saving under shocks with partial depreciation (1123, PARTIAL); workers' saving along any wage and return path (1124, PARTIAL). | Transition and off-stationary behaviour, saving out of wages and grants, and workers under shocks with `δ < 1` remain open in the parts the notes state. |
| Compute ownership, first pass (1125-1127) | Owners choose compute hardware (1125, PARTIAL); compute cash flow, ownership claims and settlement unit as separate objects (1126, PARTIAL); governance sets the issuance rule inside the economy (1127, PARTIAL). | Prices and inputs still given in parts; vote retaken each date with unequal patience open. |
| Households choose saving (1128-1131) | Consuming the wage optimal under no borrowing in the stated case (1128); workers' saving becomes capital (1129); owners and workers saving in one production economy (1130); stationary ownership equilibrium with chosen saving (1131). All PROVED. | Stage 1131 NEGATIVE part: the stationary equilibrium does not determine the ownership split. This row is the 1128–1131 tranche account; later stages through 1666 are published in v2.33. |
| Shocks and compute industry (1132-1137) | Owner and worker economy under productivity shocks (1132, PARTIAL); compute price from demand, energy supply chosen, bottleneck rents (1133-1135, PARTIAL); hardware, energy, cooling and network chosen together (1136, PROVED); one competitive compute industry (1137, PARTIAL). | Stationary law for capital under shocks and the operator shares remain open in the parts the notes state. |
| Compute finance, evidence, distribution (1138-1144) | Obsolescence, resale and reserves (1138); OWRV upkeep bridge through a pinned dependency, proved theorems only (1139); project financeability and lifecycle reserves (1140, 1141); compute jobs as ESC events, states and rights (1142); adversarial evidence (1143); ownership distribution of the compute firm (1144). All PROVED. | Evidence recognition is not truth; real custody, legal title and demonstrated outcomes are outside the model. |
| Compute capstone (1145-1146) | Governing the compute firm (1145, PARTIAL); one-period computational ownership equilibrium, log utility and full depreciation (1146, PARTIAL). | Dates linked by compute capital, partial depreciation and CRRA in the capstone, and ownership-share dynamics are not claimed by Stages 1145–1146 themselves; later stages through 1666 are published in v2.33. |

What is supplied rather than chosen: the primitives of the 823 theorem (endowments, patiences, technology, the
evidence technology, the claimant's stake and the loss law) the stated welfare objective and (v2.14) the every-path payment criterion. Since v2.11 the payout
share `ρ`, the claims cap `κ`, the fair shares and the tranche price are chosen (801–806); since v2.13 the
contributions, `D`, `v_s`, the price, verification, `E` and the reserve set `T ≥ T*` are derived (818–823). Stage 796 derives the least initial contribution for the largest guaranteed floor; it is not a
welfare-optimal fund constitution. Authentication, attester honesty, asset existence, custody, legal title, real
settlement, calibration and Shariah review are outside the formal model; the repository holds no real funds or
external evidence. Open mathematics and next targets are in `docs/ROADMAP.md`.

## Foundation results (account of 6 November 2026)

The project has progressed from benchmark-independent
valuation to a connected, conditional theory of ownership markets and selected
funding institutions. It is not merely a proposal to set an interest-rate symbol
to zero. It also is not a completed operating financial system.

### The wider picture

The book asks how an economy organized around productive participation could
provide the useful functions bundled inside debt. The focused mathematical paper
constructs valuation and equilibrium mechanisms. The seven ESC papers address
institutional design; simulations test specified rules and trade-offs. The
formal applications begin connecting economic rights to resource-conserving
execution. Each contributes something different.

The resulting architecture makes four questions explicit: **who can act, on what
evidence, with whose resources, and who bears the consequences**. Its potential
is to make ownership finance inspectable and testable, not to make real losses,
conflicting interests or institutional power disappear.

### Completed mathematical results

“Verified” below refers to the stated formal theorem under its assumptions, not
an approval of an entire institution. Only the 4.35 foundation and Stages
183–220 accepted dependency chain, Stage 222 frontier, Stage 224 strict/stress/reserve extension, Stage 226 payout/price-certificate extension, Stages 228–249 production/welfare/frontier extension, Stages 250–387 (ownership, dynamics, interest-free contracting, heterogeneous patience and access, long-run ownership distributions, equilibrium paths, interest-free money, incomplete markets, and Sonnenschein–Mantel–Debreu; see `docs/stages/`), and the later Stages 388–800 summarised above, are included in this repository release. Earlier
benchmark/diffusion results are described as programme context, not newly
released or independently rebuilt by this package.

| Part | Established achievement | Boundary / what does not follow | Evidence route |
|---|---|---|---|
| Valuation mechanism | Productive payoffs and probabilities enter household valuation; resources, preferences, supply and permitted trades determine equilibrium. No externally supplied lending benchmark is necessary in these constructions. | Time preference, state weights and discounting remain. A valuation identity alone does not determine all untraded claims. | Focused paper; original foundations and ownership extension. |
| Fixed-date example | The specified one-share economy clears at about 17.073872, distinct from its expected payoff of 13.7. Actual household optimization supports the holdings. | A solved model, not an estimated market price or every economy. | Current focused manuscript; not exported in this release. |
| Timing dependence | Changing which outcomes settle earlier/later can change prices and holdings while preserving both marginal distributions. Benchmark global ordering and broader local comparisons are established. | No universal sign; price-neutral reallocations can occur. | Earlier benchmark/comparative-statics programme, including final Stage 109 bridge. |
| Continuous-time construction | A positive valuation deflator and a scoped literal-holdings, process-level self-financing bridge are established. | Supplied dynamics, integrability and strategy domains; shorting and implied safe returns differ from the restricted household example. Not all semimartingale markets. | Accepted Stage 92; current supplement, not copied into this release. |
| Classical GE machinery | Fixed-point, maximum and equilibrium machinery supports specified preference, asset-market and date-event constructions. | Classical economic existence is not a new discovery; the original bounded and CRS constructions retain their conditions. | `GEOverlap.lean`, 25 original headline audits. |
| Actual broad ownership existence | Heterogeneous finite CRRA households, nonnegative overlapping payoffs, actual global optimization, positive prices/current consumption, exact clearing, and zero initial asset holdings are connected. Artificial portfolio caps and initial-share floors are removed. | Positive current resources and future income/weights/curvatures, positive supply and full column rank remain; technology/payoffs are supplied. | Stages 183–189; `CRRAOwnershipLimit`. |
| Actual multiplicity | A heterogeneous full-rank ownership economy has equilibria at `(2,1)` and `(3,1)`, with global optimization checked. | Universal price uniqueness for the broad class is false, not an unfinished proof. | Stage 191; `OverlapMultipleEquilibria`. |
| Conditional actual uniqueness | Around a supported no-net-trade reference, sufficiently small admissible joint primitive changes have exactly one actual equilibrium, excluding alternative actual equilibria of each admitted economy. | Local in primitive/reference data; not arbitrary remote or net-trading reference economies. | Stages 192–201; `NonlinearPhysicalBoundary`. |
| Boundary sensitivity | Unique tangent responses and a tangent-input Lipschitz bound connect to actual one-sided Hadamard price/holding responses, including simultaneous weak ownership corners. | Genuine kinks need not have ordinary derivatives. No universal global nonlinear two-shock Lipschitz or numerical-radius certificate. | Stages 199–201; `TangentMarketExistence`, `TangentSolverStability`. |
| Joint primitive changes | Resources, independent incomes, state weights, productive payoffs, ownership/supply and curvature enter the connected local response theory. | Changes must remain admissible; zero payoff entries impose relative/tangent restrictions. | Stages 195–201. |
| Proportional ownership certificates | Positive denomination preserves affordable competitors, optimality, equilibrium and statewise distributions. | A bounded certificate/sukuk application, not every sukuk contract, title, liquidity or legal/religious approval. | Stage 203; `OwnershipCertificates`, 29 endpoints. |
| Funded mutual protection | Explicit benefit caps, proportional exhaustion, residual ownership, productive backing and current-cost allocation conserve available resources. | Does not prove actual contribution demand, joint pool/ownership clearing or complete catastrophe coverage. | Stage 204; `FundedProtection`, 25 endpoints. |
| Supplied compute enterprise | Physical bottlenecks bound output; funded costs generate net receipts connected to actual ownership valuation and settlement. | Inputs, demand and operating policy supplied; no automatic fundraising, optimal scale or profitability. | Stage 205; `EnergyComputeOwnership`, 21 endpoints. |
| Dated funding | Construction plus the exact prefix-deficit buffer is necessary and sufficient for affordability along each supplied operating path. Terminal cash reconciles. | Positive terminal profit alone is insufficient. Omitted shocks/costs or delayed receipts can invalidate the cashflow premise. | Stage 207; `FormationLedgerCore`, `FormationLedgerBridge`. |
| Distribution ledger | Eight admitted operation types preserve stock/cap, funded claims, reservations and recorded cash through finite histories. | Abstract rules, not source refinement, authenticated wallets, durable storage or custody truth. Allocation policy is a premise. | Stage 207, part of its 39 endpoints. |
| Integer-lot inheritance | A divisible optimum/equilibrium inherits grid optimality/clearing when actual endowments, supply and holdings are already commensurate. | No costless rounding or general discrete-market existence theorem. | Stage 207. |
| Primary escrow lifecycle | Consented settled subscriptions fund a fixed issue; close covers construction plus reserve; gates control release; active ownership reconciles; cancellation refunds remain affordable and cannot repay the same entitlement twice; disputes pause named actions. Released operating cash meets the imported buffer criterion. | Stage 209 alone supplies price/plan, with no fees/partial draws or custody/title/liveness proof. Later formation/executable extensions are listed below. | Stage 209; `PrimaryEscrow`, `EscrowFundingBridge`, 32 endpoints. |
| Voluntary primary formation | Actual household demand and price-taking issuer participation support funded formation iff demand at the cost-covering floor covers supply; formed price and holdings are unique in the stated class. | One fresh fixed-scale issue and supplied operating plan. Independent positive future incomes and arbitrary positive CRRA curvatures are covered; not every project can raise money. | Stages 211/213; 103 endpoints across six modules. |
| Actual choices to reached escrow | Actual optimal holdings/consumption and supplier participation connect to a reached funded/released state for arbitrarily many finite buyers when the actual holdings fit natural lots. | Evidence supplied; exact compatibility, not arbitrary rounding or a general discrete-market equilibrium. | Stages 212/214; 24 endpoints. |
| Financeability frontier and safe reserve window | Same-supply formed plans have identical actual prices and holdings when household primitives/payoffs are fixed. Formation and dated affordability hold iff required buffer <= reserve <= issue proceeds minus construction and outside option. | Supplied plan and paths; changing payoffs or scale is a new economy. Cash-path safety alone does not establish terminal distribution compatibility. | Stage 222; `FinanceabilityFrontier`, seven endpoints. |
| Strict voluntary participation | Strict issuer entry iff actual demand at the funding floor strictly exceeds supply. Each subscriber strictly gains over zero investment iff its actual holding is positive; some positive subscriber exists. A supplied construction-six variant strictly benefits its issuer and both subscribers. | Specified outside options and fixed-scale plan, not universal welfare. The original construction-seven persistent fixture remains unchanged. | Stage 224; `StrictPrimaryParticipation`, seven endpoints in the joint module. |
| Cashflow stress tolerance | An adverse cumulative-receipt gap bounded by epsilon raises minimum reserve by at most epsilon; a two-sided bound gives a reserve Lipschitz bound. Stress reserves combine with the actual funding ceiling. | Supplied aligned dates/paths; conservative stress window is sufficient, not necessary for a loose bound. Payoff or settlement changes require revaluation. | Stage 224; `CashflowStressReserve`, seven endpoints in the same module. |
| Exact executable reserve certificate | Signed-integer functions return the least affordable budget and first negative prefix. Any positive currency quantum decodes exactly to real cash safety. Successful certificates compose with strict actual formation. | Exact representation, not rounding, truthful forecasts or real custody. Parser/IO remain tested. | Stage 224; `ReserveCalculator`, nine endpoints; 566 exact runtime comparisons and seven malformed rejections. |
| Integer payout and fee distribution | A declared ordered cumulative-quota rule pays integer cash after a basis-point fee with exact fee-plus-owner conservation, zero payment to zero ownership, and per-payment error below one minor unit; currency scaling preserves the budget. | The declared ordered-rounding rule, not the older largest-remainder allocator; account order/splitting affects rounding; fees must be contractual terms. | Stage 226; `ConnectedPayoutPrice`; 508 exact payout comparisons and eleven malformed rejections. |
| Certified actual price bounds | Feasible household-score certificates enclose the actual formed price and bound midpoint error, including strictly inactive households; a log-utility example gives `[199/100, 201/100]`, midpoint error at most `1/100`, from exact score signs without inserting the known price. | A conditional certificate, not a general numerical solver or a trading-convergence proof. | Stage 226; `ConnectedPayoutPrice`, `PriceCornerCertificates`; 27+3 endpoints. |
| Integer money | Accepted natural-number money operations decode to the real-valued lifecycle under a positive currency quantum. | Forward refinement under exact representation; no general rounding or fee allocation theorem. | Stage 215; 25 endpoints. |
| Executable dispatcher | The same Lean function used by runtime controls implements admitted steps, preserves full state on economic refusal, and inherits finite-history safety. | Typed pure execution with sound external-check assumptions; role labels are not signatures. | Stage 216; 10 endpoints; 20,053 tested requests. |
| Complete state codec | Full terms, resources, balances, ownership, evidence, time and pauses survive exact numeric encoding; context is bound. | Canonical representation is not authenticity. | Stage 217; 15 endpoints. |
| Atomic API protocol | Version checks, exact payload binding, retained journal/cache, retry/conflict/stale behavior and coherent result/state are proved. | A linearized protocol theorem does not prove a database or distributed consensus. | Stage 218; 25 endpoints; 2,281 requests in retained controls. |
| Complete envelope and recovery | Requests, all journal entries/cached outcomes, stores and results round-trip; serialized execution equals the accepted core; admitted recovery equals fixed-policy replay. | Trusted genesis/check policy; cannot detect a self-consistent replacement history or valid-prefix rollback without external freshness/authentication. | Stage 219; 18 endpoints. |
| Concrete SQLite adapter | Actual version-conditioned all-or-nothing updates, reopening, competing writers and process-exit/lost-response cases pass exact controls. | Tested Python/SQLite, not a kernel proof of database, filesystem, hardware or power-loss durability. Mock evidence; no real funds. | Stage 219; 150 comparisons/reopens, eight writer schedules, six process exits, 13 corruption rejections. |
| Connected economic execution | Two households' unique global optima support the specified formed issue; the actual computed request history preserves their consumption/rights and funded operating paths. Its entire final store is recovered and matched in SQLite. | One exact risky synthetic example; issuer accepts break-even equality. Operating paths are supplied, not actual telemetry or implemented operating-payment event types. | Stage 220; 18 endpoints; five actual commits, five reopens, five cached retries. |

The newer broad existence class does not exclude every certain portfolio merely
by assuming full column rank. Absence of an externally supplied lending
benchmark, absence of a primitive loan, and absence of every synthetic safe
return are different propositions.

### Writing, design, experiments and observation

| Programme part | Completed contribution | Evidence level and remaining boundary |
|---|---|---|
| The Economy We Could Own | Integrated sixteen-chapter reading draft connects ownership, protection, custody, claims, governance and distribution. | Explanatory institutional synthesis; not a theorem that every proposed institution works or final publication production. |
| Seven canonical ESC papers | A connected architecture decomposes valuation, protection, ownership, payments, liquidity, monetary incidence and constitutional integrity. | Substantial design/theory drafts; not a fully deployed replacement for every debt function. |
| Legacy 17-paper corpus | Preserved exploration, model development and evidence. | Historical material includes superseded universal scalar-kappa claims; these are not revived. |
| Four-stage study | Organized research programme and retained empirical diagnostics; a versioned WP1B merge/coding repair is complete. | Corrected associations remain descriptive; WP1C identification is separate. Data volume does not certify an entire system. |
| Connected ESC simulations | Specified custody/investment/protection/liquidity mechanisms were tested together, with explicit trade-offs. | Synthetic, supplied rules and parameters; not observed welfare effects or universal superiority. |
| Contract-comparison cadCAD work | Twelve scenarios and 1,200 terminal paths compare allocations under paired physical shocks. | Uncalibrated comparison; ownership reallocates loss rather than preventing physical loss. |
| Tested ledger reference | Stage 206 has 24 unit tests and 48 application checks, including fees/rounding, two-phase withdrawals and replay. | Offline tested code, not formally refined to the published abstract transition system. |
| SpringFish / evidence architecture | Claims-admission states, authority and contestability make evidence and incidence inspectable. | Versions, recorded observations and simulations remain distinct; no universal truth oracle or end-to-end deployment certification. |
| HAMBA | Livestock identity, evidence, marketplace and partner workflow design, prototype and prospective field protocol. | Pre-pilot; simulated paths are not observed farmers, financed animals or measured poverty effects. |
| Bangladesh infrastructure work | A dated case distinguishes installed/usable capacity, accounts and missing contractual evidence. | Does not by itself identify the entire causal loss-to-currency chain or validate every model equation. |

The mathematical manuscript and its existing supplement now explicitly include
selected formation, financeability, strict-participation and reserve results
(Stages 223/225 document revisions). The public source update does not publish
the manuscripts, private data or a new journal upload package. A matching
Word/replication/submission package remains a separate document task.

### The affirmative claim as of 6 November

> We have constructed and machine-checked defined productive-ownership markets
> and connected valuation, equilibrium, sensitivity, backing, dated funding and
> settlement mechanisms without supplying a lending benchmark. We have also
> developed institutional designs and specified simulations that make the
> allocation of authority, resources and loss explicit. The completed results
> provide a substantial conditional foundation for ownership finance. Actual
> voluntary cost-covering formation and a proved pure executable funding core
> are now included, with a bounded persistent demonstration tested against the
> same results. Authentication, real-world custody and demonstrated social
> outcomes remain distinct achievements to establish.

This is a mathematical and structural contribution to the valuation/benchmark
part of the longstanding Islamic-finance challenge. “The 50-year problem” is
not a single historically established theorem with a single agreed solution
criterion. Classical state-price and general-equilibrium predecessors prevent
treating all non-loan valuation as a first-ever discovery.
