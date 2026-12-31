# Verified Foundations for Interest-Free Finance

**Can an economy run on ownership instead of interest?
We have machine-checked a large part of the answer, and we say plainly which parts are still open.**

## Where we stand (main branch, 31 December 2026; latest release v2.37)

The latest release is v2.37. It holds the complete core and stages up to 2040, with 2,024 Lean
modules and 21,811 audited declarations, all on the standard axioms only. The release notes are in
[`docs/RELEASE_NOTES_2026-12-25_v2.37.md`](docs/RELEASE_NOTES_2026-12-25_v2.37.md). They also correct sentences in the
notes of v2.36 that said too much. What is new in v2.37 is marked below. Main has gone on since and holds
2,125 modules and 23,841 audited declarations. The additional core modules are `CoreSelfGoverningLoop` (unified levy, investment and charter choice), `CoreUnifiedFlagship` (growing multi-sector production and endogenous claim prices), and `CoreCommonWitnessAccounting` (the same-tuple accounting obstruction between physical capital and market-valued claims). Their assumptions and limits are recorded in their stage notes. These additions are on the working branch and do not create a new tagged release.

**In one sentence:** within a stated class of models, a computer has checked an interest-free
competitive equilibrium for exchange and dynamic productive-ownership economies, together with
results on production, reproduction, growth, ownership distribution and institutional voting.
In the earlier Stage 1024–1665 capstones, the joint endogenous equilibrium remained **PARTIAL**
(leaving per-date scarcity prices, saving fractions `κ`, and corner supergradients partly supplied);
beside them, the newer complete core (`CompleteLoopVoteTreeJoin` and `CoreJointTuple`) derives household
saving shares, claims income, moving compute scarcity prices, and corner margins inside one stochastic
infinite-horizon equilibrium, and [`docs/roadmap/GENERAL_OWNERSHIP_THEORY.md`](docs/roadmap/GENERAL_OWNERSHIP_THEORY.md)
maps the lift to non-parametric preferences, technologies and open-world trade.

**The complete core (new in v2.36).** Beside those stages, the library holds a core built
from primitives in which the loop is one economy, within the limits named here. With no last date and
uncertain shocks, there is an equilibrium in which households plan without borrowing, vote on who pays
the institution's levy and on new compute, and every use of output is named at every date
(`CompleteLoopVoteTreeJoin.complete_no_last_date`; chosen hours in `complete_hours`). Each ballot there
changes one date's split or one date's investment, with later returns taken as given. The cost of work is
given there, and with chosen hours it is proved to be the real one. There is also one
in which that vote changes how many hours people work, with no last date
(`CompleteLoopHoursVoteJoin.hours_loop`) and for any finite number of dates
(`CompleteLoopHoursVoteTight.split_votes_tight`). The limits: the levy's size follows a given rule, its
cost and the number of failed repairs in a row are bounded, and the equilibrium is not shown to be
unique. Lasting jumps in costs with no last date are covered, together with a reserve, since v2.37
(`CompleteLoopRepairLasting.lasting_no_last_date`). There what a shock brings may depend on the history, and
at most `N` jumps last along each history. That theorem is not joined to the vote that changes hours. An
owner who never works must start with some claims and be impatient enough. Since v2.37 such owners
also vote where the vote changes hours. The finite theorem on hours also needs compute that is scarce at the start and wears
out fast enough. The one with no last date replaces that by a rule on the use of compute, explained
below. The capstone stages above keep their PARTIAL label.

**Questions about the core, answered (since v2.36).** Each answer is for the core with
no last date, within the limits in the header of its file.

- **Paying from measured output, proved** (`CompleteLoopWitness`): with a small error, one honest reading
  and a recount when readings disagree, what is confirmed is never more than what was made. The recount is
  assumed to be near the truth. With no bound on the error, with no recount, or with all readings wrong
  together, it fails.
- **The same rules for everyone, proved** (`CompleteLoopSameRules`): one set of numbers binds every
  household. When the voting rule names nobody, households can swap names, each taking all its data along,
  and the result is still an equilibrium. A rule that names a household breaks it.
- **Proof of one's own history, proved** (`CompleteLoopOwnHistory`): a true record of a household's own
  dates fixes its claims, dues and income. Leave out one date and it may not. Nothing here shows that a
  record is true.
- **A floor and the right to leave, proved** (`CompleteLoopExitInfinite`, `CompleteLoopGroupExit`): income
  from work has a floor under every levy rule in the limits. One household can stop holding claims at any
  date, at the returns of the equilibrium. If it never works it has nothing to live from afterwards. A group
  can take out all its claims, and the economy goes on with new prices and votes, when everybody in the
  group works, everybody who stays works or carries claims, and somebody who stays carries claims. When
  everybody takes out all claims, it does not go on.
- **The smallest share** (`CompleteLoopLongShare`): among owners who never work and have one curvature,
  those with the same patience keep the ratio of their claims. In a certain future with financing open, the
  share of a less patient one goes to zero.
- **The share of a household that works, for a certain future** (`CompleteLoopLongShareWorkers`, new in
  v2.37): a less patient household that works holds no claims at dates that never stop coming, when its
  curvature is that of a more patient one. With equal patience, any first division of claims that the vote
  leaves alone can last for ever, so labour, patience and curvature do not settle the share. With real risk
  see `CompleteLoopRiskRunsOut` below, new on main.
- **Patient owners who never work, a counterexample** (`CompleteLoopPatientOwner`): an economy that meets
  every other condition has no equilibrium with no last date. So the condition on their patience can't be
  dropped.
- **One outcome or many** (`CompleteLoopOneOutcome`): when each household starts with the same part of all
  claims as of all labour, with one patience and one curvature, and they vote on who pays the
  levy, there are as many outcomes as splits on the ballot. With the split fixed where it takes the same
  part of both incomes, plenty of compute that does not wear out and one given floor on capacity, there is
  exactly one.
- **One outcome or many, when people differ or compute is short** (`CompleteLoopOutcomes`, new in
  v2.37): under a rule that needs everybody, or when neither those who work nor the owners who never work
  carry the vote, one economy has an equilibrium for every split of the levy between claims and wages.
  People may differ, within the conditions of the core. In the second case those who work are of one kind.
  When compute is short, one path of compute gives one outcome, if households start in proportion with one
  patience and curvature, the split is fixed there, and financing never closes. After v2.37 the same is
  proved when financing may close, also where compute is short (`CoreShortAndShut` below). The path of compute
  has to be the same: the vote on it can end in two ways, with no last date too (`CoreTwoAnswersForever` below). **OPEN**: when that vote has only one answer, and whether there is
  one outcome when people differ, with the split and the path of compute the same (two cases are proved after v2.37, in `CoreOneWhenUnlike` below).
- **A vote on the levy that changes hours, proved** (`CompleteLoopHoursVoteJoin`): with no last date, a vote
  on who pays the levy changes hours and output, and every use of output is named. Since v2.37,
  owners who never work are covered too.
  A rule caps the use of compute at what firms would want under the heaviest levy on wages, and the rest
  stands idle. When compute is scarce at the start and wears out fast enough, all of it is in use and the rule
  never binds (`CompleteLoopHoursVoteCut.split_votes`). When it wears out slowly, a failed repair can leave
  some idle under the rule.
- **The rule on idle compute can't be dropped, a counterexample** (`CompleteLoopHoursNoRule`, new in
  v2.37): an economy that meets every other condition has no equilibrium with no last date without the
  rule in which investment is paid from the rent and compute keeps its floor, and none at all when there is
  no floor. With the rule it has one. The owner who decides the vote switches between two splits, and what
  people save in expecting either one makes it pick the other. Its numbers are chosen to be exact and are
  not yearly. Whether it can happen at yearly numbers is **OPEN**. Since v2.37
  (`CoreIdleYearly`): it can't when compute is scarce at the start, loses a fifth a year and financing is
  never shut. A start with too much compute, and years when financing is shut, stay **OPEN**.

**After v2.37 (on main, not yet in a release).** Twelve files read more from the core's equilibrium with no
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
  is lost and not rebuilt, and holding one stock alone at its own price, stay **OPEN**.
- **Firms that enter, leave and fail** (`CoreFirmLives.firm_loop`): each sector has many firms, and they come
  and go. One equilibrium serves every history of firms with the same damage to the sectors, because returns to
  scale are constant and all firms that are there use one best technique. A firm fails when a shock damages it
  or when it loses its skill, and named people pay for the loss. That is not bankruptcy, since there is no debt.
  With a fixed cost each firm makes a loss (`fixed_cost_NEGATIVE`). A least size limits how many firms fit
  (`least_size_NEGATIVE`). A better technique kept to one firm lets its profit pass any bound (`better_firm_NEGATIVE`).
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

**Which starts last, what counts as good backing, and one link to two other repositories (after v2.37, on main, not yet in a
release).** Twenty-three files read from the core. One more is a word for word copy from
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

**Rules that people choose, and who ends up owning (after v2.37, on main, not yet in a release).** Thirty-eight files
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

**Older parts (new in v2.37).** Twenty-five new files stand beside the older capstones and
Stages 1785 to 2040. They read the older joint tuple, saving at the margin, firms, power and
who pays for institutions from the complete core. They also prove a private proof in three moves
that needs no assumption, and rules for many items, gates and people at once. Several older tests
turn out to be too weak, and counterexamples show where. No older label changes, and those stages
stay **PARTIAL**. People without a family are now in the core
too, in a file of their own (`CoreNewcomers`).

What has been proved, from the ground up:

1. **Markets clear with no interest rate, in an exchange economy.** In a two-date exchange economy
   with supplied payoffs, a competitive equilibrium exists with positive prices, binding budgets and
   exact clearing (`OwnershipLimit.nonnegative_initial_ownership_equilibrium`). Time value comes
   from patience, not from a lending rate. Related results cover many households and incomplete
   markets in one period (Stage 386). The first welfare theorem is proved. For the second, the
   library proves only a nonzero separating price (`SecondWelfareWrapper`), with no sign and no
   decentralisation to households (Stages 183–390).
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
   vote picks one fixed rule and never switches, and who gets the votes decides the outcome. Saving and issuance are also solved jointly with the unconstrained saving
   step: with two households the joint path has exactly one resting share and reaches it from every
   start (Stage 888), and for any number of households and any patience the resting share is unique
   (Stage 911). With the no-borrowing limit imposed, saving is derived from each household's problem:
   the most patient household holds all capital, the others consume their grant and sit exactly on
   the issuance floor (Stages 907–918). The grants are now wages paid from production, capital
   wears out, and at the stationary state one statement holds production, wages, optimal saving,
   ownership and the reinvestment that rebuilds the stock (Stages 921–927). When several households
   tie at the top patience and save the same fraction, their ownership shares converge to equal
   from any start, driven by the equal part of issuance (Stages 939–942).
   Without the equal grant a less patient share tends to zero; with any equal grant nobody
   vanishes (Stages 903–904). The transition is now traced holding by holding: with full depreciation the
   optimal path invests the share αβ of output, satisfies the Euler equation and transversality,
   and converges to the stationary stock from any start (Stages 945–950, 959); with partial
   depreciation a fixed saving share converges to its rest stock from any start, and saving the
   capital share α maximises rest consumption (Stages 951–952, 960). Labour is now chosen:
   wage-only households work the same hours at any wage, while a capital holder works less and
   not at all if the wage is low enough (Stages 953–958). With unequal saving fractions,
   purely pro-rata issuance hands everything to the most frugal saver, while an equal part of
   issuance gives two savers a unique steady split with the more frugal above half
   (Stages 955–956, 961–962). The two-saver path now reaches its split from any start, and with
   any number of savers the stationary split exists, is unique, and orders shares by saving
   fraction (Stages 963–973), unmoved by a common saving shock (972). The holder's labour, wages
   and capital are solved together at the stationary state, uniquely, with the holder's hours
   decided by deep parameters and wage-only households' total hours `L_w` taken as given
   (Stages 965–966, 974–978); and with partial depreciation Euler plus
   transversality is enough for optimality, the patient stock is optimal from its own start and
   lies below the golden-rule stock (Stages 979–983). With any number of savers at fixed saving
   fractions, the share path now reaches the unique split from every start, at a geometric rate
   (Stage 988) (Stages 356, 881–994).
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
   (1517–1616), joint endogenous equilibrium (1617–1666) and the closure programme
   (1667–1784); the Stage 1656 joint capstone, Stage 1665 flagship and the closure
   capstones (1716, 1728, 1758, 1769) are PARTIAL, with 12 named residuals in the
   Stage 1749 audit, so one unconditional dynamic equilibrium joining all of these
   is not claimed. v2.36 adds Stages 1785–2040, all PARTIAL, and the complete core described above.

**Why this is not nothing.**

- **Scale.** Main has 2,124 Lean modules and 23,839 audited results (release v2.37 has 2,024 and
  21,811), each resting only on
  the three standard axioms of mathematics. To our knowledge this is one of the largest
  machine-checked bodies of economic theory. Anyone can rebuild it from source.
- **Productive-ownership equilibrium.** Arrow and Debreu (1954) price dated and state-contingent commodities without requiring a primitive loan contract, and equity-only macro models go back to Metzler (1951) and Khan and Mirakhor (1988). Our contribution joins capital reproduction, endogenous ownership distribution and collective institutional governance inside one machine-checked dynamic equilibrium, and shows (`CoreJointTuple.unit_cost_pin_NEGATIVE`) where Stage 1656's unit-cost price pin must be replaced by endogenous scarcity rent.
- **It proves its own limits.** Each positive result comes with a proved failure case: where debt
  appears, where date-by-date budgets lose efficiency, where reproduction fails, where no fixed
  issuance rule works. A reviewer can see exactly where the claims stop.

**Not yet claimed.** In the integrated economy the saving share `s`, the saving fractions `κ_i`
and the incomes `m_i` used in the hours decision are given numbers. The fixed point that makes
them the outcome of households' own problems at equilibrium prices is not built (Stage 1028,
PARTIAL). Stages 1656 and 1665 are likewise PARTIAL and do not discharge that fixed point
unconditionally; Stages 1667–1784 narrow it (derived saving, ownership and income
coordinates under named identifications, generalised supergradients, clearing prices
beyond the unit-cost pin) and prove the exact boundaries where derivation stops,
with 12 residuals named in Stage 1749. Optimal saving is proved
for one representative household with bounded utility
(Stages 1020–1021); for log utility with `δ < 1` an optimal plan is not shown to exist. Growth is
at the given rate `g`, and for this technology saving cannot change it (Stage 1022). The floor
under every share is paid by the equal grant, which is a value transfer (Stage 1013); with
`λ = 1` the floor and the unique split are lost. Welfare is proved for a representative
household only. The Stage 874 equilibrium is not shown to be the reproduction path (Stage 1019).
Voters in Stage 882 look one date ahead. Nothing here is a calibration, a legal opinion or a
Shariah ruling.

## What was achieved (foundations)

- **Markets clear without interest.** People hold shares in what is produced, not loans.
  Prices are positive, every budget balances, and every market clears.
  No interest rate is used anywhere.
- **Time still has value.** It comes from people's own patience, not from a lending rate.
- **A guaranteed premium adds nothing.** Paying a fixed return on top of a share creates
  no extra value and no better incentive (Stage 350).
- **We show when debt appears, and why.** When people differ in how much risk they can bear,
  someone issues a fixed claim and someone else buys it (Stage 354).
- **The equilibrium is stable.** In the Cobb–Douglas case it is unique, and prices that start
  away from it move back to it (Stage 351).
- **Where concentration comes from.** When households differ in patience, issuing new shares in
  proportion to what people already own concentrates ownership on the most patient. A household
  shut out of new issues is diluted towards zero. Issuing part of new shares equally to everyone
  gives every household a floor (Stage 356).
- **Where ownership settles, and what it does.** Any equal part of issuance gives one long-run
  distribution with a floor under every household, reached from every start; wealth-dependent
  access can create a poverty trap. Equal ownership maximises welfare from the same output, and
  with common patience it costs no growth. Ownership shares a loss; debt concentrates it
  (Stages 357–368, 376).
- **Time value without interest.** The Ramsey return is paid in full by owning output, and money
  that pays no interest can be valued (Stages 358, 369, 377).
- **Incomplete markets.** Equilibrium exists with any number of assets, incomplete markets and
  different risk attitudes: for one period (Stage 386), for two dates (Stage 388), and with
  sequential trading on a finite event tree for every CRRA curvature (Stages 390, 574–579).
- **Payouts are exact.** Profit shares and fees are paid in a fixed order, to the last cent.
  No money is lost or created.
- **The equilibrium path is unique** at every horizon and every issuance level, for any number of
  households with any patience profile (Stages 389, 392–394, 586).
- **Every step is machine-checked.** Main has 2,124 Lean modules and 23,839 audited
  results.
  Each one uses only the three standard axioms of mathematics (`propext`, `Classical.choice`,
  `Quot.sound`).

## Why it matters

- **For Islamic finance.** For fifty years the industry has priced against LIBOR and SOFR.
  Here is a price-setting rule that borrows from neither. Scholars get an exact object to
  rule on. Product designers get a foundation to build on.
- **For an automated economy.** If machines earn more of the income, people live from what
  they own. This proves an economy of owners can clear.
- **For economics.** Arrow-Debreu general equilibrium prices dated and contingent claims, equity macroeconomics goes back to Metzler (1951) and Khan and Mirakhor (1988), and self-stable voting rules go back to Barbera and Jackson (2004). This programme joins productive-ownership financing, capital reproduction, wealth dynamics and foreseen constitutional governance inside one verified equilibrium architecture.
- **For builders.** The settlement rules come with proofs. A platform can implement them
  and know the arithmetic is right.
- **For formal methods.** To our knowledge, one of the largest machine-checked bodies of
  economic theory, released in full with its audit logs.

Anyone can rebuild every module from source with `lake build`
(see [Verify it yourself](#verify-it-yourself)). Proof sources keep their accepted bytes;
cleaned receipts and portable wrappers are listed separately in the docs.

Start with [the detailed status table](docs/PROGRAMME_STATUS.md),
[remaining gaps and claim upgrades](docs/ROADMAP.md), and
[the primary funding constitution](docs/PRIMARY_FUNDING.md).

## Flagship theorems (where to look first)

> **Note on [`GEOverlap.lean`](GEOverlap.lean):** `GEOverlap.lean` is the **Stage-1 fixed-point core and warm-up file** (Kakutani/Brouwer, Berge's maximum theorem, Gale–Nikaido–Debreu, and single-consumer / two-state warm-up checks preserved unchanged for historical seal continuity). The repository's multi-household, multi-firm, incomplete-market, dynamic, SMD, and integrated-economy theorems live in [`formal/`](formal/).

| Area (Stage) | Module & theorem(s) | Exact scope / quantifiers | Explicit limits |
|---|---|---|---|
| **Integrated ownership economy (846)** | [`formal/IntegratedOwnershipEconomy.lean`](formal/IntegratedOwnershipEconomy.lean): `OwnershipEconomy.integrated_ownership_equilibrium`, `integrated_energy_ownership_equilibrium`, `strict_monotone_clearing`, `active_economy_witness` | Finite households `I`, goods `G`, dates `D`, enterprises `J`, competing funds `F`; unbounded consumption `x i ≥ 0`, voluntary fund holdings `h i ≥ 0`, endogenous `(p, v) ∈ PFin D G J d₀`. Simultaneous equilibrium with date-by-date budgets, voluntary contributions, energy-fund value maximisation (815), fund ownership acquisition, physical claims reserves, IC evidence payouts, exact clearing under strict monotonicity, and an active 2-household CARA witness. | Preferences, technologies, evidence curves, claim baskets and objectives are supplied primitives; no general uniqueness or efficiency. |
| **Ownership vs. debt, carry-over dynamics & efficiency boundary (847)** | [`formal/DynamicIntegratedEconomy.lean`](formal/DynamicIntegratedEconomy.lean): `integrated_equilibrium_debt_comparison`, `integrated_dynamic_path`, `integrated_first_welfare`, `integrated_date_budgets_inefficient` | Any Stage 846 equilibrium; infinite horizon `t : ℕ` with arbitrary non-negative physical storage `Λ` and endogenous fund-ownership inheritance (`μ ∈ [0, 1)`). At equal expected investor payout, ownership never defaults and risk-averse operators prefer ownership while risk-averse investors prefer debt; First Welfare holds under aligned intertemporal shadow prices; `ineffEconomy` proves date-by-date budgets can fail Pareto efficiency. | No cross-period perfect foresight in `integrated_dynamic_path`; ownership does not dominate debt for risk-averse investors. |
| **Secondary ownership liquidity & efficiency boundary (852)** | [`formal/OwnershipLiquidityEfficiency.lean`](formal/OwnershipLiquidityEfficiency.lean): `liquid_ownership_equilibrium`, `liquid_ownership_pareto_efficient`, `capitalized_liquid_efficient_witness` | Stage 846 economy extended by direct non-negative secondary equity holdings `s i j ≥ 0` (no shorting, no debt). Simultaneous equilibrium with exact clearing under strict monotonicity; Pareto efficiency derived endogenously under spanning and interior equity holdings, with a capitalized witness beating autarky for both households. | Two proved failures: inalienable future income (`inalienable_income_inefficient`) and incomplete state span (`incomplete_span_inefficient`). |
| **Cross-period perfect-foresight ownership path (869)** | [`formal/PerfectForesightOwnershipPath.lean`](formal/PerfectForesightOwnershipPath.lean): `perfect_foresight_equilibrium_exists`, `perfect_foresight_storage_euler`, `perfect_foresight_equity_euler`, `backward_fundamental_equity_value`, `infinite_horizon_stationary_perfect_foresight` | Arbitrary finite households/enterprises/goods and finite horizon; unbounded multi-period equilibrium with zero debt and zero forward sales, storage and ownership inheritance valued at actual future prices; stationary infinite-horizon price `v* = (β μ / (1 − β μ)) D` optimal among all non-negative paths. | No general perfect-foresight uniqueness; infinite-horizon result is the stated stationary log case. |
| **CES gross-substitutes boundary (870)** | [`formal/CESGrossSubstitutesBoundary.lean`](formal/CESGrossSubstitutesBoundary.lean): `cesDemand_optimal`, `cesExcess_grossSub_of_ge_one`, `ces_unique_equilibrium_on_PFin`, `ces_below_one_fails_grossSub`, `ces_below_one_three_equilibria` | Heterogeneous CES households with every `σ_i ≥ 1`: homogeneity, Walras and strict gross substitutes derived from maximisation; exact global uniqueness on `PFin`. | `σ < 1` fails for every `σ ∈ (0, 1)`; `σ = 1/3` has three distinct normalised equilibria. |
| **Produced capital, zero outside endowments and reproduction (872–877)** | [`formal/ClosedProducedPath.lean`](formal/ClosedProducedPath.lean), [`formal/SelfReproduction.lean`](formal/SelfReproduction.lean), [`formal/ReproducibleFundedEconomy.lean`](formal/ReproducibleFundedEconomy.lean): `closed_equilibrium_exists`, `reproduction_path`, `no_reproduction`, `joined_economy` | Finite households, enterprises, goods and horizon; goods made from goods by a non-negative input-output matrix `A`; outside endowments may be zero at every date given survival (some enterprise can produce every good at every date); a pass-through fund in every date budget; productive `A` (Hawkins–Simon) gives a stationary reproduction path from one initial stock, with ownership prices carrying a residual return. | The finite-horizon equilibrium path is not proved to converge to the reproduction path; the reproduction path is an infinite-horizon stationary equilibrium (878) and can grow at a positive rate (879); enterprise capacity `Y` is a primitive. |
| **Multi-household, multi-firm Arrow–Debreu & sequential GE without debt (261, 839–840)** | [`formal/ArrowDebreuGeneral.lean`](formal/ArrowDebreuGeneral.lean), [`formal/DynamicEconomy.lean`](formal/DynamicEconomy.lean), [`formal/SequentialEconomy.lean`](formal/SequentialEconomy.lean): `ArrowDebreu.Economy.efficient_equilibrium`, `DynamicEconomy.general_dynamic`, `SequentialEconomy.SeqEconomy.sequential_equilibrium` | Arbitrary finite `I, J, D, G`; compact convex production sets `Y j` (`0 ∈ Y j`); continuous semistrictly quasi-concave utilities. Proves Pareto-efficient dated/event-tree equilibrium with non-negative dividends (839) and date-by-date sequential equilibrium with funded capital calls and owner solvency (840). | Finite goods and dates; weak clearing (`≤`, exact on positive-price goods); date-by-date equilibrium need not be efficient. |
| **Uncapped heterogeneous CRRA overlapping-payoff markets (189)** | [`formal/CRRAOwnershipLimit.lean`](formal/CRRAOwnershipLimit.lean): `OwnershipLimit.nonnegative_initial_ownership_equilibrium` | Arbitrary finite households `H`, assets `J`, states `S`, heterogeneous curvatures `γ_i > 0`, nonnegative initial shares `a0 i j ≥ 0` (including initially assetless households), full column-rank payoffs. Proves exact clearing (`=`), binding budgets, strictly positive prices, and global optimality with no portfolio caps or share floors. | Positive current endowments and background incomes; payoffs supplied; multiplicity proved possible in Stage 191 (`OverlapMultipleEquilibria`). |
| **Sequential incomplete-market GEI on event trees for all `γ_i > 0` (390, 574–579)** | [`formal/LowRiskEquilibrium.lean`](formal/LowRiskEquilibrium.lean): `LowRiskEquilibrium.crra_equilibrium_exists` | Arbitrary finite households `I` with any `γ_i > 0` (`< 1`, `= 1`, `> 1`), arbitrary finite event tree `Nd`, arbitrary finite assets `J` with nonnegative dividends and node-wise non-redundant trade mask. Proves strictly positive traded prices, exact asset and goods clearing (`=`), positive consumption at every node, and global optimality over all masked plans. | Nonnegative dividends, positive node endowments, CRRA preferences. |
| **Arbitrary-horizon equilibrium path uniqueness (586)** | [`formal/GapBAllN.lean`](formal/GapBAllN.lean): `GapBAllN.unique_all_N` | Arbitrary horizon `N ≥ 1`, arbitrary finite household classes `m` with arbitrary patience profiles `B j > 0`, curvature `p > 1`, and every issuance level `e ∈ [0, ē]`. Global uniqueness of positive equilibrium paths via a Z-matrix kernel proof. | Stated CRRA/issuance path class. |
| **Continuous SMD: strict quasi-concave existence vs. concave impossibility (647–648, 763, 849)** | [`formal/StrictRevealed.lean`](formal/StrictRevealed.lean), [`formal/ConcaveRevealed.lean`](formal/ConcaveRevealed.lean), [`formal/ConcaveSMDImpossibility.lean`](formal/ConcaveSMDImpossibility.lean): `StrictRevealed.rational_strict`, `ConcaveRevealed.decomposition`, `ConcaveSMDImpossibility.non_lipschitz_no_concave_decomp` | Finite goods `S` on price cap interior `Pε`; arbitrary finite consumer count `K` in the impossibility (`Fin 2`). Exact finite concave rationalisation for Lipschitz demand (763), strictly monotone strictly quasi-concave rationalisation for continuous demand (647–648), and unconditional impossibility of exact finite concave rationalisation for continuous non-Lipschitz demand (849). | Price cap interior `Pε`; impossibility witnessed on `Fin 2` (covers both `Set.univ` and `ℝ_+²`). |
| **Stochastic control, ergodic recurrence & uniqueness boundaries (636, 850–851)** | [`formal/KnifeAtkinson.lean`](formal/KnifeAtkinson.lean), [`formal/LogShockUnboundedR.lean`](formal/LogShockUnboundedR.lean), [`formal/UniquenessBoundaries.lean`](formal/UniquenessBoundaries.lean): `KnifeAtkinson.path_dichotomy`, `LogShockUnboundedR.optimal_stationary_policy_unbounded_R`, `UniquenessBoundaries.multi_state_bound_sharp`, `UniquenessBoundaries.logplus_overlap_unique` | Any stationary ergodic integrable process (636); every finite shock bound `R ≥ 1` and `0 < β < 1` (850); every `γ > 0, k > 1` (sharp multi-state slope bound) and every finite `LogPlusOverlap` economy with `RRA ≤ 1` (851). | `LogShock` excludes ill-posed `(1 − κ) W ≥ 2` (Stage 762); `LogPlusOverlap` uniqueness does not cover `RRA > 1`. |
| **Exact integer settlement & voluntary formation (213, 226)** | [`formal/PrimaryCRRAFormation.lean`](formal/PrimaryCRRAFormation.lean), [`formal/ConnectedPayoutPrice.lean`](formal/ConnectedPayoutPrice.lean): `PrimaryCRRAFormation.voluntary_formation_exists`, `IntegerPayouts.complete_certificate` | Arbitrary finite CRRA buyers (`γ_i > 0`) and exact integer minor-unit payouts after basis-point fees: fee plus owners conserved exactly, zero ownership pays zero, error `< 1` minor unit. | Declared ordered cumulative-quota rule; SQLite runtime persistence is tested, not kernel-proved. |

**Where the mechanism fits in the real world: [technical-fit memos](docs/TECHNICAL_FIT_2026-11-06.md)** (69 memos, §Z failure matrix) and its companion synthesis, **[bigger picture](docs/BIGGER_PICTURE_2026-11-06.md)** (one maths for the last 50 and the next 50).

Reading it in two layers: this page + §Z is the aha (deployable in 2 minutes: two questions, two answers, five rows of what doesn't follow); the 69 memos below it are the evidence layer (load on demand, not "Appendix" burial). Read them to see the failure modes, not the success stories.

# One maths for the last 50 and the next 50.

## Solved the 50-year-old Islamic finance maths problem, and the maths problem we will face in the next 50 years

As automation lets capital produce more of the output and labor less of it, the economic question shifts from "what is my wage?" to "what do I own?" Economists have seen this coming (the problem is often posed as whoever owns the machines ends up owning the output). But the ownership answer has always carried an unproven hole. No one had shown that an economy in which people are sustained by ownership of production instead of wages can actually clear (positive prices, budgets that balance, markets that settle) and do so with no interest-rate benchmark anchoring it.

That coherence result is the piece that was missing, and it is what this work supplies, machine-checked: for a defined economy built on state-contingent ownership claims, a competitive equilibrium exists, with binding budgets, exact clearing, and no risk-free lending rate. It does not forecast automation or claim any policy is just or achievable. It proves that the economy such a world would require is mathematically coherent rather than wishful. Interest-free finance is one instance; the result is secular and general.

**What the results reveal, in plain language: [What the maths shows](docs/WHAT_THE_MATHS_SHOWS.md).**

**What is new, and what lies outside mathematics: see [What this contribution is](#what-this-contribution-is), [Relationship to earlier economics](#relationship-to-earlier-economics) and [Scope and research frontier](#scope-and-research-frontier).**

## Why this matters: the missing piece

As automation does this: capital produces more of the output. Labor produces less.

The question changes.
Not "what is my wage?"
"What do I own?"

Economists have seen this coming.
The problem is often posed as *whoever owns the machines ends up owning the output*.

But one hole stayed open.
No one had shown that an economy sustained by **ownership of production instead of wages** can actually clear.

Positive prices. Budgets that balance. Markets that settle.
And do it with **no interest-rate benchmark** anchoring it.

That coherence result is the piece that was missing.
And it is what this work supplies, **machine-checked**.

Take a defined economy built on state-contingent ownership claims.
A competitive equilibrium exists.
Budgets bind. Clearing is exact. No risk-free lending rate is used.

It does not forecast automation.
It does not claim any policy is just or achievable.

It proves that the economy a wage-free world would require is mathematically coherent, rather than wishful.

Interest-free finance is one instance. The result is secular and general.

## Latest connected results

- **Actual heterogeneous overlapping-payoff markets:** existence with global household optimization.
  Positive prices. Binding budgets. Exact clearing.
  Initially assetless households are included in the stated finite CRRA class.
- **Multiplicity and conditional uniqueness:** an actual economy supports two distinct equilibria.
  Around a supported no-net-trade reference, a separate theorem establishes unique actual equilibria.
  One-sided boundary responses hold for sufficiently small admissible joint primitive changes.
- **Ownership certificates and funded protection:** specified denomination. Backing. Exhaustion. Cash-allocation identities.
  Those identities are connected to valuation.
- **Compute and due-date cash:** supplied bottleneck production and funded operating plans produce payoff data.
  The exact cash buffer characterizes payment affordability across supplied state paths.
- **Primary escrow (Stage 209):** 32 audited endpoints.
  Consented settled subscription posting. Budgeted close. Attested release. Ownership activation.
  Cancellation. Affordable non-repeatable refunds. Named dispute scopes.
  Released cash meets the imported operating-buffer condition.
- **Actual voluntary formation (Stages 211–214):** one defined single-new-issue class.
  Funded formation exists iff actual household demand at the construction floor covers supply.
  Floor = construction + buffer + outside option.
  Independent positive future incomes are admitted.
  Arbitrary positive CRRA curvatures are admitted.
  Actual natural-lot choices connect to the reached escrow release.
- **Exact executable funding (Stages 215–218):** integer money refines the real-valued rules.
  The proved dispatcher handles refusals. The versioned protocol handles retries, conflicts and stale versions.
- **Persistence (Stage 219):** complete journal and result encoding are proved. Same-core correspondence holds. Conditional replay recovery holds.
  The local SQLite adapter passes 150 exact comparisons, eight competing-writer schedules, six process-exit cases, 13 corruption rejections.
  SQLite itself is not proved.
- **Connected demonstration (Stage 220):** two households. Unique actual choices.
  Cost-covering formation. Five executable funding requests. Complete recovered state.
  The same final record is obtained in SQLite, including reopening and cached retries.
  This is a risky two-state synthetic enterprise. Not observed fundraising. Not a guaranteed-return investment.
- **Financeability frontier (Stage 222):** hold primitives, payoffs and issue size fixed.
  A formed price gives an exact ceiling on construction, reserve and supplier outside option.
  Formation and dated affordability hold together exactly when the required buffer fits below that ceiling.
  See the [safe reserve window](docs/FINANCEABILITY_FRONTIER.md).
- **Strict participation, stress and exact reserves (Stage 224):**
  Strict issuer participation holds iff actual demand at the funding floor strictly exceeds supply.
  Positive subscribers gain strictly over zero investment.
  Cashflow-loss bounds give funded reserve-stress certificates.
  The integer calculator returns the minimum reserve. It also returns the earliest negative cash prefix.
  Transport passes 566 exact comparisons. Seven malformed inputs are rejected.
  See [the connected guarantees and limits](docs/STRICT_PARTICIPATION_AND_RESERVES.md).
- **Integer payouts, fees and certified price bounds (Stage 226):**
  A declared ordered cumulative-quota rule distributes integer cash after a basis-point fee.
  Fee plus owners is conserved exactly.
  Zero ownership pays zero. Error is below one minor unit per payment.
  This is the declared rule, not the older largest-remainder allocator.
  Household-score certificates enclose the actual formed price.
  Log-utility example: interval `[1.99, 2.01]`. Midpoint error at most `1/100`.
  Strictly inactive households are certified too, without inserting the known price.
  This is a conditional certificate. Not a general numerical solver.
  Transport passes 508 exact comparisons. Eleven malformed inputs rejected. No new database run.
  See [payouts and price certificates](docs/PAYOUTS_AND_PRICE_CERTIFICATES.md).
- **Production, welfare and general-equilibrium frontier (Stages 228–249):**
  Four groups, each closed separately.
  **Production.** Endogenous profit-maximizing production.
  Profit income sits inside household budgets.
  Multi-issue interacting formation.
  Decreasing returns and a money object.
  **Welfare.** First welfare theorem; second welfare only as a nonzero separating price, no sign, no decentralisation.
  A separating-hyperplane score and its wrapper from preferences.
  Core, uniqueness, money premium.
  **Demand.** Both SMD directions. Multi-household equilibrium in a consumption box (optimality inside the cap, clearing ≤, prices may be zero).
  Nash bargaining. Expenditure minimization.
  **Engines.** Set-valued Gale–Nikaido–Debreu. General Berge maximum theorem.
  Price extraction / separating price. Production-economy structure.
  Continuous firm supply over a production set.
  Equilibrium data rationalised by strictly quasi-concave utilities (Stages 606, 637, 647, 648) and
  sequential incomplete-market equilibrium for every curvature (Stages 574–579) are proved in v2.8;
  the version with concave utilities remains open. See
  [the frontier note](docs/GE_FRONTIER_2026-11-06.md) and Stages 250–762 below.

The economic and pure executable core is **proved**; the database adapter is
**tested under explicit storage/runtime assumptions**. Truthful physical evidence,
authentication, real custody, legal title and demonstrated social outcomes are
not supplied by these results. See the [connected example](docs/CONNECTED_DEMO.md),
[implementation contract](runtime/README.md) and [roadmap](docs/ROADMAP.md).

## Stages 1120–1146 (historical tranche summary; released)

27 modules (183 audited declarations) in 27 stages, on top of v2.30. Labels are the stage
notes' own: 12 PROVED (1128–1131, 1136, 1138–1144) and 15 PARTIAL (1120–1127,
1132–1135, 1137, 1145, 1146). Per-stage statements, labels and limits are in
[`docs/stages/`](docs/stages/) (`1120_*.md` to `1146_*.md`). Stages 1147–1290
(1 PROVED, 143 PARTIAL by the same first-label count) are documented per-stage in
[`docs/stages/`](docs/stages/) (`1147_*.md` to `1290_*.md`). These stages, and Stages
1291–1666 after them, are integrated and published in release v2.33 (1,500 modules,
13,909 audited declarations, Stages up to 1666); this section is retained as the
historical summary of the 1120–1146 tranche, and its figures are that tranche's,
not the current totals.

- **Closing v2.30 gaps (1120–1124, PARTIAL).** Network return and wage set by owners and a
  numeraire (1120); settlement equal to the investment it funds in the cases stated (1121);
  owners' choice pinning the saving weights (1122); owners' saving under shocks with partial
  depreciation (1123); workers' saving along any path of wages and returns (1124).
- **Compute ownership, first pass (1125–1127, PARTIAL).** Owners choose compute hardware
  (1125); compute cash flow, ownership claims and the settlement unit kept as separate
  objects (1126); governance setting the issuance rule inside the economy (1127).
- **Households choose saving (1128–1131, PROVED).** When consuming the wage is optimal under
  no borrowing (1128); workers' saving becomes capital (1129); owners and workers saving in
  one production economy (1130); the stationary ownership equilibrium with chosen saving
  (1131). Stage 1131 also carries a NEGATIVE part: the stationary equilibrium does not
  determine the ownership split.
- **Shocks and the compute industry (1132–1137).** The owner and worker economy under
  productivity shocks (1132, PARTIAL); compute price set by demand, energy supply chosen by
  producers, and grid, cooling and network bottleneck rents (1133–1135, PARTIAL); hardware,
  energy, cooling and network chosen together (1136, PROVED); one competitive compute
  industry (1137, PARTIAL).
- **Finance, evidence and distribution (1138–1144, PROVED).** Hardware obsolescence, resale
  and reserves (1138); an upkeep bridge to the OWRV library, linked as a pinned dependency
  and used only through its proved theorems (1139); when a compute project can be financed
  (1140) and reserves over its whole life (1141); compute jobs as ESC events, states and
  rights (1142); adversarial compute evidence (1143); who owns the compute firm and what
  reaches them (1144).
- **Compute capstone of that tranche (1145–1146, PARTIAL).** Governing the compute firm (1145) and a
  one-period computational ownership equilibrium (1146: log utility, full depreciation).
  Not claimed: dates linked by compute capital, partial depreciation or CRRA in the
  capstone, or any number about a real economy. Later stages, through Stage 1666 in
  v2.33, follow this tranche; see [`docs/ROADMAP.md`](docs/ROADMAP.md) and the stage
  notes.

## Earlier release: Stages 1040–1119 (v2.30)

77 modules (465 audited declarations) in 77 stages; Stages 1095, 1096 and 1098 are data and simulation
work, outside Lean. One earlier module changed: `ArrowDebreuGeneral` now imports `MaximumTheorem`
instead of holding a copy, with a byte-identical axiom log. The new modules build with 0 errors and 0
warnings and use only the three standard axioms; their axiom logs are in `evidence/axioms/`. Labels:
63 PROVED, 13 PARTIAL, one atlas. Per-stage statements, labels and limits are in
[`docs/stages/`](docs/stages/) (`1040_*.md` to `1119_*.md`); release notes:
[`docs/RELEASE_NOTES_2026-12-13_v2.30.md`](docs/RELEASE_NOTES_2026-12-13_v2.30.md).

- **Uncertainty (1040–1049, 1108, 1110, 1118).** Markov shocks to productivity and depreciation, log
  saving under uncertainty, beliefs, incomplete and contingent markets. Every finite Markov kernel has a
  stationary law (1110). With production, full depreciation and log utility, saving `αβ` of output is
  optimal against every plan that meets transversality (1118). Existence with many households and
  production under uncertainty, and `δ < 1`, stay open (1046, 1108, PARTIAL).
- **Evidence and trust (1050–1059).** Error rates, deterrence exactly when `G ≤ aF`, proper scoring,
  audit budgets, unravelling of withheld evidence, correlated attesters, appeals and reputation. One
  equilibrium for evidence quality and financing is PARTIAL (1059).
- **Event-State-Contract finance (1060–1069).** Events, admission by an authorised quorum in time,
  recognition, rights, contracts, claims and waterfalls, disputes and finality. Every payment traces
  back to a formed contract, a recorded event admitted on evidence, consent and a final unreversed
  event (1069). Recognition is not truth: a dishonest quorum can make a false event paid.
- **Productive networks (1070–1079).** Leontief networks with unique gross output, chains,
  bottlenecks, replacement, sector investment, cross-ownership values, factor allocation and
  resilience. The return `π` and the wage `w` are given (1079, PARTIAL).
- **Governance (1080–1089).** Control and cash-flow rights, voting quotas, Nash bargaining,
  concentration, caps against unilateral control, inheritance, levies and payout floors, joined by
  conjunction only (1089, PARTIAL).
- **Verification tools (1090–1099).** Certified output bounds, a posteriori error bounds, interval
  parameters and robustness; no single best constitution (1094, NEGATIVE); refinement to executable
  code for two functions (1097); an atlas of 22 NEGATIVE boundaries (1099). Stages 1095, 1096 and 1098
  are data and simulation work and are not in Lean.
- **ESC finance in the productive economy (1100–1105).** Under the honesty bound every paid event
  happened, claims keep their totals, settlement buys ownership units, investment funds capacity, and
  no interest is paid. The settled amount is assumed equal to the investment (1105, PARTIAL).
- **Household choice (1106–1107, 1109, 1116–1117, 1119).** Saving `s = s*` and dividends inside the
  hours decision at the stationary state (1106, 1107). The stationary equilibrium is the reproduction
  path at `s*` (1109, PARTIAL). A log owner's rule is optimal for any path of returns (1116). Along the
  transition owners save `s_t = αβ - (1-β)(1-δ)K_t/Y_t`, so with `δ < 1` a constant share is not their
  choice off the stationary state (1117, PARTIAL, with a NEGATIVE part). With any concave utility the
  optimum and the market equilibrium coincide whenever Euler supergradients and transversality hold
  (1119, PARTIAL).
- **CRRA households (1111–1115).** Precautionary saving at every CRRA level; the ownership tree has a
  unique price-dividend ratio, and holding it is optimal for every `γ ≠ 1` (1114); demand moves
  continuously with state prices; the retention vote works inside the infinite loop.
- Not claimed: one dynamic equilibrium joining ESC claims, production, household choice and
  governance; the settled amount derived from market clearing (1105); the holdings `κ_i`, which the
  Euler equality leaves undetermined; network prices from households' choices (1079); optimal saving
  under shocks with `δ < 1`; Euler supergradients for the Class B optimum (1119).

## Previous release: Stages 984–1039 (v2.29)

58 modules (934 audited declarations) in 56 stages; Stages 1020 and 1021 each have a supplement module.
No earlier module changed. The new modules build with 0 errors and 0 warnings and use only the three standard
axioms; their axiom logs are in `evidence/axioms/`. Per-stage statements, labels and limits are in [`docs/stages/`](docs/stages/)
(`984_*.md` to `1039_*.md`); release notes:
[`docs/RELEASE_NOTES_2026-12-12_v2.29.md`](docs/RELEASE_NOTES_2026-12-12_v2.29.md).

- **Many savers converge (984–994).** The share map keeps total ownership one. With new issuance and
  an equal part (`γ > 0`, `λ < 1`) the path reaches the unique stationary split from every start, at
  a geometric rate set by the issuance mix and by how unequal saving is (988, 990). Without them
  more than one split rests (989). With changing saving fractions, paths forget their start (991).
- **Ramsey with depreciation (995–1002).** Finite-horizon optima exist, are unique and meet the Euler
  equation; an infinite optimum exists for bounded utility. Monotone policies converge from either
  side, and the only interior limit is `K*_δ` (999, PARTIAL). The optimum decentralises through
  ownership, wages and the rent for one household (1002).
- **Labour at every date (1003–1009).** Hours for every household type, aggregate supply, factor
  prices and one clearing labour level for given capital. With a constant saving share, capital and
  labour converge to the joint stationary state of Stages 974–978 exactly when `s = s*` (1009, PARTIAL).
- **The integrated economy (1010–1017).** Households, an enterprise and issuance at the unit price in
  one state. Financing with `λ = 1` is transfer-free; the equal grant is a transfer (1013). The
  equilibrium exists, is unique and converges globally for the stated economy (1014–1016).
- **Finite to infinite horizon (1018–1023).** Output is derived from technology and labour (1018).
  Horizon-`T` equilibria converge to the infinite-horizon equilibrium (1020). Balanced growth at the
  exogenous rate `g`; endogenous growth fails for this technology (1022). The supplements
  `HorizonOptimal` and `InfiniteOptimal` adapt parts of LeanEconomics (Apache 2.0), credited in
  those files.
- **One end-to-end theorem (1024–1028).** `EndToEnd.productive_ownership` joins ten components for a
  valid economy with `λ < 1` (PARTIAL: saving share, fractions and incomes are given). Core scope is
  frozen at Stage 1028.
- **Extensions (1029–1039).** Repeated contributions, secondary trading, strategic issuance,
  interest-free funding against ownership finance, reserves with exit, CRRA saving, Stone-Geary
  complements, forward valuation, fiat money (NEGATIVE without a friction), non-stationary
  equilibria, and the boundary atlas B01–B52 (1039).
- Not claimed: saving, fractions or incomes derived from households' problems at equilibrium
  prices; optimal saving with log utility when `δ < 1`; dividend income in the hours decision;
  endogenous growth; welfare rankings of the many-household equilibrium.

## Previous release: Stages 963–983 (v2.28)

21 modules (83 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`963_*.md` to `983_*.md`); release
notes: [`docs/RELEASE_NOTES_2026-12-11_v2.28.md`](docs/RELEASE_NOTES_2026-12-11_v2.28.md).

- **Two savers converge.** The two-saver share map is increasing and keeps shares in `[0, 1]`, and
  the path reaches the unique split from any start (963, 964).
- **Many savers settle uniquely.** With any number of savers at fixed saving fractions, the
  stationary split exists and is unique, orders shares by saving fraction, keeps everyone above
  the issuance floor and below a ceiling strictly under 1, and does not move under a common saving
  shock (967–973).
- **Labour solved jointly.** Total labour with the holder's feedback is pinned down interior or
  corner (965, 974); at the stationary state labour, wages and capital are solved together,
  output accounts exactly, the holder works exactly under a deep-parameter threshold, and the
  joint state is unique (966, 975–978).
- **Ramsey with depreciation.** Euler plus transversality is enough for optimality, the patient
  stock is optimal from its own start and lies below the golden-rule stock, and consumption moves
  toward or away from it exactly on the stated sides (979–983).
- Not claimed: convergence of the many-saver path from any start for more than two savers, or
  rates; the optimal path from arbitrary starts when `δ < 1`; the transition with chosen labour.

## Earlier release: Stages 943–962 (v2.27)

20 modules (77 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`943_*.md` to `962_*.md`); release
notes: [`docs/RELEASE_NOTES_2026-12-11_v2.27.md`](docs/RELEASE_NOTES_2026-12-11_v2.27.md).

- **The transition, holding by holding.** Resources balance at every date from any holdings (943).
  With full depreciation the optimal path invests the share `αβ` of output, meets Euler and
  transversality, beats every feasible alternative and converges from any start (945–948, 959);
  decentralised with wages it is the holder saving `β` of capital income (949), though workers may
  want to save off the stationary state (950).
- **Partial depreciation.** A fixed saving share converges to its rest stock from any start (951,
  952); saving the capital share `α` maximises rest consumption (960).
- **Labour is chosen.** Households pick hours against leisure, with a corner at zero and an income
  effect (953, 954); wage-only households work the same hours at any wage, so earlier given labour
  weights are derived (957), and the capital holder works less, or not at all if the wage is low
  (958). The closed loop also holds with unequal given labour (944).
- **Which tie split is reached.** With unequal saving fractions and purely pro-rata issuance the
  most frugal saver takes everything (955, 956). With an equal part of issuance, two savers have a
  steady split, it is unique, and the more frugal holds at least half but not everything (961, 962).
- Not claimed: the optimal path with partial depreciation; convergence to the two-saver split from
  any start, or with more than two savers; the joint fixed point where the holder's hours feed
  back into output and wages.

## Earlier release: Stages 919–942 (v2.26)

24 modules (84 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`919_*.md` to `942_*.md`); release
notes: [`docs/RELEASE_NOTES_2026-12-11_v2.26.md`](docs/RELEASE_NOTES_2026-12-11_v2.26.md).

- **Grants are wages.** Output pays capital its marginal product and labour the rest; with every
  grant equal to the wage share the no-borrowing stationary state holds and resources clear (921),
  also with unequal labour (925).
- **Depreciation.** With wear `δ` the capital stock is unique and falls as `δ` rises; consumption
  is output less replacement (922, 923). The proofs need `δ ≥ 0`; the economic reading is `δ ≤ 1`.
- **The loop closes at the stationary state.** Production, wages as grants, optimal saving, the
  ownership path and reinvestment that rebuilds the stock exactly, in one statement (927).
- **Who holds capital, and ties.** In a stationary state only the most patient hold capital (924).
  Under a tie any split is stationary and resting ownership is a continuum (919, 930). When tied
  savers save the same fraction, their shares converge to equal from any start; with purely
  pro-rata issuance the starting split lasts forever (939–942).
- **Shares, levers and comparisons.** The holder consumes `α + (1 - α)/n` of output (928); labour-
  weighted issuance makes ownership track wage income (929, 934); how `λ` and `γ` move the floor
  (933); a more patient holder or better technology raises wages (932, 935); the capital-output
  ratio, no over-accumulation and the saving rate (936–938); longer spend-down plans (920, 926).
- Not claimed: convergence from arbitrary wealth in general; tied savers saving unequal fractions;
  unequal patience with three or more households (unconstrained); labour supply chosen by households.

## Earlier release: Stages 907–918 (v2.25)

12 modules (63 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`907_*.md` to `918_*.md`); release
notes: [`docs/RELEASE_NOTES_2026-12-11_v2.25.md`](docs/RELEASE_NOTES_2026-12-11_v2.25.md).

- **Saving with no borrowing.** The limit `a_t ≥ 0` is imposed and saving is derived. An Euler
  test proves optimality (907). Households consume their grant when grants grow fast enough
  (907, 913), and spend down extra wealth by an explicit plan (915).
- **Who holds capital.** In the stationary state the most patient household holds all capital and
  the others consume their grants, every plan optimal (908). The return comes from production
  with a unique capital stock (916, 917).
- **Ownership from those choices.** The share path they produce is constant from date 1: the saver
  above the floor, every other household exactly on it (909, 910). The borrowing limit strictly
  lowers non-savers' shares compared with the unconstrained path (918).
- **The unconstrained resting point is unique** for any number of households and any patience,
  in closed form. Shares are equal at rest exactly when patience is equal (911, 912).
- Not claimed: convergence with unequal patience and three or more households; under no borrowing,
  ties at top patience, several savers and longer spend-down plans; grants as wages.

## Earlier release: Stages 883–906 (v2.24)

24 modules (174 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`883_*.md` to `906_*.md`); release
notes: [`docs/RELEASE_NOTES_2026-12-11_v2.24.md`](docs/RELEASE_NOTES_2026-12-11_v2.24.md).

- **The joint path is solved (unconstrained saving step).** Saving and issuance on one path, grants counted as wealth (885): with
  two households there is exactly one resting share and every path reaches it (888), at a bounded
  geometric rate (892); with equal patience any number of households reaches equal shares
  geometrically (893).
- **Looking ahead changes no vote.** Forward-looking voters still pick constant plans (883), and
  voting strategically today to steer later votes gains nothing, per head or share-weighted
  (890–891).
- **Issuance has a price.** The sold part clears at a unique price (884); price-taking bidders pick
  exactly the no-arbitrage price (887). Short of cash, the price falls below it and the shortfall is
  an exact zero-sum transfer, linear in cash (894–899), closed exactly by interest-free credit
  (900).
- **The grant is the difference.** With no equal grant a less patient share tends to zero (903);
  with any equal grant every household stays above a fixed positive floor forever (904).
- **Rules may change every date.** Under equal patience they still converge to equal shares with
  saving included (898, 905), and no sequence of rules can reorder households by patience and
  wealth (906). Finite-horizon gaps vanish at stationary prices (886, 889, 902).
- Not claimed: uniqueness or convergence with unequal patience for three or more households;
  convergence under changing rules with unequal patience; a finite-horizon clearing price sequence.

## Earlier release: Stage 882 (v2.23)

1 module (13 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Statements and limits: [`docs/stages/882_VotedOwnership.md`](docs/stages/882_VotedOwnership.md); release
notes: [`docs/RELEASE_NOTES_2026-12-11_v2.23.md`](docs/RELEASE_NOTES_2026-12-11_v2.23.md).

- **Shares are a distribution.** The number of households is the size of the household type, and
  issuance keeps shares non-negative and summing to one.
- **Saving comes from patience.** The log saver's optimal rule saves the fraction `β` of wealth, so
  saving rates are derived, not assumed. With optimal saving and pro rata compounding, every less
  patient household's share tends to zero. An equal part in issuance puts a floor under every share.
- **A vote on the rule.** Households below the equal share vote for more mixing and those above vote
  for pro rata. So the most mixed rule or pure pro rata wins every pairwise vote, by weight below
  versus above the mean. No household ever crosses the mean, so the voted rule never changes. With
  shares `(3/5, 1/5, 1/5)`, one vote per household mixes; votes weighted by shares freeze the
  distribution forever.
- So a self-interested vote never reproduces the switch of Stage 881: it always picks a fixed rule.
- Not claimed: voters look one date ahead; patience and the return are given; the joint path with
  optimal saving and issuance at every date is not solved.

## Earlier release: Stages 878–881 (v2.22)

4 modules (21 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`878_*.md` to `881_*.md`); release
notes: [`docs/RELEASE_NOTES_2026-12-11_v2.22.md`](docs/RELEASE_NOTES_2026-12-11_v2.22.md).

- **The stationary equilibrium is the reproduction path (878).** Households with log utility over a
  basket, fixed labour and ownership shares live over an infinite horizon. With `β (1 + π) = 1`, the
  reproduction path of Stage 876 is an equilibrium. Labour, goods and ownership clear at every date.
  Each household's stationary plan beats every feasible debt-free path. The only asset is ownership of
  the capital advanced, paid as a residual return.
- **Balanced growth (879).** A productive technology can grow at some positive rate forever, with
  positive stock and consumption of every good at every date. The exact failure boundary is proved.
- **A growing equilibrium with a fund that owns enterprises (880).** Labour grows at rate `γ`. With
  `β (1 + π) = 1 + γ`, an equilibrium grows at that rate forever. A fund owns a fixed share of the
  capital, carries that stake from date to date as a reserve, and pays out the rest of its return by
  evidence shares. Markets clear and the fund's reserve balances at every date. Every household's
  growing plan beats every feasible debt-free path.
- **Issuance rules that respond to the distribution (881).** A rule that issues pro rata when shares
  are near equal, and mixes in an equal part otherwise, settles: from some date on every share is
  within the band and issuance is pro rata. No fixed rule does both. The concentration index alone is
  not an exact macro state when patience differs across households.
- Not claimed: convergence of the finite-horizon equilibrium of 874 to these paths; the largest growth
  rate; a modelled vote over the issuance rule (now Stage 882). Tastes are one basket; labour growth is given.

## Earlier release: Stages 872–877 (v2.21)

6 modules (28 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Stage 871 is not used. Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`872_*.md` to
`877_*.md`); release notes: [`docs/RELEASE_NOTES_2026-12-10_v2.21.md`](docs/RELEASE_NOTES_2026-12-10_v2.21.md).

These stages build an ownership economy in which goods are made from goods and the technology can
reproduce its own inputs. There is no loan, bond or forward contract anywhere.

- **Produced capital (872).** Stage 869's one-good storage is replaced by a general non-negative
  input-output matrix `A`. A perfect-foresight equilibrium exists, and Stage 869 is the case `A = diag γ`.
- **A fund in every budget (873).** A pass-through fund collects the share `τ i` of each household's
  date wealth and pays the pool out by evidence shares `σ i`. It balances at every date, and an
  equilibrium exists with the fund in every date budget.
- **Zero outside endowments (874).** Outside endowments may be zero at every date and for every good.
  The condition used is survival: at every date some enterprise can produce a strictly positive amount
  of every good. The proof takes the limit of economies with `1/(n+1)` added to every endowment.
- **Productive technology (875).** `A` is productive exactly when `1 - A` has a non-negative inverse.
  Then non-negative quantities and prices are unique. The statement follows arXiv:2412.13564; the
  proofs are independent (see [`NOTICE.md`](NOTICE.md)).
- **Reproduction (876).** With a productive `A`, one initial stock reproduces itself forever: each
  date's output covers next date's inputs and consumption. Ownership prices carry a residual return
  `π`, not a contracted payment. If no productive bundle exists, reproduction fails, and the exact
  boundary is proved.
- **The join (877).** Stages 873 to 876 are stated together for one technology `A`.
- Not claimed: that the equilibrium path of 874 is the reproduction path of 876; any infinite-horizon
  result for this economy; reserves carried across dates by the fund. Enterprise capacity `Y` remains
  a primitive, so the economy does not start from nothing.

## Earlier release: Stages 858–870 (v2.20)

13 modules (91 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Stages 858–866 are Lean 4.35 ports of Apache-2.0 `PaperLib` engines (The PaperLib contributors; see
[`NOTICE.md`](NOTICE.md)), each extended with original ownership-equilibrium bridge theorems. Per-stage
statements and limits are in [`docs/stages/`](docs/stages/) (`858_*.md` to `870_*.md`); release notes:
[`docs/RELEASE_NOTES_2026-12-08_v2.20.md`](docs/RELEASE_NOTES_2026-12-08_v2.20.md).

- **Certified computation and convergence engines (858–859).** Bounds that certify a zero of a given map, with its
  error and local uniqueness (`certified_equilibrium_ball_of_radiiPoly`). It is a price equilibrium when the map is
  an excess demand. A continuous monotone map of a box into itself with one fixed point leads there from every start
  (`existsUnique_fixedPt_and_tendsto_of_monotoneOn_Icc`). That there is only one is assumed. Stage 859 also has
  Boyd–Wong contractions.
- **Fund competition and undiscounted reserve control (860–861).** Topkis monotonicity, extremal Nash
  equilibria and exact potential games for competing funds, with simultaneous/alternating best-response
  convergence; and span-semigroup average-reward control extending Stage 850 to `β = 1` under a
  one-step minorization condition, with a non-minorized oscillation counterexample.
- **Risk order, cooperative core, mechanisms, fair allocation, liquidity and consensus (862–866).**
  Rothschild–Stiglitz convex order for all concave utilities and the log-optimal Kelly equity-only
  portfolio (862); nonempty Core and Shapley allocations for cooperative ownership funds (863);
  dominant-strategy VCG project funding and stable investor–enterprise matching (864); `α`-fair
  ownership distribution with envy-free/proportional division limits (865); interest-free secondary
  equity market-making bounds and Aumann common-knowledge agreement for attester verification (866).
- **Stage 845's several-fund bound is not necessary (867).** Several-fund returns are proved unique
  unconditionally for every `n ≥ 0`, with a witness violating `n_f L_f < m_f²` that still has a unique
  equilibrium, closing that boundary positively.
- **The `RRA = 1` boundary is sharp for non-CRRA overlap economies (868).** An explicit `C¹` bonus with
  `RRA > 1` makes the single-household Law of Demand fail, and a concrete symmetric two-household
  economy satisfying every existence hypothesis admits three distinct equilibria at prices
  `(1/2, 1/2)`, `(2/3, 1/3)` and `(1/3, 2/3)`. Stage 851's `RRA ≤ 1` condition cannot be dropped.
- **Cross-period perfect foresight (869).** Unbounded multi-period equilibrium combining physical
  storage and endogenous ownership inheritance over arbitrary finite horizons, exact storage/equity
  Euler equations, backward no-bubble dividend valuation, and a stationary infinite-horizon
  equilibrium (`v* = (β μ / (1 − β μ)) D`) optimal among all non-negative debt-free paths.
- **Gross substitutes derived from CES preferences, with the sharp `σ = 1` boundary (870).** For
  heterogeneous CES with every `σ_i ≥ 1`, strict gross substitutes, homogeneity and Walras' law are
  derived from utility maximisation, unlocking global uniqueness on `PFin`; for every `σ < 1` gross
  substitutes fail, and `σ = 1/3` exhibits three distinct normalised equilibria.
- Not claimed: global uniqueness outside certified balls or the stated gross-substitutes conditions;
  convergence without minorization in 861; general (non-CES, non-stationary) perfect-foresight
  uniqueness; or real-world custody, attester honesty, legal title, calibration, or Shariah review.

## Earlier release: Stages 852–857 (v2.19)

6 modules (44 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`852_*.md` to `857_*.md`); release notes:
[`docs/RELEASE_NOTES_2026-12-08_v2.19.md`](docs/RELEASE_NOTES_2026-12-08_v2.19.md).

- **Secondary ownership liquidity and its exact efficiency boundary (852).** Direct non-negative secondary
  equity trading (`s i j ≥ 0`, no shorting, no debt) inside Stage 846 proves a simultaneous equilibrium,
  exact clearing under strict monotonicity, and an endogenous First Welfare Theorem under spanning and
  interior holdings (`liquid_ownership_pareto_efficient`), with a capitalized Pareto-efficient witness
  beating autarky for both households. Efficiency still fails, proved, with inalienable future income and
  with incomplete state span.
- **Default-free nonlinear risk sharing on endogenous revenues (853).** On Stage 846 operating revenues,
  proves the unbacked default-free ceiling `min_d X d`, strictly Pareto-dominating default-free nonlinear
  sharing rules over linear equity for both investor and operator when marginal-rate ratios differ, and
  funded physical-reserve floors with the exact capacity-shortfall boundary.
- **Endogenous entry, exit and investment scale (854).** Convex decreasing-returns entry/scale technologies
  inside Stage 846 with exact entry threshold and unique optimal scale, an active selective-entry witness,
  and the proved limit that competitive equilibrium can fail to exist under indivisible fixed costs.
- **Adversarial evidence at equilibrium prices (855).** Attester stake-slashing and verified challenges
  connected to Stage 846 prices: derived verification curves, the exact external-briber threshold
  `L.card * (R + S)`, a unified equilibrium simultaneously challenger-profitable and collusion-proof, and
  the sharp limits that unchallenged unanimous collusion persists at any stake and bribery breaks
  attestation when false-claim value exceeds the threshold.
- **The price of time without riba (856).** Theorems A–D inside the verified chain: no riba contract and
  no shorting in equilibrium (Theorem A); the intertemporal own-rate derived from real equity returns
  (`1 / lw d₁`), with no exogenous interest-rate parameter (Theorem B, formalising Zarqa 1983 and
  Mirakhor 1993; see also Khan 1986); no unique implied risk-free rate in incomplete equity-only markets,
  with a concrete two-household equilibrium whose shadow risk-free rates differ (Theorem C); and physically
  backed prepaid *salam* delivery restoring efficiency, with the exact El-Gamal (2006) equivalence
  boundary for complete salam markets (Theorem D).
- **Scale-invariant firm and fund objectives (857).** Stage 846's fixed unit weights are proved not
  invariant to per-date price rescaling; Drèze shareholder-MRS valuation restores exact per-date rescale
  invariance for enterprise valuation, fund objectives and full sequential equilibria, while shareholder
  unanimity still fails outside spanning in a concrete incomplete-market witness (Drèze 1974).
- Not claimed: that intertemporal economies lack a price of time; ground truth observed without an
  independent or trusted challenge check; removal of aggregate physical revenue risk by nonlinear
  ownership; or real-world custody, legal title, or Shariah review.

## Earlier release: Stages 846–851 (v2.18)

6 modules (43 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`846_*.md` to `851_*.md`); release notes:
[`docs/RELEASE_NOTES_2026-12-06_v2.18.md`](docs/RELEASE_NOTES_2026-12-06_v2.18.md).

- **An integrated ownership-based financial economy (846).** One simultaneous Kakutani equilibrium couples voluntary
  household contributions to competing funds, enterprise production (including the Stage 815 energy-to-compute fund),
  fund ownership acquisition, physical claims reserves, incentive-compatible evidence payouts and date-by-date market
  clearing under a single endogenous price system `(p, v)`. Includes exact clearing under strict monotonicity
  (`strict_monotone_clearing`) and a concrete 2-household CARA witness (`active_economy_witness`) with positive
  contributions, 100% ownership acquisition at `v > 0`, positive reserves, positive certified claims and strict IC.
- **Ownership vs. debt, carry-over dynamics and efficiency boundary (847).** At endogenous equilibrium revenues and
  equal expected investor payout, ownership never defaults while debt strictly defaults under dispersion; risk-averse
  operators prefer ownership and risk-averse investors prefer debt. An infinite-horizon integrated path carries both
  physical storage (`Λ`) and endogenous fund-intermediated ownership shares (`μ ∈ [0, 1)`). Efficiency is pinned down
  sharply: Pareto efficient under aligned intertemporal shadow prices (`integrated_first_welfare`), and proved
  inefficient in general under date-by-date budgets via the concrete 2-household counterexample `ineffEconomy`
  (`integrated_date_budgets_inefficient`).
- **Foreign investor receipt, nominal FX and gross substitutes inside the integrated economy (848).** Derives the
  least foreign ownership share `β* = Q/M` and `NetFX` comparisons at endogenous equilibrium revenues (both numeraire
  and foreign-good units), strictly positive aggregate real spending, unique cash-in-advance nominal price levels and
  nominal exchange rates, monetary neutrality, finite-horizon fiat worthlessness, exact uniqueness on `PFin` under
  strict gross substitutes, and Lyapunov price stability.
- **Concave SMD impossibility for non-Lipschitz demand (849).** Settles the open concave-SMD question negatively:
  the explicit continuous bounded Walrasian excess demand `zWave` on `Pε ⊂ Cap` (`Fin 2`) has no exact finite concave
  rationalisation on any convex consumption domain (`Set.univ` or `ℝ_+²`). Together with Stages 763 and 783, this
  closes the concave SMD problem.
- **Unbounded log rewards with shocks for every `R ≥ 1` (850).** Closes Stage 746 for all `R ≥ 2` and both blockers
  of Stage 771 via a fixed-interval `[0, 1]` reparameterisation of `[max ε (1 − 1/W), 1 − ε]`, proving strict
  monotonicity of `VR` in wealth, strict Bellman failure for dominated rates, and an undominated stationary optimal
  policy beating every well-posed history-dependent policy (`(1 − κ) W < 2`).
- **Three uniqueness boundaries closed (851).** Proves Stage 836's multi-state slope bound `Σ_h k_h < 1` is sharp
  across state distributions for every `γ > 0, k > 1`; proves multi-state antitone forward fixed-point uniqueness
  under strict sub-inverse-homogeneity alongside the continuum boundary counterexample `Φ(v₁, v₂) = (1/v₂, 1/v₁)`;
  and proves unique state wealth and active prices for non-CRRA `LogPlusOverlap` equilibria whenever `RRA ≤ 1`.
- Not claimed: cross-period perfect foresight in `integrated_dynamic_path`; `LogPlusOverlap` uniqueness when `RRA > 1`;
  gross substitutes derived from arbitrary preferences; positive valuation of finite-horizon or unbacked
  infinite-horizon fiat money; real-world custody, attester honesty, legal title or Shariah review.

## Earlier release: Stages 841–845 (v2.17)

5 modules (29 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`841_*.md` to `845_*.md`); release notes:
[`docs/RELEASE_NOTES_2026-12-05_v2.17.md`](docs/RELEASE_NOTES_2026-12-05_v2.17.md).

- **The constitution inside the equilibrium (841).** Prices, production, ownership dividends, household choices and
  the funding of capital calls are determined jointly in the 840 economy, with the energy fund as one enterprise.
  The fund's energy allocation is the 815 optimum at equilibrium prices. Every enterprise that calls capital `S`
  pays back `R S` with `R ≥ 1` and `(R − 1) S = n`, its equilibrium value: this is the 832 equation, now derived.
  Owners fund calls pro rata, no dividend is negative, and every owner is solvent at every date.
- **Uniqueness and convergence (842).** Under strict gross substitutes, the normalised equilibrium is unique. Under a
  revealed-preference condition, price adjustment never moves away from equilibrium and excess demand tends to zero.
- **An infinite horizon (843).** Equilibrium exists over infinitely many periods with a budget at every date.
- **Money and nominal exchange rates (844).** Unbacked money is worthless in a finite horizon. With cash in advance,
  the price level `M/V` and the nominal rate `(M_H/M_F)(V_F/V_H)` are unique, and money is neutral.
- **Unique several-fund returns (845)** when `n_f L_f < m_f²` in every fund.
- Not derived in 841: the voluntary contribution schedule `S(R)` (calls are pro rata); the investor's exact receipt
  `Q` (the investor receives `β n`, which can be zero); the evidence inflow and claims reserve; efficiency.
  Not claimed elsewhere: goods carried between periods in 843; positive value of fiat money in an infinite horizon;
  necessity of the 845 condition; gross substitutes derived from preferences.

## Earlier release: Stages 833–840 (v2.16)

8 modules (67 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`833_*.md` to `840_*.md`); release notes:
[`docs/RELEASE_NOTES_2026-12-04_v2.16.md`](docs/RELEASE_NOTES_2026-12-04_v2.16.md).

- **The constitution's numbers are unique (833).** Two constitutions from the same primitives pay members, the
  investor and claimants the same. Only the split between equally valued energy uses and the choice between equally
  good tests can differ (proved by example).
- **Several funds (834).** Households split saving across funds jointly; the optimal split is explicit, funds compete
  for savings, and returns that every fund pays out exactly at once exist.
- **A transition between steady states (835).** Capacity may lag a rising claims bound only while the cumulative gap
  fits in the reserve; a move from `L0` to `L1` can be phased in over `k` dates exactly when `k (L1 − L0) ≤ T`.
- **Two uniqueness questions closed in part (836, 837):** the step with several states and increasing returns, and the
  forward-looking equilibrium without a contraction.
- **The constitution across a change of regime (838).** The new constitution exists and its numbers are unique. Old
  claims are paid through a phase-in exactly when `k (L1 − L0) ≤ T`. An ownership share of revenue never falls short,
  whatever the new regime does; a fixed claim falls short at every date when revenue is below it.
- **A general dynamic economy with every price derived (839).** Goods are dated, on a list of dates or an event tree.
  Households have path utilities and enterprises have path technologies, owned through shares, and there are no debt
  contracts. A competitive equilibrium exists and is Pareto efficient, and every ownership claim is paid without
  default. These are equilibrium prices: energy prices, the per-unit value of energy in each use, output prices and
  the real exchange rate between the traded goods of two currency areas. An unforeseen change of regime with markets
  re-opening keeps all of this.
- **A budget at every date (840).** Stage 839 lets households sell future goods today. Here every date has its own
  budget, ownership shares are the only link between dates, and enterprises' capital calls are funded by their
  owners. Equilibrium exists: every enterprise maximises value, every household is optimal date by date, and every
  market clears at every date. Every owner stays solvent at every date.
- Not claimed: efficiency of the date-by-date equilibrium (it need not be efficient); uniqueness, stability or
  convergence of any equilibrium; an infinite horizon; money and nominal exchange rates; uniqueness of the several-fund
  returns; the best phase-in length. In 840 the price level of one date against another is a convention, and with
  owners who value dates differently the enterprise objective is a choice. Real-world validation (custody, legal
  title, Shariah review, calibration) is outside what a proof can supply.

## Earlier release: Stage 832 (v2.15)

1 module (1 audited declaration); no earlier module changed, and the library still builds with 0 warnings. Statement
and limits: [`docs/stages/832_UnifiedConstitution.md`](docs/stages/832_UnifiedConstitution.md); release notes:
[`docs/RELEASE_NOTES_2026-12-04_v2.15.md`](docs/RELEASE_NOTES_2026-12-04_v2.15.md).

- **One theorem for the fund constitution and the energy-to-compute fund.** The cash yield is the value of the
  optimal energy allocation, the foreign share is the least share that meets the investor's required receipt, and
  members choose contributions at a return that includes the energy dividend. The evidence test, the tranche price,
  the capacity state, the claims and the reserve are in the same statement.
- Stated, not derived: the primitives (endowments, patiences, technology, the evidence technology, energy uses and
  their per-unit values, the depreciation bound, the investor's required receipt, the claims bound), the reserve
  `T > 0` and the every-path payment criterion. No uniqueness, no price formation, no transition between steady states.

## Stages 829–831 (v2.14)

3 modules (8 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`829_*.md` to `831_*.md`). The release notes
are [`docs/RELEASE_NOTES_2026-12-04_v2.14.md`](docs/RELEASE_NOTES_2026-12-04_v2.14.md).

- **Capacity and reserve chosen (829).** If every claims path bounded by `Lmax` must be paid in full at every date,
  the capacity must be `C = Lmax`: no finite reserve makes up for less, and with `C = Lmax` the reserve is never
  drawn. A smaller capacity needs a stated tolerance for unpaid paths, which is a primitive, not a result.
- **The companions inside one theorem (830).** Any continuous evidence technology, members of different patience
  with a tranche price every member accepts, other second-date income with a self-fulfilling return `R*`, and
  repeated claims with `C = Lmax`, all in one statement with the 806 constitution.
- **The energy-to-compute fund inside the constitution (831).** One state, the project's capacity, follows the 812
  transition; its home dividend is the constitution's productive inflow. On every depreciation path below `δ̄` and
  every claims path in `[0, Lmax]`: capacity never falls, all claims are paid at every date, members never get
  less than the guaranteed payout, and the project never defaults.
- Still taken as given: the cash yield `y` of the energy use and the foreign share `β` in 831; the every-path
  criterion; the welfare objective. 830 and 831 are two theorems, not one. Prices and exchange rates are exogenous,
  and there is no transition between steady states.

## Stages 818–828 (v2.13)

11 modules (62 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`818_*.md` to `828_*.md`). The release notes
are [`docs/RELEASE_NOTES_2026-12-04_v2.13.md`](docs/RELEASE_NOTES_2026-12-04_v2.13.md).

- **A steady-state constitution derived from stated primitives in one theorem (818–823).** v2.11 took the
  contributions, the dividend `D`, the expected claims `E`, the reserve target `T`, the seller's valuation, the
  verification and penalty parameters as given, and specified no welfare objective. Now:
  - `T` and `E` come from the loss law: `T* = max_ω (L(ω) − C)⁺` is the least reserve that pays every state (818);
  - each household chooses its contribution `δ_h w_h/(1 + δ_h)`, and joining beats storage (819);
  - the dividend, the seller's valuation and the Nash tranche price come from production and patience (820);
  - one evidence test sets verification, the penalty threshold, the accepted claims and the 804 reliability floor (821);
  - the welfare objective is stated, and the chosen test is best for every member (822);
  - `constitution_from_primitives` (823) proves all of this in one statement and connects 804, 805 and 806.
- **Companions (824–827).** A best test exists for any continuous evidence technology (824); the fund values the
  tranche at its least patient member's valuation, which every member accepts (825); under repeated shocks the least
  reserve is the largest run of excess claims (826); with other second-date income a self-fulfilling return exists
  (827). These are proved separately, not inside the 823 theorem.
- **828.** The 817 energy-fund capstone restated with a feasible allocation, `0 ≤ β* ≤ 1` and `0 ≤ r* ≤ 1`.
- Still chosen: `C` and `T` within a derived set (welfare-neutral in the steady state); the welfare objective; in the
  823 theorem one fund patience, a linear test family, steady state and one shock. This is not a dynamic general
  equilibrium. Connecting the energy-to-compute fund (807–817) to this constitution is the next milestone.

## Stages 807–817 (v2.12)

11 modules (72 audited declarations); no earlier module changed, and the library still builds with 0 warnings.
Per-stage statements and limits are in [`docs/stages/`](docs/stages/) (`807_*.md` to `817_*.md`). The release notes
are [`docs/RELEASE_NOTES_2026-12-04_v2.12.md`](docs/RELEASE_NOTES_2026-12-04_v2.12.md).

- **Ownership against debt in an energy-to-compute fund (807–817).** The same project is financed both ways and
  compared under four conditions.
  - **The same shock (807–810).** A worse shock enlarges the debt default set and the expected (possibly public)
    shortfall. The shortfall passes down a supply chain, and a depreciation alone can cause default. An ownership
    claim never exceeds revenue, so it never defaults. The price: the investor carries the risk in bad states (808).
  - **Obsolescence (811–812).** A collateral gap opens and persists exactly when obsolescence outpaces amortisation.
    Retaining `r* = δ̄/y` of cash flow keeps capacity under every bounded depreciation path. Fixed debt service above
    the net yield exhausts capacity at a finite date.
  - **Foreign exchange (813–814).** Ownership sends out more foreign exchange in good states and less in bad ones, with
    the same expected contribution at equal expected payment. The least foreign share and the exact condition for
    imported hardware are given.
  - **Competing energy uses (815–816).** An optimal split of energy exists and a shadow price certifies it. Members
    paid in proportion to value choose it unanimously. A levered owner can prefer a lower-value risky use.
  - 817 states the four together for one ownership fund, against debt.
- Not claimed: revenue is assumed verifiable (with hidden effort debt can be optimal, Stage 327); prices and exchange
  rates are exogenous; there is no market clearing across funds.
- [`docs/ROADMAP.md`](docs/ROADMAP.md) now records which v2.11 constitution parameters are chosen and which are still
  supplied, and sets the next milestone: one productive-finance constitutional equilibrium.

## Stages 801–806 (v2.11)

6 modules (35 audited declarations), and the whole library now builds with 0 warnings. Per-stage statements and
limits are in [`docs/stages/`](docs/stages/) (`801_*.md` to `806_*.md`). The release notes are
[`docs/RELEASE_NOTES_2026-12-04_v2.11.md`](docs/RELEASE_NOTES_2026-12-04_v2.11.md).

- **An endogenous fund constitution (801–806).** The fund's rules are now chosen inside the model, not supplied.
  - The members choose the payout share unanimously: under a reserve target `T` it is the unique payout-maximising
    feasible share `ρ*` (801).
  - Joining is voluntary: with fair shares every member gets back at least its contribution (802).
  - The production tranche is bought at a price the seller accepts and that never breaches the reserve (803).
  - The productive probability is derived from production and the evidence test's error rates (804).
  - False claims do not pay once verification is at least `b/(b + k)`, and the least cap paying honest claims in
    full is explicit (805).
  - A constitution `(ρ̂, κ̂)` meets all of these at once, and pays the most any covering constitution can, `I − E`
    (806).
- Not claimed: uniqueness or welfare optimality of the constitution; `T` and `E` are primitives; all results are
  steady-state or in expectation.

## Stages 795–800 (v2.10)

12 modules (66 audited declarations). Per-stage statements and limits are in [`docs/stages/`](docs/stages/)
(`795_*.md` to `800_*.md`; Stage 800 spans seven modules). The release notes are
[`docs/RELEASE_NOTES_2026-12-04_v2.10.md`](docs/RELEASE_NOTES_2026-12-04_v2.10.md).

- **A fully forward-looking formation valuation (795–800).** Buyers at date 0 now price the whole funded cycle,
  every later reserve payout and dividend, not only the date-1 savings.
  - The forward-looking equilibrium is a fixed point of "holdings → payout stream → value → holdings". It exists
    for any bounded payout stream continuous in holdings date by date. Price and holdings are unique given the
    value (795).
  - The date-1 claim is derived from the seeding rule (797). For later dates, the reduced date equilibrium is
    continuous in incomes, savings and the date primitives (800), so the 788 date map is continuous and the whole
    fund-payout stream is priced forward (799, 800). A claim to one unit of an issue is priced the same way.
  - Proved limit: if the evidence certificate reads the state, the gated path can jump, so the forward valuation
    needs a certificate that reads only the date's evidence and shock (800).
- **The fund floor without output in every state (796, 798).** v2.9 assumed every issue yields `r₀ > 0` in every
  state. One productive executed date in every window of `k` dates is enough for a floor that never decays (796).
  Under i.i.d. joint failure that fails almost surely, so the floor is given in expectation under any shock law
  (798). 796 also gives the least formation contribution that maximises the guaranteed floor.

Still open: the exact concave decomposition for non-Lipschitz excess demand; step uniqueness with several states
and increasing returns; the 746 optimality theorem for R ≥ 2 in general; uniqueness for non-CRRA overlap
utilities; a welfare-optimal loss rule and fund contribution (the model has no welfare criterion).

## Stages 763–794 (v2.9)

30 modules (190 audited declarations). Per-stage statements and limits are in
[`docs/stages/`](docs/stages/) (`763_*.md` to `794_*.md`; Stage 774 needed no new module, because
Stages 512 and 516 already prove it, and 789 is proved inside 788). The release notes are
[`docs/RELEASE_NOTES_2026-12-04_v2.9.md`](docs/RELEASE_NOTES_2026-12-04_v2.9.md).

- **The integrated productive cycle (787–794).** One state and one repeated transition carry wealth,
  the reserve fund, portfolios, production, claims, disputes, distribution and replenishment, with
  evidence gating, an append-only log and exact replay.
  - Reserve income is paid from a fund in the model, not assumed (787).
  - The fund owns a production tranche, so with a dividend floor its income never decays (788).
  - That dividend floor is derived from primitives (792). Every issue must yield at least `r₀ > 0` in
    every state; this cannot be dropped, because joint failure gives a zero dividend (788).
  - Claims pass through a dated dispute register with due process. No claim is overpaid, and a
    rejected claim is never paid (790).
  - Voluntary formation is date 0 (791). One theorem goes from primitives to the whole system,
    disputes included (793).
  - Formation and the cycle solved as one equilibrium (794). Buyers price the date-1 savings the cycle
    actually hands them, so expectations are correct. The equilibrium is unique, and it exists iff the
    cost-demand condition holds.
- **Rationalising equilibrium data with concave utilities (763, 783).** Lipschitz excess demand is
  generated by households with concave utilities (763). Merely continuous excess demand is, to any
  precision δ > 0, the excess demand of such an economy (783). The exact statement without
  Lipschitz continuity remains open.
- **Incomplete markets with different beliefs and risk aversion (767, 784).** There is no common
  pricing kernel in general (767, negative). What households do share is proved: every household
  values any payoff built from projects they all hold identically, the kernels coincide when payoffs
  span the states, and every household prices joint failure at a premium (784).
- **Uniqueness of steps without the monotone ratio (765, 771, 785).** Without the monotone ratio the
  step need not be unique (765, negative). With one state, the step is unique whenever
  Σ k_h/(1+γ_h) < 1, even under increasing returns. The bound is sharp: at equality there is a
  continuum of steps (785).
- **Shocks (766, 768–771, 786).** The log-reward shock theorem holds on (0, R] for 1 ≤ R < 2 (766).
  CRRA value iteration and a verification theorem for γ ≠ 1 (768, 769). Continuous shock
  distributions for CRRA (770) and log (786) savers, with value iteration converging from any start.
  Shocks up to R ≥ 2 once dominated rates are removed (771, partial).
- **Smaller items.** Active lemons resale (764); power-mean homogeneity (772); the half-weight knife
  edge (773, negative); zero-payoff states with RRA < 1 (775); outside claimants as households (776);
  scrapping idle units (777); household floors under pooling (778, 781); dispute costs and delayed
  claims (779, 782); overlap with non-CRRA utilities, existence (780).

**Proved limits are results, not gaps.** Fourteen stages prove that a stronger statement is false or that
a model breaks outside a range. They are 542, 663, 666, 697, 731, 756, 758, 759, 762, 765, 767, 773, 785 (iv)
and 788 (iv). Each one shows that an assumption next to it is needed. The full table, with what holds
instead, is [`docs/PROVED_LIMITS.md`](docs/PROVED_LIMITS.md).

Open at v2.9 (the first item is closed in v2.10; the fund rules are chosen in v2.11, 801–806): a fully forward-looking formation valuation, where buyers at date 0 price the whole cycle
(an infinite-horizon fixed point); the exact concave decomposition for non-Lipschitz excess demand;
step uniqueness with several states and increasing returns; the 746 optimality theorem for R ≥ 2 in
general; uniqueness for non-CRRA overlap utilities; choosing the loss rule and the fund contribution
optimally.

## Stages 490–762 (v2.8)

273 modules (1,070 audited declarations). Per-stage statements and limits are in
[`docs/stages/`](docs/stages/) (`490_*.md` to `762_*.md`). The proved / tested / external / open map
is [`docs/INTEGRATION_STATUS.md`](docs/INTEGRATION_STATUS.md), and the release notes are
[`docs/RELEASE_NOTES_2026-12-02_v2.8.md`](docs/RELEASE_NOTES_2026-12-02_v2.8.md), which also carry an
erratum to Stage 372.

- **Existence on an event tree for every risk aversion (574–579).** Sequential equilibrium with
  incomplete markets exists for log households (574–576), for any mix of curvatures `γ ≥ 1` (577) and
  for `γ < 1` (579). Together with Stage 390 this covers every `γ > 0`.
- **Uniqueness for every issuance level (573, 578, 580–584, 586).** The equilibrium return path is
  unique for every issuance level `e ≥ 0`, every horizon `N`, any number of households and any
  patience profile (586 `GapBAllN`). The proof reduces uniqueness to the trivial kernel of one linear
  system (583) and shows a row-difference matrix is a Z-matrix with positive column sums.
- **Rationalising equilibrium data (606, 637, 647, 648).** Excess demand that is consistent with
  equilibrium is generated by households with monotone, strictly quasi-concave utilities. The
  version with concave utilities is **open**.
- **Correlated failure and joint failure (595–602).** Clearing prices exist for any correlation of
  project failures, with log and CRRA households, any wealth split and complete state claims under
  different beliefs. A no-interest storage project brings joint failure of every risky project
  inside the full cycle (600, 601). With incomplete markets each holder prices by its own kernel
  (602); a common kernel is not claimed.
- **Where shares settle (587–594, 603–617, 627–636).** Exact equalisation boundary for power costs
  under a mixed payout rule (587–593). The stationary share law exists, is unique and is reached in
  law from every start (612–615). Recurrence of the knife-edge log ratio, up to Chung–Fuchs on the
  line (633) and Atkinson's theorem for ergodic returns (636).
- **Fisher markets with different beliefs (659–675).** Eisenberg–Gale existence, equal certainty
  equivalents across equilibria, and unique holdings and prices under strict quasi-concavity.
- **The productive loop (678–762).** A multi-period economy in which projects, financing, effort,
  output, reserves, losses, payouts, control votes and reinvestment are each determined inside the
  model. Negishi prices with reserve income (742–749). Reserve income replaces storage, and the whole
  path is unique for any number of issues (751–754). The retention rate is set by a median vote that
  is strategy-proof (755, 757). Learning from the bottom reaches the least voted profile (756).
  Effort is pinned down when the control vote reacts to prices, under aligned favourites (758).
- **Results that are negative, stated as results.** Monotone favourites can fail (542); voted
  profiles are not unique in general (697); weights that react to the profile can cycle (756); the
  vote value need not be monotone without aligned favourites (758); the β savings rule fails with
  lump-sum income (759); the shock map is ill-posed when wealth can exceed 2 (762).

All 602 modules use only `propext`, `Classical.choice` and `Quot.sound`. The new modules compile
with 0 errors and no `sorry`. (Since v2.11 the whole library also builds with 0 linter warnings.) Still open in the
mathematics: concave (not only strictly quasi-concave) utilities for equilibrium data; incomplete
markets with different beliefs and different risk aversion under correlated failure; uniqueness of
steps and rates without the monotone-ratio condition; continuous shock distributions and the Stage
746 theorem on `(0, R]` for `1 < R < 2` in Lean; value iteration for CRRA `γ ≠ 1` on a continuum;
active lemons resale (most of these are closed in v2.9; see the section above). Not provable here: identity and authorisation, attester honesty, off-chain asset
and settlement checks, calibration, legal and Shariah review, and an implementation shown to refine
the model.

## Previous release: Stages 487–489 (v2.7)

3 modules (11 audited declarations). Per-stage statements and limits are in
[`docs/stages/`](docs/stages/) (`487_*.md` to `489_*.md`). The proved / tested / external / open map
is [`docs/INTEGRATION_STATUS.md`](docs/INTEGRATION_STATUS.md), and the release notes are
[`docs/RELEASE_NOTES_2026-11-23_v2.7.md`](docs/RELEASE_NOTES_2026-11-23_v2.7.md).

- **Exact convergence constant (487).** The stage-463 mixed-payout product satisfies
  `n^α · P_{n+1} → Γ((N₀ + D)/D) / Γ((N₀ + A)/D)`, so `P_t ~ C · t^(−α)` with an explicit positive
  `C` (Euler's limit formula). The stage-475 bounds gave the order; this gives the constant.
- **Household optimum exists (488).** At every strictly positive price vector a log household has a
  portfolio satisfying the Kelly conditions, and it maximises expected log utility over all
  affordable portfolios with positive wealth. Corners are covered: the perturbation used to recover
  the first-order conditions stays affordable without any support condition.
- **Existence with overlapping payoffs (489).** Under common beliefs the joint issue equilibrium
  with overlapping payoffs exists. The proof reduces equilibrium to a fixed point of a continuous
  self-map of a price box (supply at `q`, the state prices that supply implies, the issue prices
  those state prices imply) and applies Brouwer. With stage 483 this closes existence and
  uniqueness for that case.

All 329 modules use only `propext`, `Classical.choice` and `Quot.sound`. Still open in the
mathematics: existence with overlapping payoffs under heterogeneous beliefs, non-log utility with
overlap, the exact power-cost equalisation boundary, and convergence rates for the nonlinear
feedback laws. Not provable here: identity and authorisation, attester honesty, off-chain asset and
settlement checks, calibration, legal and Shariah review, and an implementation shown to refine the
model.

## Previous release: Stages 396–486 (v2.6)

91 modules (598 audited declarations). Per-stage statements and limits are in
[`docs/stages/`](docs/stages/) (`396_*.md` to `486_*.md`). The proved / tested / external / open map
is [`docs/INTEGRATION_STATUS.md`](docs/INTEGRATION_STATUS.md), and the release notes are
[`docs/RELEASE_NOTES_2026-11-23.md`](docs/RELEASE_NOTES_2026-11-23.md).

- **Path uniqueness for every patience profile (396–398).** Without issuance, for every `γ > 1`,
  every horizon and any patience profile, any two equilibria with positive returns coincide at every
  date (397, using Laguerre's rule of signs for exponential sums, 397a). The linearised path
  equation has only the zero solution (398).
- **One integrated economy (399–438).** Formation, escrow execution, the hand-off to the next
  market, equilibrium at every later date, the loss waterfall (reserve, protection pool, owners
  with limited liability, write-off), reinvestment, governance rules, claims and disputes,
  evidence gating and audit replay are composed into one state and one run (404, 409, 430, 433).
  Limited liability keeps the cycle running for every loss sequence; under unlimited liability
  there are data where it stops (402).
- **Evidence boundary made explicit (428, 444, 447).** A date executes only with a quorum of
  authorised attesters and settlement evidence. Certified figures are true if fewer than `k`
  attesters are dishonest, and a counterexample shows they need not be otherwise.
- **Multi-issue and state-contingent equilibrium (414, 415, 421, 424–426, 429, 431, 446, 453, 471, 477, 478, 480, 482, 483).** Existence
  and uniqueness for several issues with CRRA households, CES complements (existence for every
  `σ ≥ 0`, uniqueness for `σ > 0`, failure at `σ = 0`), heterogeneous risk aversion and beliefs,
  and price and state-wealth uniqueness with overlapping payoffs for log households.
- **Ownership dynamics (435, 439–441, 472, 486).** Mixed issuance converges to equal shares; secondary trade
  leaves a permanent offset unless it vanishes (472); holdings-dependent contributions equalise,
  freeze or concentrate depending on cost curvature, risk aversion and the payout rule (462–464, 467–476, 479, 481, 484, 485);
  trade that rebalances keeps equalisation, and strong momentum trade prevents it (486).
- **Welfare (432, 450, 451, 456, 460–462, 469).** Every full-payout rule is Pareto efficient; equalising
  attains the utilitarian bound; pro-rata and equal split conflict. Which criterion to use is a
  normative choice, not settled by the mathematics.

All 326 modules use only `propext`, `Classical.choice` and `Quot.sound`. Stages 399–486 also
compile together in one environment with 0 errors and 0 warnings. Still open in the mathematics:
existence with overlapping payoffs, non-log utility with overlap, the exact power-cost equalisation
boundary, and convergence rates. Not provable here: identity and authorisation, attester honesty,
off-chain asset and settlement checks, calibration, legal and Shariah review, and an implementation
shown to refine the model.

## Previous release: Stages 388–395 (v2.5)

8 further modules, 105 further audited declarations. Per-stage statements and limits are in
[`docs/stages/`](docs/stages/) (`388_*.md` to `395_*.md`); see also the
[release notes](docs/RELEASE_NOTES_2026-11-22.md).

- **Sequential incomplete markets (Stages 388, 390).** Two dates with consumption today and
  incomplete markets tomorrow (388). On a finite event tree with heterogeneous CRRA curvature
  `γ > 1`, non-negative payoffs and a quantitative non-redundancy condition, a sequential
  equilibrium exists: positive traded prices, every plan optimal, every asset market clearing at
  every node (390). Demand is constructed, not assumed. `γ ≤ 1` is not covered.
- **Path uniqueness at every horizon (Stages 389, 392, 393, 394).** The stage-364 equilibrium path
  is unique for every horizon when (a) there is no issuance and `1 < γ < 2`, any households;
  (b) all households share one patience, with or without issuance, every `γ > 1`;
  (c) there is no issuance and `(γ − 1)·tanh(Δ/4) < 1`, `Δ = N·log(b_max/b_min)` (394, the sharp
  Birkhoff–Hopf constant; 393 is the weaker `tanh(Δ/2)`). Example: patience within 1% allows
  `γ < 40.8` at `N = 10` and `γ < 5.06` at `N = 100`. Outside (c), and with issuance and different
  patience, uniqueness is open: no second equilibrium was found numerically, which is not a proof.
- **Strict SMD for Lipschitz demand (Stages 391, 395).** Afriat potentials with strict slack give
  strictly concave, strictly monotone utilities with unique demand (391); such potentials exist
  for bounded Lipschitz excess demand (395). Merely continuous excess demand remains open.

These modules import each other where they build on one another (`PathUniquenessSharp` imports
`PathUniquenessSpread`, which imports `PathUniquenessNoIssuance`; `StrictPotentials` imports
`DebreuAssembly` and `StrictRationalisation`).

## Stages 250–387 (v2.3–v2.4)

137 further modules, 1566 further audited declarations. Each module was
compiled on its own against the pinned Mathlib, and its clean axiom log is retained. Per-stage
statements and limits are in [`docs/stages/`](docs/stages/).

- **Classical machinery, from primitives (Stages 252–261, 278).**
  Cobb–Douglas demand derived from utility maximisation.
  Convex-valued production equilibrium. Debreu's decomposition of excess demand.
  The maximum theorem for supply and demand correspondences.
  Blackwell contraction and the Bellman equation.
  Stability and convergence of price adjustment under the weak axiom.
  Arrow–Debreu existence with production and several firms, with exact clearing.
- **Ownership is the equilibrium (Stages 250–252, 265–285, 288, 291, 295, 351–352, 354).**
  With log, homothetic or any CRRA utility, every interior equilibrium is a division of ownership.
  The ownership state prices are the only supporting prices.
  Every efficient interior allocation is a division of ownership.
  A fixed claim layered on ownership is strictly costly.
  Share claims are solvent in every state; fixed claims are not.
  The shadow riskless return is below the expected return on ownership.
  Heterogeneous risk attitudes, CARA risk tolerance and heterogeneous beliefs are covered.
  Wilson's converse: linear sharing forces common cautiousness (also for `n` households, Stage 294).
  Incomplete markets with only equity and debt (Stage 285). With different CRRA coefficients the fixed
  claim is traded in every interior equilibrium: someone issues it and someone holds it (Stage 354).
  Boundary allocations: non-negative optima are interior, for log and every power utility (288, 291, 295).
  Stage 250's ownership-neutral prices now follow from utility maximisation (Stage 352).
  With common Cobb–Douglas preferences the equilibrium is unique and globally stable under price
  adjustment, whatever the ownership distribution (Stage 351).
- **Dynamics (Stages 253, 263–264, 277, 286, 289, 293, 297–299).**
  Lucas-tree ownership equilibria with log and general CRRA utility, many assets, short sales and debt.
  Issuance dynamics as a trading equilibrium, including infinite-horizon savers.
  Saving rules are optimal against whole plans. Transversality is derived from position limits.
  The CRRA optimum in closed form.
- **Interest-free contracting (Stages 301–322, 327, 350).**
  Costly state verification. Random audits (Mookherjee–Png), with a bounded penalty.
  The Border–Sobel audit schedule. Moral hazard, including limited liability.
  Stiglitz–Weiss screening without interest. Selection on the mean under profit sharing.
  Pooling (takaful), its limit, and correlated risks. Exponential tail bounds for the buffer.
  A lender of last resort with a haircut in place of a penalty rate.
  Every Arrow–Debreu equilibrium can be traded with interest-free contracts (Stage 320).
  Innes's theorem: debt is optimal under MLRP (Stage 327). It marks where debt wins, and is reported, not hidden.
  Shape and interest are separable: holding the debt shape fixed, a premium above the zero-return face
  buys no surplus and no effort incentive; it is a transfer less verification cost (Stage 350).
- **Different patience and unequal access (Stage 356, new in v2.3).**
  The stage-263 issuance equilibrium without its uniformity assumptions: each household has its own
  saving rate, and only some have access to the pro rata part of new issues. The market clears at
  `Q = B D/(1 − B)` with return `1/B`, where `B` is the wealth-weighted saving rate. Under pro rata
  issuance the most patient household's share tends to one (log utility, and CRRA with a common `γ`).
  An excluded household is diluted towards zero unless part of issuance is equal; then every household
  keeps a floor, `σ/N` under common patience. With common patience and full access it is exactly stage 263.
- **Ownership dynamics, paths, money and incomplete markets (Stages 357–387, new in v2.4).**
  - *Long run (357, 363, 365, 367, 368, 376).* With an equal part of issuance the long-run distribution is
    unique, in closed form, with a floor, and every start converges to it geometrically. Continuous
    wealth-dependent rules (Brouwer) and monotone threshold rules (Knaster–Tarski) always have a rest
    point, but not always one: explicit examples have two or three, including a poverty trap. An explicit
    Lipschitz condition gives uniqueness and global convergence.
  - *Control, growth, welfare, loss (359–362).* Pro rata issuance makes a majority permanent; any equal
    part dissolves it. With common patience the issuance rule costs no growth. Equal ownership maximises
    utilitarian welfare from a given output. Ownership splits a loss pro rata; debt puts it on the entrepreneur first.
  - *Paths (364, 370, 373, 378, 383, 387).* A perfect-foresight path with forward-looking CRRA saving
    exists at every finite horizon for every `γ > 0` (Brouwer), and at the infinite horizon for `γ ≥ 1`.
    It is unique at horizon two for every `γ > 0` (387); at every horizon in the classes of Stages 389,
    392–394 (see above).
  - *Ramsey and money (358, 369, 377, 381, 384, 385).* The Ramsey return `(1 + g)/β` is the return on
    ownership of output. Fiat money that pays no interest is valued iff the Samuelson condition holds; money
    growth is a tax on holders; collapsing paths, local instability, and two-cycles for `γ > 2`.
  - *Incomplete markets (366, 371, 375, 380, 382, 386).* Existence with equity and a bond, with many assets
    and common CRRA, with complete markets and different CRRA (Negishi), and finally with incomplete markets,
    any number of assets and different CRRA, for one period and one good (386; classical, now machine-checked).
  - *Continuous SMD (372, 374, 379).* A continuous Walras excess demand, with no Lipschitz bound, is a sum of
    `n` trades each uniquely optimal for a continuous, monotone, quasi-concave utility, with endowments (379).
    Strict monotonicity and strict convexity are not proved.
- **Sonnenschein–Mantel–Debreu (Stages 262, 287, 292, 296, 300, 302, 306–307, 312, 316, 323–326, 328–349, 353, 355).**
  - Finite price sets: **proved**. Continuous, strictly concave utilities with unique demand, with endowments
    (Stages 296, 300, 326, 329).
  - The revealed-preference Mantel utility is upper semicontinuous but not lower semicontinuous, on any
    compact price set (Stages 316, 324, 328). The endowment rescaling of Stage 323 is necessary (Stage 325).
  - Continuum of prices: Afriat's construction (Stage 330). Unique demand for Debreu's constant-weight
    consumer (331) and for slowly varying weights (335).
  - Debreu's weight `p_k`: reduced to a one-variable inequality (336), proved with an explicit constant (339),
    rationalised with explicit Afriat numbers (344), with unique demand on rich price sets (347) and up to the
    boundary of a closed cap (348). Boundary prices for slowly varying weights are resolved (341, 345).
  - Debreu's weight `A p_k + Z_k`: the Afriat inequalities hold with a quantitative margin (346).
    Assembled (353): a Walras excess demand that is bounded and **Lipschitz** on the cap is, at every
    price of the cap, the sum of `n` optimal trades of continuous, concave, strictly monotone utilities.
    Uniqueness of demand for this weight is not proved.
  - Exact single-price decomposition with the necessary endowment floor (338). Debreu's own decomposition
    overshoots that floor (340).
  - Grid route: optimal trades are stable under locally uniform limits (343). Arzelà–Ascoli compactness
    supplies a limit utility that rationalises the trades at every price, **assuming** a uniform Lipschitz
    bound for the grid utilities (349).
  - That uniform bound exists only when the excess demand is already Lipschitz: a pointwise limit of
    `L`-Lipschitz maps is `L`-Lipschitz, and along any approximation of a non-Lipschitz demand the
    stage-353 Afriat scale degenerates (355). This closes that route; it does not show Mantel fails.

**Research frontier.** (1) Sequential incomplete-markets existence for `γ ≤ 1` and for payoffs of
either sign: stage 390 covers `γ > 1` with non-negative payoffs. (2) Continuous Mantel/Debreu with
*strictly* monotone, strictly convex preferences for merely continuous excess demand: stage 395 covers
bounded Lipschitz excess demand, stage 379 gives weakly monotone, quasi-concave utilities in general.
(3) Path uniqueness with different patience outside `(γ − 1)·tanh(Δ/4) < 1` (no issuance; the
underlying map is not a contraction there, so a degree argument is needed), and with issuance for any
`γ > 1`. See
[`docs/CONTINUOUS_MANTEL_OBSTRUCTION.md`](docs/CONTINUOUS_MANTEL_OBSTRUCTION.md).

## What this contribution is

This repository is a **sealed 650-module Lean formalization**, SHA-audited and kept to
standard foundations. It answers, with machine-checked proof, two questions the
literature has left open or blurred together:

- **(a) Existence.** An economy of owners, with no lending rate, still clears.
- **(b) Settlement.** Profit shares and fees are paid out exactly, in a fixed order,
  to the last cent, with nothing lost.

Both are proved. Together they are the mechanism the interest-free
programme was missing.

### The "50-year problem" in Islamic finance: what it is

The phrase originates with the critique coined by **M. Ayub (2007)**.
Reinforced by **M. Umer Chapra**. Echoed by **Monzer Kahf**.

Despite five decades of instrument engineering, Islamic finance has not built a genuinely riba-free benchmark.

Practice prices against LIBOR. SOFR. SONIA. MYOR-i.
It preserves a carry on those liquidity assumptions.

Murabaha and tawarruq reproduce the cash-flow shape of conventional credit.
Genuine profit-and-loss sharing (musharakah / mudarabah) remains a small slice of assets.

IIBR and MYOR-i are transaction-referenced Islamic references.
They inherit conventional overnight structure.

None of these is a formal claim made by this repo.
They are the market facts the repo is positioned against.

### What this repository closes, and who settles the rest

| Missing from the 50-year problem | Status |
|---|---|
| A price-formation rule independent of risk-free rates | **Solved, machine-checked**: prices come from what is produced and who owns it; no outside rate is imported |
| Executable, conservation-preserving settlement for equity/profit-share | **Solved, machine-checked**: every payout step is checked, to the last cent, in a fixed order |
| A widely accepted benchmark rate for the industry | **Outside mathematics**: a coordination step for markets and regulators, who can now build on a proved price-formation rule |
| Jurisprudential acceptance by sharia councils | **Outside mathematics**: a ruling for scholars; the proof gives them an exact object to rule on |
| Banks actually stopping LIBOR/SOFR proxies | **Outside mathematics**: an institutional transition, no longer blocked by a missing theory |

**Claim.** *The mathematical core of the 50-year problem is solved: a
machine-checked proof that an ownership economy can price, clear, conserve and
distribute without any interest-rate benchmark.*

Adoption, fiqh rulings and regulation are not mathematical questions, and no proof
can settle them. What changes is where they now stand: on a proved foundation
instead of an open theoretical objection.

## Relationship to earlier economics

[Arrow and Debreu (1954)](https://doi.org/10.2307/1907353) and
[McKenzie (1954)](https://doi.org/10.2307/1907539) proved that equilibrium exists
when households own firms. In their framework interest rates are implied by
intertemporal prices, and the framework never asks the question interest-free
finance asks: if the lending contract is removed and households hold only
ownership claims, does the economy still clear, and where does the time value of
money come from?

This repository answers that question and builds well beyond the classical
existence theorem:

- **Existence without debt.** Equilibrium exists with ownership claims only and no
  benchmark rate; the time value of money is *derived* from household impatience,
  not imposed.
- **Shape versus interest (Stage 350).** A fixed-return premium is separable from
  the shape of a claim and buys no surplus or incentive.
- **Why debt arises at all (Stage 354).** With heterogeneous risk aversion a
  fixed claim is traded in equilibrium, with an identified issuer and holder.
- **Stability and derived demand (Stages 351–352).** The ownership equilibrium is
  unique and globally stable in the Cobb–Douglas class, and its demand is derived
  from preferences, not assumed.
- **Sonnenschein–Mantel–Debreu for ownership economies.** Finite price sets
  (Stages 296–329), the continuous Lipschitz case with explicit concave utilities
  (Stage 353), and a theorem closing the uniform-Lipschitz route (Stage 355).
- **Exact settlement.** Integer payout and fee rules, verified to conserve every
  minor unit.

To our knowledge this is the first machine-checked proof of equilibrium existence
for an interest-free ownership economy, and the first to connect it, in one
verified chain, to executable settlement rules.

## Stage-1 fixed-point core and warm-up module (`GEOverlap.lean`)

The original `GEOverlap.lean` is the Stage-1 fixed-point core and warm-up file, retaining its 25 headline theorem audits unchanged for historical seal continuity (several of its economic illustration theorems are one-consumer or one-asset proof-of-concept checks; the multi-household, multi-firm, incomplete-market, dynamic, and integrated theorems live in `formal/`; see [Flagship theorems](#flagship-theorems-where-to-look-first) above). The other modules in `formal/` build the full economic library on top of it.

**The machinery**
- **Kakutani** fixed-point theorem for correspondences; **Brouwer** fixed-point theorem.
- **Gale–Nikaido–Debreu existence**: a continuous excess-demand map obeying
  Walras' law on the price simplex has a market-clearing price (strong and weak forms).
- **Berge's maximum theorem** (fixed-, varying-, and compact-subset domain forms):
  demand varies continuously with prices.
- **Budget lower-hemicontinuity**; **unique maximizer from strict concavity**.

**Small checks with one consumer.** These are warm-up results. None has many households, and some say less than their names do.
- **One consumer** (`optimizing_economy_equilibrium`): with quadratic utility and a cap on each good, some price has a best affordable
  bundle that uses no more of any good than there is.
- **Any strictly concave utility** (`general_preferences_equilibrium`): the same for one consumer with any continuous, strictly concave utility.
- **One holder of assets** (`interest_free_asset_market_equilibrium`): the same for claims when no claim is a mix of others. A claim
  without risk isn't ruled out.
- **One asset, two states** (`incomplete_markets_equilibrium_exists`): a price and a holding that meet the budget. The statement doesn't say
  that the holding is best. Incomplete markets with many households are Stage 386.
- **Several dates** (`intertemporal_equilibrium_exists`): prices by date and event, and a plan that meets the budget and uses no more than there
  is. The statement doesn't say that the plan is best.
- **Impatience** (`positive_time_value_from_impatience`): with log utility, and a price `β` below one for the later good, eating one unit at
  each date is best. The price is given, and nothing is said about other prices.
- **Two clearing prices** (`equilibrium_not_unique`): some continuous excess demand obeys Walras' law and clears at two prices. It is not
  built from households.
- **Trading date by date** (`radner_implements_arrow_debreu`): with one claim for each state, both ways of trading allow the same bundles.
- **Production** (`production_equilibrium_exists`): for given demand and supply functions that are continuous and balance in value, some
  price has demand at most supply in every market. Firms and households are not derived there.

None of these uses an interest rate. They are too small to settle whether prices need one in general.

## Scope and research frontier

Stated precisely, so every result can be checked and built on:

- **Setting.** The standard setting of general-equilibrium theory: finite goods and
  states, concave preferences, explicit structure.
- **Domain.** Mathematics and executable rules. Empirical performance, legal
  enforceability and Shariah rulings are decided by markets, courts and scholars;
  they are outside what any proof settles.
- It establishes **existence and coherence**, with conditional uniqueness and
  sensitivity in additional specified classes. The bounded funding/protection/
  ledger applications now address selected accounting and control rules, not
  the complete safe-claim, liquidity, screening, monitoring or distress functions
  of debt. Modelling those functions in the same verified chain is a natural next step.
- Full payoff rank is not the same as ruling out a certain portfolio. The broad
  class needs no supplied lending benchmark; narrower risky controls and trading
  restrictions retain their own assumptions. Time value is not abolished; it is
  derived, from household impatience rather than an imposed lending rate.
- **Research frontier:** continuous Sonnenschein–Mantel–Debreu *surjectivity* with Debreu's
  own weights on the whole price cap `S_ε`. Finite price sets are proved (Stages
  296–329). The continuum is proved for constant and slowly varying weights (Stages
  330–335) and in part for the weight `p_k` (Stages 336–349); Lipschitz excess demand is
  proved (353), and continuous excess demand with continuous, weakly monotone, quasi-concave
  utilities (379), and strictly concave, strictly monotone utilities for bounded Lipschitz excess
  demand (395). Strictly convex preferences for merely continuous excess demand are proved in
  v2.8 (606, 637, 647, 648); concave utilities in that setting remain open.
  *Incomplete-market* (GEI) existence is proved for one period (386), two dates (388) and on a
  finite event tree for every `γ > 0` (390, 574–579). Decreasing-returns production with profit-share
  distribution and a money object are now closed in Stages 232/236/238/248;
  valued interest-free fiat money in an overlapping-generations economy is in Stages 369–385.

## Verify it yourself

Requires Lean 4 (`v4.35.0`). Exact dependency revisions are pinned in
`lake-manifest.json`; see `NOTICE.md` for attribution. The source/log audit uses
only Python 3.11 or newer and does not install tools or rebuild accepted proofs:

```sh
python3 scripts/verify_release.py
```

This checks source/log hashes, import closure, declaration/axiom correspondence,
package pins and the independent exact escrow controls. A cold build of all 602
v2.8 modules from source was completed on 3 December 2026: 8 h 45 m, 0 errors, no
`sorryAx`, standard axioms only (`docs/COLD_BUILD_2026-12-03.md`). The v2.9 tree (632
modules), the v2.10 tree (644 modules) and the v2.11 tree (650 modules, 0 warnings) were built from source in CI before release; see their release notes. Running it
yourself, with sufficient disk and memory, is separate:

```sh
lake exe cache get              # fetch the Mathlib build cache
lake build                      # build foundation and extension libraries
```

Continuous integration (`.github/workflows/ci.yml`) runs on every push to `main`:
the audit above, and a fresh `lake build` on a clean GitHub machine. The build log is
then checked by `scripts/check_build_log.py`: every audited declaration in the manifest
must appear with only `propext`, `Classical.choice` and `Quot.sound`, with no errors
and no `sorryAx`. A cold build can run longer than one job's six-hour limit; the job
saves its progress, and re-running it continues where it stopped.

- `GEOverlap.lean`: Stage-1 fixed-point core and warm-up module (historical seal preserved unchanged).
- `AXIOM_AUDIT.txt`: the GEOverlap axiom audit (its theorems: `[propext, Classical.choice, Quot.sound]`).
- `SEAL_GND.json`: historical foundations snapshot, not the latest gap ledger.
- `formal/`: accepted productive-ownership extension sources (Stages 183–249, 250–870 and 872–2040, and the complete core in the `CompleteLoop` files).
- `docs/stages/`: statement and limits of each stage from 250 on.
- `evidence/verification-manifest.json`: portable module/stage/hash inventory.
- `evidence/axioms/`: clean retained extension compiler/axiom logs.
- `tests/primary_escrow_controls.py`: independent exact specification controls,
  not a proof of implementation refinement or observed economic performance.
- `runtime/`: original-byte SQLite adapter, Lean transport and backend controls;
  portable launch helpers are separate from the kernel-checked proof core.
- `evidence/controls/connected_witness.json`: exact complete economic-example
  initial/final records and requests, with retained execution receipts.

## Author

Shehzad Ahmed. ORCID [0009-0007-3538-6811](https://orcid.org/0009-0007-3538-6811).

## Licence

MIT or Apache 2.0, at your choice. Twelve files with other people's Apache code are under Apache 2.0
only. See `LICENSE` and `NOTICE.md`.
