# Release v2.37 -- 2026-12-25

The complete core with exact notes, five further answers about it, and answers
to gaps of the older stages, many of them in part.

2,024 Lean modules and 21,811 audited declarations. No `sorryAx`. Standard
axioms only. Release v2.36 had 1,995 modules and 21,469 declarations.
Work DOI, all versions: 10.5281/zenodo.23836096. Version 2.36 is on GitHub only.
On Zenodo this version follows v2.35.

The loop runs from events to evidence, recognition, contracts, financing,
production, income, saving, ownership, governance and settlement, and back.

## What is corrected

The notes of v2.36 said more than the theorems do in several places. No theorem,
proof or label changed. The main ones:

- **Leaving.** The v2.36 notes say that one household can take out its claims and
  the economy goes on. That is false for a household that never works. What is
  proved is below, under "A floor and the right to leave".
- **The cost of work.** The first theorem takes it as given. The notes did not say
  so. With chosen hours it is proved to be the real cost.
- **What a ballot is.** Each one changes one date's split, or one date's
  investment, with later returns taken as given.
- **Conditions left out.** They are now named for the less patient owner, for
  swapping names, for one outcome, for the guards of the levy, and for reserves
  and surprises.

The v2.36 notes on the main branch have the same corrections.

## The two theorems to cite

### 1. `CompleteLoopVoteTreeJoin.complete_no_last_date` (PROVED)

Take any levy rule whose levies cost at most a given share of output and which
lets repairs fail at most `k` times in a row. Let every shock be possible after
every history. Then there is an equilibrium with no last date in which:

- households plan consumption and claims against the risk, and cannot borrow;
- claims add up to capital at every date;
- people vote on who pays the levy and on new compute. No decisive group gains
  from another split of the levy at one date, or from another investment at one
  date, when later returns are taken as given;
- the loop holds at every history of shocks, a failed repair included;
- every use of output is named at every date;
- capital and compute stay between fixed bounds above zero.

The conditions on people, technology and the voting rule are collected in
`VoteBase`. One of them is about the cost of work. The theorem takes that cost as
given, and asks that the costs of all households add up to what is left of
output after capital, compute and net pay (`VoteBase.work_sum`). With chosen hours
it is proved to be the real cost of the hours that households choose
(`CompleteLoopVoteTreeRange.hours_work`), and the labour market clears
(`complete_hours`). With fixed hours the cost is zero.

Witnesses at yearly numbers are `risk_witness` and `owner_risk_witness`. Both have
chosen hours. In the second, one household owns all claims at the start and never
works.

### 2. `CompleteLoopHoursVoteJoin.hours_loop` (PROVED)

The same loop when the vote on who pays the levy also changes how many hours
people work, and so changes output. The witnesses are `year_loop`,
`fast_witness` and, new here, `owner_loop`, where an owner who never works votes too.
The version with a last date is `CompleteLoopHoursVoteTight.split_votes_tight`.
It covers such owners too since this release.

## Limits of the two theorems

Rules that are given, not voted on in these theorems:

- The levy's size follows a given rule. Its cost is bounded.
- The number of failed repairs in a row is bounded.
- Neither theorem covers an economy in which a lasting jump in costs can happen,
  once running the institution costs something. A separate theorem does, for the
  vote that leaves hours alone. It is the first of the five answers below.
- The voting rule, its quota and the range of the split are given.
- What a unit of administration costs is given.

Conditions on people and technology:

- Curvature is above one, patience is below one, and some capital wears out
  but not all. Nobody borrows.
- Every household can work or starts with some claims. An owner who never works
  must also be impatient enough: `β (1 - δ) ^ (1 - σ) < 1`. In the first theorem
  this condition can't be dropped.
- A group needs at least half of the votes to decide, and the weight of each vote
  moves continuously with the claims.
- The largest levy on claims is below capital's share of output, and the largest
  levy on wages is below labour's share.
- The institution starts viable.

In the second theorem two rules concern compute. Firms use at most what they
would want under the heaviest levy on wages, and nobody builds beyond that. The
rule on use never binds when compute is scarce at the start and wears out fast
enough (`CompleteLoopHoursVoteCut.split_votes`).

How far the votes go. A voter judges one change at one date and takes later
returns and what others carry as given. A voting rule under which no group can
decide is allowed, and so is a levy that costs nothing, so what the votes do is
shown by the witnesses. Which split wins is not computed. Uniqueness is not
claimed in either theorem. The numbers in the witnesses are examples and are
not fitted to data.

## New since v2.36: five answers about the core

1. **Jumps in costs that last, with no last date** (PROVED,
   `CompleteLoopRepairLasting.lasting_no_last_date`). Along each history costs jump
   for good at most `N` times, and each jump doubles them. Jumps that pass may
   come at every date. Each fits in the reserve, and none comes on the date of a
   cut. The levy at the highest cost still fits under its bound. Then the loop has
   an equilibrium with every use of output named. What a shock brings may depend
   on the history. It has to, since a state that always brings a lasting jump
   brings any number of them (`fixed_jump_NEGATIVE`). This is not joined to the
   vote that changes hours.
2. **Owners who never work, in the vote that changes hours** (PROVED,
   `hours_loop`, `owner_loop`). They start with some claims and are impatient
   enough. A household with neither work nor claims leaves no vote equilibrium
   (`no_means_hours_NEGATIVE`).
3. **The long-run share of a household that works** (PROVED for a certain future,
   `CompleteLoopLongShareWorkers`). With financing open and one curvature, a less
   patient household that works holds no claims at dates that never stop coming.
   With equal patience, a first division of claims can last for ever, so labour,
   patience and curvature do not settle the share (`share_not_settled_NEGATIVE`).
   With real risk the share is **OPEN**. There it is proved only that two households
   with the same patience and curvature, one `t` times the size of the other in
   labour and first claims, keep that ratio (`CompleteLoopLongShare.scaled_ratio`).
4. **One outcome or many, when people differ or compute is short**
   (`CompleteLoopOutcomes`). Both parts hold under the conditions of `VoteBase` and
   `InfOK`. In the first, a household that never works must also be impatient enough.
   - Many (PROVED). One economy, with one floor on compute and one band, has an
     outcome for every split of the levy between claims and wages. This holds when no
     group short of everybody can carry a change (`unanimity_many`). It also holds
     when neither those who work nor the owners who never work carry the vote alone,
     if those who work are of one kind: one patience, one curvature, and first claims
     in proportion to their labour (`even_vote_many`). A split shares the levy
     between claims and wages, not between persons. Workers who save hold claims
     later. When every member of some decisive group would owe less under another
     split, the plans are no outcome (`split_moves_NEGATIVE`).
   - One (PROVED). Compute may be short. Take households in proportion, financing
     open at every node, and technology for which the return on capital still falls
     when capital rises. Two outcomes with the same floor, in the same band, with the
     same split and the same compute at every node, have the same claims, capital and
     consumption (`same_compute_same_outcome`). The voted share of investment is not
     claimed to be the same.
5. **The rule on idle compute can't be dropped** (NEGATIVE,
   `CompleteLoopHoursNoRule.no_rule_NEGATIVE`). One economy meets the other conditions
   of the second theorem. Without the rule on the use of compute it has no
   equilibrium in which investment is paid from the rent and compute keeps its
   floor. With no floor it has none at all (`no_rule_no_floor_NEGATIVE`). With the rule
   it has one that pays for its compute that way (`rule_restores`). Its numbers are
   chosen to be exact and are not yearly. Whether it can happen at yearly numbers is
   **OPEN**.

## New since v2.36: the older stages

Twenty-five new files stand beside the older capstones and Stages 1785 to 2040.
`docs/OLDER_GAPS.csv` lists all 411 gaps that those stages name:

- 69 are settled by a theorem or a counterexample;
- 178 are settled in part, and the file says what is missing;
- 11 were joined by later stages;
- 152 need data, law or a judgement, and no proof can settle them;
- 1 is open: people born at each date.

No older statement or label changes. Those stages stay PARTIAL. The files with the
most reach:

- `CoreJointTuple` derives from the core what the older capstones took as given: the
  price of compute, the share saved, each household's saving fraction, income from
  claims, ballot weights, and risk with partial wear. Other points are settled in
  part. Any first capital is allowed, but the institution has to be in order at the
  start. The use of retained rent is voted, within given ranges. The levy rule and
  the voting rule stay given.
- `CoreMargins` has values at the margin, corners included. At closed nodes only
  one side is proved.
- `CoreFirms` has firms that take prices as given and make no profit, and sectors
  joined by fixed value shares. Fixed costs and a least size are not covered.
- `CoreAtTheEdges` answers questions beside the core, not inside it: a bank that
  promises interest, a crowd of small households, a stock of carbon, a rule that
  gives every share a floor.
- `PrivateProofNoAssumption` has a private proof in three moves that rests on no
  unproved assumption, for a sealed number above a threshold.
  `PrivateProofsForStages` does it for any condition on finitely many bits. The
  proofs are conversations, and the second kind is long. That a seal is firm is an
  assumption.
- `ManyAtATime`, `InstitutionStaysIn`, `PowerFromCore`, `PowerFromLaw` and
  `AuthorityFromTies` prove for any number, or from the core or the law, what the
  stages prove for one case or take as given.
- Several older tests are too weak, and counterexamples show where. Five older
  files say so in a comment: Stages 1883, 1891, 1926, 1990 and 1996.

## Further results on the core

- **Paying from measured output** (PROVED, `CompleteLoopWitness`): with a
  small error, at least one near reading and a recount when readings disagree,
  what is confirmed is never more than what was made. The recount is assumed
  to be near the truth. Income is still a share of true output.
- **The same rules for everyone** (PROVED, `CompleteLoopSameRules`): one set
  of numbers binds every household. When the voting rule names nobody, the
  households can swap names, each taking all its data along, and the result is
  still an equilibrium. Swapping names without the data is not covered.
- **Proof of one's own history** (PROVED, `CompleteLoopOwnHistory`): a true
  record of a household's own dates fixes its claims, dues and income. That a
  record is true is not shown.
- **A floor and the right to leave** (PROVED, `CompleteLoopExitInfinite`,
  `CompleteLoopGroupExit`): income from work has a floor under every levy rule
  within the limits. There are two results on leaving.
  - One household can stop holding claims at any date, at the returns and
    incomes of the equilibrium (`exit_no_last_date`). This is about its own plan.
    It does not say what the economy does afterwards. If the household works, it
    consumes a positive amount at every later date. If it never works, it has
    nothing after the date it leaves.
  - A group can take out all its claims, and the economy goes on with new returns,
    wages and votes (`group_exit`). Everybody in the group must work. Everybody
    who stays must work or carry claims, and somebody who stays must carry
    claims. Those who leave keep working.
- **Owners who never work, in the long run** (`CompleteLoopLongShare`): two of
  them with the same patience and the same curvature keep the ratio of their
  claims. In a certain future with financing open, and with the same curvature,
  the share of the less patient one goes to zero.
- **One outcome or many, households in proportion** (`CompleteLoopOneOutcome`):
  households are in proportion when they have one patience and one curvature, and
  each starts with the same part of all claims as of all labour. When they vote on
  who pays the levy there can be a continuum of outcomes. Any two outcomes have the
  same claims, capital, capacity and consumption when compute is never short, the
  floor on capacity is given, output lies under its tangent, and the split is fixed
  where the levy takes the same part of both incomes, or there is no levy
  (`one_outcome`).
- **Who guards the rules** (PROVED, `CompleteLoopAmendForever`,
  `CompleteLoopAmendSizeExact`, `CompleteLoopAmendGuard`): there are three results.
  - Ending the levy for good. The motion does not carry at any date when the
    institution's stock is below two administrations, among voters who compare
    whole economies (`voters_guard_the_limit`). Households that are not patient
    enough must not be decisive there. The economy after the motion is any one
    whose capital stays above zero.
  - The size of the levy. Take the simple majority rule and the tight levy, and
    voters who look at their own dues. On a ballot of sizes that keep financing
    open after a quiet date, the smallest such size stands unbeaten
    (`size_exact_equilibrium`).
  - The upper limit. A motion that lowers nobody's dues at any date, and opens no
    shut gate, never carries (`raise_never_carries`). This needs a quota of a half
    or more. It is proved for finite trees only.

  The first two need labour in every household, and no shock that raises the cost
  of administration for good.
- **A shock nobody forecast** (PARTIAL, `CompleteLoopSurpriseInfinite`): after
  any number of unforecast bills, people can plan again with no last date. Each
  unforecast bill has to fit in the reserve together with the bill planned for
  that date, and may not come on the date of a cut. People start inside a given
  band. The shocks planned for afterwards have to pass and fit in the reserve too.
  A surprise here is a bill. It destroys no capital.

## What fails (NEGATIVE)

Besides those named above:

- A household with neither labour nor claims leaves no vote equilibrium
  (`no_means_inf_NEGATIVE`).
- A patient owner who never works can leave no equilibrium with no last date,
  though every finite version has one (`patient_owner_NEGATIVE`).
- When everybody takes out all claims, the economy cannot go on
  (`all_leave_NEGATIVE`, `everybody_leaves_NEGATIVE`). When a household that never
  works takes out its claims, there is no equilibrium with it
  (`idle_leave_NEGATIVE`).
- With no bound on the error, a safe payer pays nothing
  (`unbounded_error_NEGATIVE`). With no recount and two readers, one exact and one
  that reads zero, a safe payer pays nothing from output when nobody knows which
  reader is right (`no_pause_NEGATIVE`). When all readings are wrong together, more
  can be confirmed than was made (`agree_wrong_NEGATIVE`).
- A voting rule that names a household breaks equal treatment
  (`named_rule_NEGATIVE`).
- Voters who look only at their own dues do not guard the levy. A household that
  owes part of the levy, and that shut financing does not hold back, gains from
  ending it (`own_dues_NEGATIVE`). That is about one household, not about a vote
  that carries. Zero does win a vote when it is on the ballot for the size of the
  levy (`zero_on_menu_NEGATIVE`). That one is for the simple majority rule and the
  tight levy, with labour in every household.
- Cost surges that last and never end close financing under every levy rule
  (`endless_surge_NEGATIVE`).

## Still OPEN in the core

- Whether the rule on idle compute is needed at yearly numbers.
- The long-run share of households that work, when risk is real.
- Whether the vote on new compute can end in two ways. Whether there is one outcome
  when people differ and the split is fixed. Short compute where financing closes.
- Lasting jumps in costs together with the vote that changes hours.
- People born at each date.
- Whether any real institution or economy meets the conditions. Nothing here
  is a calibration, a legal opinion or a Shariah ruling.

## Older capstones, and what changed since v2.35

Capstones 1656, 1665, 1716, 1728, 1758, 1769 and 1781 remain PARTIAL. The core
stands beside them and does not discharge them. Their residual counts remain 0
closed-conditional, 2 NEGATIVE-bounded and 10 PARTIAL. Stages 1785 to 2040 are all
PARTIAL. Proof of a computation is not proof of a fact. Material validity,
normative validity, legitimacy and empirical adequacy remain OPEN.

The older single chain files of the core stay in the library as a record. Their
headers say where output has no receiver.

The labels that went down, the statements that changed since v2.35 and the change
of licence are listed in `docs/RELEASE_NOTES_2026-12-24_v2.36.md`. No earlier
result was removed since v2.36. Some core theorems now cover more: `hours_loop`
covers owners who never work, and `one_outcome` covers households of different sizes
in proportion.

## Licence

This release is available under the MIT License or the Apache License 2.0, at
the reader's choice. Twelve files contain other people's Apache code and are
under Apache 2.0 only. `LICENSE` lists them and `NOTICE.md` credits their
sources.

## How to check it

Run `lake build` for a fresh build, then `python3 scripts/verify_release.py`
for the evidence. The toolchain is Lean 4.35.0. The statement and limits of
each core file are in its header. The main ones also have a page in
`docs/stages/`, named `LOOP_` and the file's name. The files beside the older stages
have pages named `OLDER_`.
