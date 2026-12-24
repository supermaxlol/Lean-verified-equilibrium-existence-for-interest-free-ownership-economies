# Release v2.36 -- 2026-12-24

The complete core: one interest-free ownership economy in which the whole
loop closes from primitives, with no last date and uncertain shocks.

1,995 Lean modules and 21,469 audited declarations. No `sorryAx`. Standard
axioms only. Release v2.35 had 1,618 modules and 14,799 declarations.
Work DOI, all versions: 10.5281/zenodo.23836096.

The loop runs from events to evidence, recognition, contracts, financing,
production, income, saving, ownership, governance and settlement, and back.

## The two theorems to cite

### 1. `CompleteLoopVoteTreeJoin.complete_no_last_date` (PROVED)

Take any levy rule whose levies cost at most a given share of output and which
lets repairs fail at most `k` times in a row. Let every shock be possible after
every history. Then there is an equilibrium with no last date in which:

- households plan consumption and claims against the risk, and cannot borrow;
- claims add up to capital at every date;
- people vote on who pays the levy and on new compute, and no decisive group
  gains from another choice;
- the loop holds at every history of shocks, a failed repair included;
- every use of output is named at every date;
- capital and compute stay between fixed bounds above zero.

With chosen hours the labour market clears too (`complete_hours`). Witnesses at
yearly numbers are `risk_witness` and `owner_risk_witness`. In the second, one
household owns all claims at the start and never works.

### 2. `CompleteLoopHoursVoteJoin.hours_loop` (PROVED)

The same loop when the vote on who pays the levy also changes how many hours
people work, and so changes output. The witnesses are `year_loop` and
`fast_witness`. The version with a last date is
`CompleteLoopHoursVoteTight.split_votes_tight`.

## Limits of the two theorems

Rules that are given, not voted on in these theorems:

- The levy's size follows a given rule. Its cost is bounded.
- The number of failed repairs in a row is bounded.
- Neither theorem covers an economy in which a lasting cost jump can happen,
  once running the institution costs something. Every shock can come again, and
  the bound on the levy then fails. Cost jumps
  that last are covered up to a last date
  (`CompleteLoopRepairSurge.votes_surge`). With no last date they are **OPEN**,
  with or without a reserve.
- The voting rule, its quota and the range of the split are given.
- What a unit of administration costs is given.

Conditions on people and technology:

- Curvature is above one, patience is below one, and some capital wears out
  but not all. Nobody borrows.
- Every household can work or starts with some claims. In the first theorem an
  owner who never works must also be impatient enough:
  `β (1 - δ) ^ (1 - σ) < 1`. This condition can't be dropped.
- In the second theorem every household can work. Owners who never work are not
  covered.
- In both theorems a group needs at least half of the votes to decide, and the
  weight of each vote moves continuously with the claims.
- In both theorems the largest levy on claims is below capital's share of
  output, and the largest levy on wages is below labour's share.
- In both theorems the institution starts viable.

In the second theorem two rules concern compute. Firms use at most what they
would want under the heaviest levy on wages, and nobody builds beyond that. The
rule on use never binds when compute is scarce at the start and wears out fast
enough (`CompleteLoopHoursVoteCut.split_votes`). Without that rule, and with
compute that wears out slowly, existence is **OPEN**.

How far the votes go. A voter judges one change at one date and takes what
others carry as given. A voting rule under which no group can decide is allowed,
and so is a levy that costs nothing, so what the votes do is shown by the
witnesses. Which split wins is not computed. Uniqueness is not
claimed in either theorem. The numbers in the witnesses are examples and are
not fitted to data.

## Further results on the core

- **Paying from measured output** (PROVED, `CompleteLoopWitness`): with a
  small error, at least one near reading and a recount when readings disagree,
  what is confirmed is never more than what was made. The recount is assumed
  to be near the truth. Income is still a share of true output.
- **The same rules for everyone** (PROVED, `CompleteLoopSameRules`): one set
  of numbers binds every household. Renaming the households changes nothing
  when the voting rule names nobody.
- **Proof of one's own history** (PROVED, `CompleteLoopOwnHistory`): a true
  record of a household's own dates fixes its claims, dues and income. That a
  record is true is not shown.
- **A floor and the right to leave** (PROVED, `CompleteLoopExitInfinite`,
  `CompleteLoopGroupExit`): income from work has a floor under every levy rule
  within the limits. One household, or a group that works, can take out its
  claims, and the economy goes on as long as somebody who stays carries claims.
  Those who leave keep working.
- **The smallest share** (`CompleteLoopLongShare`, `CompleteLoopAmendShare`):
  there is an exact test for when a share of claims grows from one date to the
  next. Two alike owners who never work keep the ratio of their claims. In a
  certain future with financing open, the less patient one's share goes to
  zero.
- **One outcome or many** (`CompleteLoopOneOutcome`): alike households that
  vote on who pays the levy can have a continuum of outcomes. There is exactly
  one when compute is never short, the split is fixed where it takes the same
  part of both incomes, and the floor on capacity is given.
- **Who guards the rules** (PROVED, `CompleteLoopAmendForever`,
  `CompleteLoopAmendSizeExact`, `CompleteLoopAmendGuard`): voters who compare
  whole economies and are patient enough do not vote to end the levy for good. On a
  ballot limited to sizes that keep financing open after a quiet date, the
  smallest such size stands unbeaten. These need labour in every household. The upper
  limit is covered on finite trees only.
- **Cost jumps with a reserve** (`CompleteLoopRepairReserveInfinite`): a
  reserve carries the loop through jumps that pass, with no bound on their
  number. The headline is PROVED. The file is PARTIAL, since jumps that last
  are not covered there.
- **A shock nobody forecast** (PARTIAL, `CompleteLoopSurpriseInfinite`): after
  any number of unforecast bills that each fit in the reserve, people can plan
  again with no last date. A surprise here is a bill. It destroys no capital.

## What fails (NEGATIVE)

- A household with neither labour nor claims leaves no vote equilibrium
  (`no_means_inf_NEGATIVE`).
- A patient owner who never works can leave no equilibrium with no last date,
  though every finite version has one (`patient_owner_NEGATIVE`).
- When compute wears out slowly and a repair fails at the first date, there is
  more compute at the next date than firms would want under the heaviest levy on
  wages. With the rule on use some of it stands idle. Without that rule firms may
  still want it all under a lighter levy (`slow_wear_NEGATIVE`).
- When everybody takes out all claims, the economy cannot go on
  (`all_leave_NEGATIVE`, `everybody_leaves_NEGATIVE`).
- With no bound on the error, a safe payer pays nothing
  (`unbounded_error_NEGATIVE`). With no recount, one bad reader stops every
  payment from output (`no_pause_NEGATIVE`). When all readings are wrong
  together, more can be confirmed than was made (`agree_wrong_NEGATIVE`).
- A voting rule that names a household breaks equal treatment
  (`named_rule_NEGATIVE`).
- Voters who look only at their own dues do not guard the levy. Put zero on
  the ballot and zero wins (`own_dues_NEGATIVE`, `zero_on_menu_NEGATIVE`).
- Cost surges that last and never end close financing under every levy rule
  (`endless_surge_NEGATIVE`).
- The smaller of two alike owners who never work never closes the gap
  (`no_vote_helps_NEGATIVE`).

## Still OPEN in the core

- Existence with idle compute without the rule on its use.
- The long-run share of households that work.
- Uniqueness when households differ, or when compute is short.
- The vote that changes hours, with owners who never work.
- Cost jumps that last, with no last date, with or without a reserve.
- Whether any real institution or economy meets the conditions. Nothing here
  is a calibration, a legal opinion or a Shariah ruling.

## Older parts of the core, kept as a record

The earlier single chain files stay in the library. Several of them leave part
of output without a receiver: compute's rent, part of the levy, or compute that
never wears out. Their headers now say so. The two theorems above close all
three.

The loop theorem on the Stage 1771 core also stays. With fixed capacity it is
PARTIAL (`endogenous_loop_closes_active_PARTIAL`), and settlement is its named
gap. With capacity that grows with capital it is PROVED under that capacity law
(`loop_closes_with_capacity_growth`). Household optimality, the level of the
saving weights and the joint fixed point are not claimed there.

## Stages 1785 to 2040 (all PARTIAL)

- 1785 to 1812: identification of the residuals, a constructive dated economy,
  and a policy layer. They carry a register of open meanings in `docs/roie/`.
- 1813 to 1880: records, evidence, access gates, appeals, separation of
  authority, institutional viability and endogenous government.
- 1881 to 1960: private verification and verifiable AI.
- 1961 to 2040: power architecture.

Proof of a computation is not proof of a fact. Material validity, normative
validity, legitimacy and empirical adequacy remain OPEN.

## Labels of the older capstones

Capstones 1656, 1665, 1716, 1728, 1758, 1769 and 1781 remain PARTIAL. The new
core stands beside them and does not discharge them. Their residual counts
remain 0 closed-conditional, 2 NEGATIVE-bounded and 10 PARTIAL.

Since v2.35 these labels, among others, went down to PARTIAL, each with its gap
named: Stages
400, 486, 498, 511, 531, 534, 580, 604, 612, 696, 713, 742, 747, 750, 796 and
798. No statement in them was changed for this.

## Changed statements since v2.35

- Stage 239 `endogenous_scale_firm_equilibrium` now also states each budget and
  utility maximisation within the box. This is stronger.
- Stages 1770 to 1772. The saving weight is now `β / (1 + β)`, from the log
  two-period problem. It was `c β` with a supplied `c`. The ownership successor
  is now an explicit stock and flow of issued shares, not a saving step.
- Stages 1186 and 1596 no longer return supplied data as a conclusion. The
  headline of 1596 is `general_reproductive_viability_bridge_PARTIAL`.
- Stage 1608 concludes a strictly positive stock, and its headline is renamed.
- Stage 1446 `replacement_shortfall_NEGATIVE` is now
  `replacement_shortfall_boundary_corollary`.
- Financing: a supplied issue rate is replaced by the equation that issuance
  pays for investment.
- NEGATIVEs of Stages 790, 797, 820, 918, 928, 1063 and 1394 are restated. Each
  drops one named hypothesis and keeps the rest.
- Renamed: `viabilitySlack` to `bufferSlack` in
  `PhysicalViabilityCharacterisation`, `claimOf` to `claimValueOf` in
  `ESCIntegratedSettlementEquilibrium`, `Admits` to `FormationAdmits` in
  `ForwardFormation`, and `ViableForever` to `KernelViableForever` in
  `FiniteHorizonEndogenousExistence`.
- Stage 1550 is now an alias of Stage 1477, which it duplicated.

The full working record is in `docs/release-notes/v2.36-change-log.md`. Witness
and NEGATIVE theorems were added to many older stages. Many still have none.
The labels audit is in `docs/audit/`.

## Licence

This release is available under the MIT License or the Apache License 2.0, at
the reader's choice. Twelve files contain other people's Apache code and are
under Apache 2.0 only. `LICENSE` lists them and `NOTICE.md` credits their
sources. In v2.35 the licence file named MIT and many file headers named
Apache 2.0. The licence file now covers both.

## How to check it

Run `lake build` for a fresh build, then `python3 scripts/verify_release.py`
for the evidence. The toolchain is Lean 4.35.0. The statement and limits of
each core file are in its header and in `docs/stages/`.
