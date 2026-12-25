# Core map: what the no-last-date theorems join, and what they do not

Base: main at `598139ba`. Rows are the main theorems in `formal/Core*.lean` and
`formal/CompleteLoop*.lean` that prove an equilibrium, or a loop, with no last
date (an infinite tree of histories, or an infinite dated path). There are
38 rows. One row is one theorem, not one file.

This is a map of those theorems only. It is not a claim about the whole
library. Theorems that read a property from an equilibrium that is assumed to
exist, NEGATIVE theorems on their own, witnesses, finite-tree versions,
one-node lemmas, and instances that are special cases of a row are not rows.
Examples left out for that reason: `CompleteLoopVoteTreeJoin.complete_hours`
(chosen hours read from a complete equilibrium that is assumed),
`CompleteLoopExitInfinite`, `CompleteLoopGroupExit`, `CompleteLoopLongShare`,
`CompleteLoopLongShareRisk`, `CompleteLoopLongShareWorkers`,
`CompleteLoopSameRules`, `CompleteLoopWitness`, `CompleteLoopHonestReader`,
`CompleteLoopWhoKeeps`, `CompleteLoopPlanUnique`,
`CompleteLoopPatientOwner.patient_owner_NEGATIVE`,
`CompleteLoopHoursNoRule.no_rule_NEGATIVE`, and
`CoreShortLives.short_lives_NEGATIVE`. A pair listed as never joined below is
never joined in a row of this table. It may still be joined in a reading
theorem, a witness, or a finite version.

## The three values

- **yes**: the feature is in the economy whose equilibrium the theorem proves,
  and the conclusion states it, at every node or on the whole path. For
  owners who never work, yes means the statement allows and covers such a
  household; it does not mean one must exist. For growth, yes means the
  economy grows in the conclusion; the steady rate itself is given, as
  technology and patience are given.
- **assumed**: the feature is present only in a supplied rule, path, value or
  condition, or only in part. The theorem does not prove that part. Examples:
  a levy rule that is given rather than chosen, a split that is held at one
  value or drawn by lot, closures that are given in `InfOK` rather than
  produced by a failed repair, compute capacity that is fixed rather than
  built and paid for from rent, and a cost of work that is supplied
  (`VData.work`) where chosen hours are not stated.
- **no**: the feature is absent, is fixed to the trivial case, or is excluded
  by the hypotheses. Examples: one final good, one capital stock, hours
  fixed with `work = 0`, every household required to have some labour, and
  labour, ballot limits and voting rule the same at every node
  (`VInf.Plain`).

## The columns

- **many goods**: goods that differ, with unlike tastes and unlike baskets
  (`CoreGoods`). Sectors whose goods all go into one final good are no.
- **named stocks**: a named stock of capital for each sector, owned stock by
  stock (`CoreSectors`). A sector's part of one freely moving basket of
  capital is no.
- **growth**: skill, families or capital grow in levels, with no last date
  (`CoreGrowth`).
- **families**: people are born and die inside families, and claims pass
  inside the family (`CoreFamilies`). Families that only grow at a steady
  rate, with no named births and deaths, are assumed.
- **newcomers**: a person with no family in the economy joins with work and
  no claims (`CoreNewcomers`).
- **wear from use**: a stock wears faster because it is used harder, so
  stocks wear at unlike rates (`CoreWear`). The common rate of wear with age
  is no.
- **damage to one stock**: a shock damages one named stock and leaves the
  others whole, and who pays is named (`CoreHits`).
- **chosen hours**: households choose their hours in the equilibrium, and
  the labour market clears at those hours.
- **votes**: a vote in the equilibrium, on the split, on investment, on the
  size of the levy, or on the rules, that no decisive group can beat.
- **split**: the vote sets how the levy is split between claims and wages.
  A split held at one value, or drawn by lot, is assumed. Dues set by a
  given share, with no ballot, are assumed.
- **compute**: compute capacity, its rent and new compute built from the
  rent are in the equilibrium. Capacity that is fixed, free or given is
  assumed.
- **rules chosen**: people choose or amend the voting rule, the ballot, the
  levy rule, the reserve, or the size of the levy. A rule that is given is
  assumed.
- **failing repairs**: a repair can fail, financing closes, and the loop
  goes on, with closures bounded in a row. Closures given in `InfOK`, with
  no institution producing them, are assumed.
- **lasting jumps**: jumps in the cost of administration that last, at most
  `N` along each history, with a reserve. Jumps that pass are no.
- **old loans**: loans from before the first date are in the theorem and are
  settled, paid in part, or written off. Loans that appear only in the
  no-equilibrium leg are assumed.
- **owners never work**: a household with no labour, living from claims, is
  allowed and covered, under the patience condition where the theorem needs
  it. Every household required to work is no.
- **data by node**: labour, the limits of the ballot on the split, or the
  voting rule may differ by node (`CompleteLoopVoteTree.NodeData`), so they
  may follow what has happened. Only some of the three differing is assumed.
  The same data at every node is no.

## Counts

| column | yes | assumed | no |
| --- | ---: | ---: | ---: |
| many goods | 1 | 0 | 37 |
| named stocks | 4 | 0 | 34 |
| growth | 2 | 0 | 36 |
| families | 2 | 1 | 35 |
| newcomers | 1 | 0 | 37 |
| wear from use | 1 | 0 | 37 |
| damage to one stock | 1 | 0 | 37 |
| chosen hours | 8 | 19 | 11 |
| votes | 32 | 0 | 6 |
| split | 29 | 8 | 1 |
| compute | 32 | 6 | 0 |
| rules chosen | 6 | 31 | 1 |
| failing repairs | 24 | 13 | 1 |
| lasting jumps | 3 | 0 | 35 |
| old loans | 2 | 1 | 35 |
| owners never work | 29 | 1 | 8 |
| data by node | 7 | 2 | 29 |

## The table

| theorem | many goods | named stocks | growth | families | newcomers | wear from use | damage to one stock | chosen hours | votes | split | compute | rules chosen | failing repairs | lasting jumps | old loans | owners never work | data by node |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `CoreGoods.goods_loop` | yes | no | no | no | no | no | no | no | yes | yes | yes | assumed | yes | no | no | yes | no |
| `CoreSectors.sector_loop` | no | yes | no | no | no | no | no | no | yes | yes | yes | assumed | yes | no | no | yes | no |
| `CoreWear.wear_loop` | no | yes | no | no | no | yes | no | no | yes | yes | yes | assumed | yes | no | no | yes | no |
| `CoreHits.hit_loop` | no | yes | no | no | no | no | yes | no | yes | yes | yes | assumed | yes | no | no | yes | yes |
| `CoreGrowth.growing_loop` | no | no | yes | assumed | no | no | no | no | yes | yes | yes | assumed | yes | no | no | yes | no |
| `CoreFamilies.families_loop` | no | no | no | yes | no | no | no | assumed | yes | yes | yes | assumed | yes | no | no | yes | no |
| `CoreNewcomers.births_loop` | no | no | no | no | yes | no | no | assumed | yes | yes | yes | assumed | yes | no | no | yes | yes |
| `CoreOneEconomy.one_economy` | no | yes | yes | yes | no | no | no | no | yes | yes | yes | assumed | yes | no | no | yes | no |
| `CoreByPlace.by_place` | no | no | no | no | no | no | no | assumed | yes | yes | yes | assumed | yes | no | no | yes | yes |
| `CompleteLoopVoteTreeCut.vote_equilibrium_no_last_date` | no | no | no | no | no | no | no | assumed | yes | yes | yes | assumed | assumed | no | no | yes | yes |
| `CompleteLoopVoteTreeJoin.complete_no_last_date` | no | no | no | no | no | no | no | assumed | yes | yes | yes | assumed | yes | no | no | yes | no |
| `CompleteLoopHoursVoteJoin.hours_loop` | no | no | no | no | no | no | no | yes | yes | yes | yes | assumed | yes | no | no | yes | no |
| `CompleteLoopHoursVoteCut.idle_votes` | no | no | no | no | no | no | no | yes | yes | yes | yes | assumed | assumed | no | no | yes | yes |
| `CompleteLoopHoursVoteCut.split_votes` | no | no | no | no | no | no | no | yes | yes | yes | yes | assumed | assumed | no | no | yes | assumed |
| `CompleteLoopHoursVoteLasting.lasting_hours_loop` | no | no | no | no | no | no | no | yes | yes | yes | yes | assumed | yes | yes | no | yes | no |
| `CompleteLoopRepairLasting.lasting_no_last_date` | no | no | no | no | no | no | no | assumed | yes | yes | yes | assumed | yes | yes | no | yes | no |
| `CompleteLoopRepairReserveInfinite.reserve_no_last_date` | no | no | no | no | no | no | no | assumed | yes | yes | yes | assumed | yes | no | no | yes | no |
| `CompleteLoopSurpriseInfinite.replan_no_last_date` | no | no | no | no | no | no | no | assumed | yes | yes | yes | assumed | yes | no | no | yes | no |
| `CompleteLoopConstitution.charter_stands` | no | no | no | no | no | no | no | assumed | yes | yes | yes | yes | yes | no | no | yes | no |
| `CompleteLoopConstitutionHours.package_stands` | no | no | no | no | no | no | no | yes | yes | yes | yes | yes | yes | yes | no | yes | no |
| `CompleteLoopAmendForever.voters_guard_the_limit` | no | no | no | no | no | no | no | assumed | yes | yes | yes | yes | yes | no | no | no | no |
| `CompleteLoopAmendSize.levy_size_equilibrium` | no | no | no | no | no | no | no | assumed | yes | yes | yes | yes | yes | no | no | no | no |
| `CompleteLoopAmendSizeExact.size_exact_equilibrium` | no | no | no | no | no | no | no | assumed | yes | yes | yes | yes | yes | no | no | no | no |
| `CompleteLoopAmendSizeHours.size_hours_equilibrium` | no | no | no | no | no | no | no | yes | yes | yes | yes | yes | yes | no | no | yes | no |
| `CompleteLoopGrant.grant_no_last_date` | no | no | no | no | no | no | no | assumed | yes | yes | yes | assumed | yes | no | no | yes | no |
| `CompleteLoopLot.lot_split` | no | no | no | no | no | no | no | assumed | yes | assumed | yes | assumed | assumed | no | no | yes | no |
| `CompleteLoopOutcomes.unanimity_many` | no | no | no | no | no | no | no | assumed | yes | assumed | yes | assumed | assumed | no | no | yes | no |
| `CompleteLoopOneOutcome.several_outcomes` | no | no | no | no | no | no | no | assumed | yes | assumed | yes | assumed | assumed | no | no | no | no |
| `CompleteLoopOutOfOrder.start_out_of_order` | no | no | no | no | no | no | no | assumed | yes | yes | yes | assumed | assumed | no | no | yes | no |
| `CompleteLoopMissedPayments.settled_loop` | no | no | no | no | no | no | no | assumed | yes | yes | yes | assumed | assumed | no | yes | yes | yes |
| `CompleteLoopDebtToOwnership.path_loop` | no | no | no | no | no | no | no | no | yes | yes | yes | assumed | assumed | no | yes | yes | assumed |
| `CompleteLoopDebtOverhang.as_ownership (+ too_much_debt)` | no | no | no | no | no | no | no | assumed | yes | yes | yes | assumed | assumed | no | assumed | yes | yes |
| `CompleteLoopRepairInfinite.infinite_bounded` | no | no | no | no | no | no | no | no | no | assumed | assumed | assumed | yes | no | no | no | no |
| `CompleteLoopRepairHours.hours_bounded` | no | no | no | no | no | no | no | yes | no | assumed | assumed | assumed | yes | no | no | no | no |
| `CompleteLoopHoursInfinite.hours_infinite` | no | no | no | no | no | no | no | yes | no | assumed | assumed | assumed | assumed | no | no | no | no |
| `CompleteLoopTreeProductionInfinite.production_infinite` | no | no | no | no | no | no | no | no | no | assumed | assumed | assumed | assumed | no | no | no | no |
| `CompleteLoopCRRAInfinite.crra_infinite_equilibrium` | no | no | no | no | no | no | no | no | no | no | assumed | no | no | no | no | assumed | no |
| `CompleteLoopOneChain.one_chain_milestone` | no | no | no | no | no | no | no | no | no | assumed | assumed | assumed | assumed | no | no | yes | no |

## Pairs never joined

There are 136 pairs of columns. In these 38 rows, 82 pairs are
joined with yes in both columns in at least one row, and 54 pairs are
never joined that way. The 54 pairs are listed below, grouped by the
first column. Where a pair does occur with one side only assumed, that is
said, with the number of such rows. Where nothing is said, the pair does not
occur even with an assumed.

- **many goods** with: named stocks, growth, families, newcomers, wear from use, damage to one stock, chosen hours, rules chosen (together only with an assumed, in 1 row), lasting jumps, old loans, data by node.
- **named stocks** with: newcomers, chosen hours, rules chosen (together only with an assumed, in 4 rows), lasting jumps, old loans.
- **growth** with: newcomers, wear from use, damage to one stock, chosen hours, rules chosen (together only with an assumed, in 2 rows), lasting jumps, old loans, data by node.
- **families** with: newcomers, wear from use, damage to one stock, chosen hours (together only with an assumed, in 1 row), rules chosen (together only with an assumed, in 3 rows), lasting jumps, old loans, data by node.
- **newcomers** with: wear from use, damage to one stock, chosen hours (together only with an assumed, in 1 row), rules chosen (together only with an assumed, in 1 row), lasting jumps, old loans.
- **wear from use** with: damage to one stock, chosen hours, rules chosen (together only with an assumed, in 1 row), lasting jumps, old loans, data by node.
- **damage to one stock** with: chosen hours, rules chosen (together only with an assumed, in 1 row), lasting jumps, old loans.
- **chosen hours** with: old loans (together only with an assumed, in 2 rows).
- **rules chosen** with: old loans (together only with an assumed, in 3 rows), data by node (together only with an assumed, in 9 rows).
- **failing repairs** with: old loans (together only with an assumed, in 3 rows).
- **lasting jumps** with: old loans, data by node.

Read plainly, the table says three things.

1. The seven features that came last — many goods, named stocks, growth,
   families, newcomers, wear from use, and damage to one stock — are joined
   to the core's votes, split, compute, failing repairs and owners who never
   work, but hardly to each other. The one join among them beyond a single
   feature is `CoreOneEconomy.one_economy`: named stocks, growth and
   families in one economy. Many goods are joined to none of the other six.
   Wear from use and damage to one stock are not joined to each other.
   Newcomers are joined to none of the other six. None of the seven is
   joined to chosen hours, to rules chosen, to lasting jumps, or to old
   loans. Only damage to one stock and newcomers are joined to data by node.
2. Chosen hours, rules chosen, lasting jumps and data by node are joined to
   each other in part: chosen hours with rules chosen
   (`CompleteLoopConstitutionHours.package_stands`,
   `CompleteLoopAmendSizeHours.size_hours_equilibrium`), chosen hours with
   lasting jumps (`CompleteLoopHoursVoteLasting.lasting_hours_loop`,
   `CompleteLoopConstitutionHours.package_stands`), rules chosen with
   lasting jumps (`CompleteLoopConstitutionHours.package_stands`), and
   chosen hours with data by node
   (`CompleteLoopHoursVoteCut.idle_votes`). Rules chosen with data by node,
   and lasting jumps with data by node, are never joined.
3. Old loans are the least joined column that has a yes. They are joined to
   votes, the split, compute, owners who never work, and, in
   `CompleteLoopMissedPayments.settled_loop`, data by node. They are never
   joined to chosen hours, to rules chosen, to failing repairs as a proved
   institution rather than given closures, or to lasting jumps.

## Notes on single rows

- `CoreGoods.goods_loop` states many goods for every goods network that
  meets `GoodsReg` and `Mix`, after the equilibrium is found. `Mix` is a
  condition, and hours are fixed there. Capital is one basket that moves
  between sectors, so named stocks are no.
- `CoreSectors.sector_loop`, `CoreWear.wear_loop` and `CoreHits.hit_loop`
  have goods that all go into one final good, so many goods are no. In
  `CoreWear` the part of wear that comes with age is still one rate for all
  stocks. In `CoreHits` damage is mended the same date and paid by all who
  hold claims, with the split saying how much falls on work; a stock lost
  and not rebuilt is not in it. `CoreHits.hit_loop` and
  `CoreNewcomers.births_loop` carry labour, ballot limits and voting rule by
  node, so data by node is yes there.
- `CoreGrowth.growing_loop` has families assumed, not yes: families grow at
  a steady rate and new members have their part, but no person is born or
  dies by name. Hours are fixed.
- `CoreFamilies.families_loop` and `CoreNewcomers.births_loop` have chosen
  hours assumed: the cost of work is supplied in `VData.work` and no chosen
  hours are stated. The same holds for `CoreByPlace.by_place`.
- `CompleteLoopVoteTreeCut.vote_equilibrium_no_last_date` is the vote
  equilibrium on its own, for any `VInf` economy within `NodeData`, so data
  by node is yes and failing repairs are assumed: closures are given in
  `InfOK`. `CompleteLoopVoteTreeJoin.complete_no_last_date` joins it to the
  institution, so failing repairs are yes there, but labour, ballot limits
  and voting rule are the same at every node, so data by node is no.
- `CompleteLoopHoursVoteCut.idle_votes` holds for any `VInf` economy with
  the given data, so data by node is yes. In `split_votes` labour is the
  same at every node, so data by node is assumed. `hours_loop` states the
  loop with the institution and the accounts; its data are the same at every
  node.
- `CompleteLoopSurpriseInfinite.replan_no_last_date` is PARTIAL in its file,
  for the limits named there. It is a row because it proves the loop again
  with no last date after unforecast bills that fit in the reserve. Lasting
  jumps are no there: future planned bills satisfy `Passing`.
- `CompleteLoopConstitution.charter_stands` chooses the voting rule, the
  range of the split and the levy rule once, before the first date.
  `CompleteLoopConstitutionHours.package_stands` chooses the voting rule,
  the range of the split and the reserve, where the vote moves hours and
  jumps that last come. Changing the rule at a later date is in neither.
- `CompleteLoopAmendForever.voters_guard_the_limit`,
  `CompleteLoopAmendSize.levy_size_equilibrium` and
  `CompleteLoopAmendSizeExact.size_exact_equilibrium` need every household
  to have some labour, so owners who never work are no.
  `CompleteLoopAmendSizeHours.size_hours_equilibrium` does not.
- `CompleteLoopLot.lot_split` and `CompleteLoopOutcomes.unanimity_many`
  prove an equilibrium for every split on the ballot, with that split at
  every node. The split is therefore assumed, not chosen by the vote in the
  equilibrium. The same holds for
  `CompleteLoopOneOutcome.several_outcomes`, where households are in
  proportion, so an owner who never works and holds claims is no.
- `CompleteLoopOutOfOrder.start_out_of_order` leaves out shocks that take
  the stock or raise the cost, so failing repairs are assumed. The change of
  charter in `voters_refound` is a separate result in that file and is not
  this row, so rules chosen are assumed here.
- `CompleteLoopMissedPayments.settled_loop` settles loans of any size that
  fall due at the first date, then proves the vote equilibrium. It holds for
  any `VInf` economy, so data by node is yes.
  `CompleteLoopDebtToOwnership.path_loop` pays part of wages up to a date
  and writes off the rest; hours are fixed there, and the incomes on the
  path are data by node while the ballot and rule are not, so data by node
  is assumed. In `CompleteLoopDebtOverhang`, `as_ownership` proves the
  equilibrium with ownership in place of the debts and `too_much_debt`
  proves there is none with the debts paid in full, so old loans are
  assumed in that row.
- The last six rows are the dated and pre-vote theorems. Compute is assumed
  in them: capacity is fixed or given, and no vote builds new compute from
  the rent. `CompleteLoopCRRAInfinite.crra_infinite_equilibrium` has owners
  assumed: it is about owners saving at the equilibrium returns, with no
  labour market stated. `CompleteLoopOneChain.one_chain_milestone` allows a
  household with no labour, so owners who never work are yes there.

## What this map does not say

A no in this table is not a claim that the feature cannot be joined, and a
yes is not a claim that it is joined without conditions. Every row keeps the
limits in the header of its file: bounds on levies and on closures in a row,
the patience condition for owners who never work, at most `N` lasting jumps
along each history, finitely many newcomers, damage bounded as a part of
output and mended at once, growth given and steady, and the rest. The map
only records which features one proved no-last-date equilibrium already
carries together.
