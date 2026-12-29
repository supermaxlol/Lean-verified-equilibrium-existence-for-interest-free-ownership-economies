/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreProportionUnlikeCurvature
import CompleteLoopLongShare

/-!
# Who runs out of claims, and whether they stay out

`CoreUnlikeCurvature.somebody_runs_out_unlike_curvature` proves that when
patience differs, somebody holds no claims at some date. The two
curvatures are not asked equal and no upper bound is asked, but they
are above one: `Base.σ_gt_one` in `CompleteLoopVoteTreeRange`, carried
by `VoteBase` (which extends `Base`) and by `Givens.base`, so log
utility at curvature one and curvature below one are excluded wherever
`Givens` or `VoteBase` is assumed. It does not say who, and it does
not say they stay out.

Levy accounting, file-wide: return and pay enter net of the levy. The
levy counts as used up and no receiver's budget is followed, so the
levy part is NOWHERE in this accounting, never paid to a levy
receiver. A return floor below is a lower bound net of the levy.
Where a docstring says nothing is received from nowhere, that is
about the quantities named there, with the levy already netted inside
the return and the pay and its own destination NOWHERE as here.
This file is the exact attempt at the two outcomes question through that
door: who runs out, whether they stay out, and what that leaves for a
second outcome with differing savers.

## PROVED

- `weighted_step_le`: the weighted ratio of what the less patient eats,
  to the power of its own curvature, over what the more patient eats, to
  the power of its own, is multiplied by at most the ratio of the
  patiences at the next date, as long as the less patient holds claims
  at this date. The more patient need not hold anything: its margin
  condition is only the inequality `CompleteLoopLongShare.euler_ge`,
  and the less patient's is the equality
  `CompleteLoopLongShare.euler_line`. This is
  `CoreUnlikeCurvature.weighted_step` with one equality dropped to the
  inequality every household satisfies, and the return still cancels.
  Nothing about the split, the vote or the path of compute is used.
- `less_patient_runs_out_unlike_curvature`: so it is the less patient
  household that runs out, and it runs out again and again. In the
  setting of `CoreOneWhenUnlike`, a certain future with financing open,
  two distinguished households of unlike patience in a general
  household set (other households may exist; no two-household
  hypothesis is assumed), curvatures above one as `VoteBase`
  requires, not asked equal and with no upper bound, and the less
  patient doing some of the work: after every date there is a later date
  at which the less patient holds no claims. This names the somebody of
  `somebody_runs_out_unlike_curvature` and makes it infinitely often,
  with no equality of curvatures asked, above one as above. The floor under what the less
  patient eats is paid for by its pay
  (`CompleteLoopAmendForever.income_floor` and `even_floor`, with its
  own curvature). The top on what the more patient eats is paid for by
  the band (`Givens.eat_top`, with the claims added up by
  `CoreReads.ain_sum`). No other quantity named here is received,
  pay and return already net of the levy, whose part is NOWHERE
  as file-wide. Reuse, not re-proof: with one curvature this is the
  who of `CompleteLoopLongShareWorkers.runs_out`, whose step is
  `loses_ground`; here the step is weighted, so unlike curvature is
  allowed, and the floor is the band floor above rather than an assumed
  income floor.
- `pair_less_patient_runs_out`: the same read on two outcomes at once.
  Two outcomes in one band, with the same split and the same path of
  compute, two distinguished savers in a general household set
  differing in patience, curvatures above one, not asked equal,
  the less patient doing some of
  the work. In each outcome the less patient holds no claims at dates
  that never stop coming. So a second outcome, if there is one, is not
  an outcome in which the less patient eventually holds claims for
  good, in either outcome. That class is empty. This is a corollary of
  the theorem above applied twice; it neither gives two outcomes nor
  rules two outcomes out.
- `weighted_step_ge` and `weighted_step_eq`: the reverse step. When
  the more patient holds claims at a date, the weighted ratio is
  multiplied by at least the ratio of the patiences at the next date,
  the less patient holding or not; when both hold it is multiplied by
  exactly that ratio. This is `weighted_step_le` with the equality
  and the inequality swapped between the two distinguished households, reusing
  `CompleteLoopLongShare.euler_line` and `euler_ge`; the return
  cancels the same way. So the ratio falls by the full factor on
  dates the less patient holds, and can climb back only on dates the
  more patient holds and the less patient does not.
- `somebody_holds` and `two_person_out_step_ge`: somebody holds
  claims at every date of an outcome in the band, paid for by
  clearing (`VoteEq.clear`) against the floor of the band
  (`Out.band`, `Givens.m0_pos`); nothing named here is received
  from nowhere, the levy netted inside return and pay and
  NOWHERE as file-wide.
  With only the two households, a date the less patient is out is a
  date the more patient holds, so the reverse step applies there.
- `come_back_eats_below_pay`: coming back has an exact price. If the
  less patient holds nothing at a date and holds claims at the next,
  then at the next date it eats less than its pay there, because no
  claims come into that date (`CompleteLoopLongShare.ain_succ`) and
  the claims it carries out are taken off its pay in its budget, and
  its patience times the return into that date is at most what it
  eats there over what it ate at the date it was out, to its
  curvature, by `euler_ge`. A return into the comeback date that is
  too high against that eating ratio rules the comeback out. The pay
  and the return are the outcome's own; no quantity is assumed.
- `pair_out_for_good_or_back`: the exact classification of a pair.
  In each of two outcomes the less patient is out at dates that never
  stop coming, and in each it either stays out from some date on or
  comes back at dates that never stop coming. There is no third
  shape. Which shape occurs in an outcome is not decided here.
- `holder_return_eq`: a holder pins the return to its eating growth.
  Patience times the return into the next date is exactly eating at
  the next date over eating at this date, to its curvature, by
  `euler_line`. Two outcomes in which the same household holds at a
  date and the returns into the next date differ are outcomes in
  which its eating growth differs there.
- `two_person_more_patient_holds_often` and
  `pair_more_patient_holds_often`: with only the two households, the
  more patient holds claims at dates that never stop coming, in one
  outcome and in each of two outcomes, because the less patient is
  out at such dates and somebody holds at each of them. Holding at
  every late date is not shown.
- `two_person_out_holds_all` and `pair_sole_holder_often`: with only
  the two households, a date the less patient is out is a date the
  more patient holds all the claims there are, the whole capital
  carried out of that date, by clearing against the band. In each
  of two outcomes such sole-holder dates never stop coming. The
  dates in the two outcomes need not be the same, and the capital
  at them need not agree.
- `tail_side`, `tail_gap` and `tail_one_outcome`: the stays-out
  shape, settled from the date it starts, at one exact price. Two
  households of unlike patience (exactly two, by the two-household
  hypothesis), curvatures above one, not asked equal, the more
  patient doing some of the work, two outcomes in one band with the
  same split and the same path of compute, the less patient out
  from date `T` on in both. If the capital carried out of date `T`
  agrees in both, then capital and both households' claims agree
  at every date from `T` on and what each eats agrees at every
  later date. This is `CoreOneWhenUnlike.one_path` read on the two
  sole-saver tails: from `T + 1` on the sole saver's claims coming
  in are the whole capital coming in (`tail_gap`, reusing
  `Pair.more_made` and `Pair.ret_falls`), and it saves rightly at
  the margin there (`tail_side`, reusing `euler_line`, which needs
  only that date's holding). The floor under what it eats is paid
  for by its pay, the top by the band; nothing named here is left
  unpaid, the levy netted and NOWHERE as file-wide. The
  capital agreement at `T` is exactly the one start `one_path`
  needs. No agreement before `T`, and none about what is eaten at
  `T` itself, is claimed. With capital at `T` only ordered, not
  equal, `tail_ordered` shows the two tails cannot cross: capital,
  the more patient's claims and, after `T`, what the more patient
  eats stay ordered that way, by `next_le` and `eat_le` on the same
  two sides. Ordering is proved; agreement is not.
  `pair_comeback_or_ordered` puts the shapes together: with both
  households doing some of the work, either the less patient comes
  back again and again in at least one outcome, or it stays out in
  both and the tails are ordered one way from then on.
- `tail_capital_close`, `tail_agree_or_gap_positive_close` and
  `pair_comeback_or_close`: the capital agreement is narrowed to
  its exact remaining shape. With the less patient out from date
  `T` on in both outcomes, the capital gap is arbitrarily small
  at dates that never stop coming: for every positive size and
  every date there is a later date at which the two capitals
  differ by less than that size. For if the gap stayed at least
  that size, the outcome with more capital would pay a return
  lower by the factor `1 + fall * size` at every date
  (`Pair.ret_falls`, the return tied to capital in the band,
  paid for by the same split and the same path of compute), the
  sole holder's margin equation would cut what it eats, against
  what the other sole holder eats, by that factor at every date
  (`holder_return_eq`; the patience cancels), and that eating
  ratio would fall below one, against the ordering
  `tail_ordered` proves. No quantity named here is received from
  nowhere, return and pay net of the levy, NOWHERE as file-wide:
  the return gap is paid for by `Pair.ret_falls`, the eating
  order by `tail_ordered`, the sole holding by
  `two_person_out_holds_all` against the band. So two stays-out
  outcomes either agree exactly from some date on, capital,
  claims and eating, by `tail_one_outcome` read from a date the
  capitals meet, or their capital gap is positive at every date
  from `T` on and still arbitrarily small at dates that never
  stop coming. That second shape is the whole of what is left
  of the capital agreement. With both households doing some of
  the work, a pair is therefore: comeback again and again in at
  least one outcome, or stays out in both with capital
  arbitrarily close again and again.

- `impatient_out_stays_out`: too impatient to come back. In an
  outcome in the band, a household doing some of the work whose
  patience times the highest return in the band times (highest
  pay over lowest pay) to its curvature is below one, and which
  holds no claims at date `T`, holds none at any date from `T`
  on. The rival plan is the splice, its own plan up to `T` and
  nothing after, which eats what it eats up to `T` and its pay
  after, no claims coming into `T + 1`; `carried_loss` prices
  what it carries after `T` at the worth of pay, as in
  `never_saves`, whose starting-claims condition the splice does
  not need. Financing open and being the less patient are not
  needed for this step. The band pays for the pay bounds and the
  return top (`Givens.impatient`); pay alone pays for eating
  after `T`. `pair_impatient_tail_one_outcome` and
  `pair_impatient_agree_or_gap_close` join it to
  `tail_one_outcome` and `tail_agree_or_gap_positive_close`:
  with the less patient meeting the condition and out at `T` in
  both outcomes, staying out is derived in both, and the tails
  then agree exactly if capital agrees at `T`, or agree exactly
  from a later meeting date or keep a positive capital gap
  arbitrarily small again and again. Capital agreement is still
  assumed in the first and undecided in the second, so both are
  PARTIAL. Dropping the condition, coming back occurs at the
  margin level (`stays_out_NEGATIVE`); an outcome-level example
  without it is still open.

- `come_back_often_return_bound`: the comeback shape as a sequence
  condition. If the less patient holds claims at dates that never
  stop coming, then comeback dates also never stop coming: after
  every date there is a date at which it holds nothing, holds
  claims at the next date, eats below its pay at that next date,
  and its patience times the return into that next date is at most
  its eating ratio there to its curvature, by
  `come_back_eats_below_pay` at the first holding date after an
  out date, which exists by
  `less_patient_runs_out_unlike_curvature`. So a comeback again
  and again needs the return held down against the eating ratio
  again and again, at the outcome's own comeback dates. This is
  necessary, not sufficient: whether capital in the band can keep
  meeting it, and whether meeting it gives a comeback outcome,
  are OPEN. The pay and return are the outcome's own, already
  net of the levy, whose part is NOWHERE as file-wide.
- `come_back_often_pay_bound`: the comeback bound read on pay. At
  the comeback dates of `come_back_often_return_bound`, patience
  times the return into the comeback date is below the pay ratio
  there to the less patient's curvature: at the out date it eats at
  least its pay (return and claims coming in not negative, nothing
  carried out; `Givens.ret_le`, `CoreReads.ain_nonneg`), and at the
  comeback date it eats below its pay. So a comeback at a return at
  least one over its patience needs its pay to rise into the
  comeback date, again and again. Necessary, not sufficient;
  whether capital in the band can keep doing that is OPEN, for the
  reason in `band_capital_comeback_NEGATIVE` below.
- `impatient_condition_witness`: the impatience condition can
  hold as a condition on its own quantities: patience `1 / 2`,
  return top `9 / 8`, lowest pay `10`, highest pay `11`, curvature
  `2`, and `1 / 2 * (9 / 8) * (11 / 10) ^ 2 < 1`. These are
  numbers meeting the condition, not an outcome of the core and
  not a `Givens` economy; no outcome meeting it is claimed.
- `ret_ge_band`, `come_back_band_necessary` and
  `patient_out_stays_out`: the other side of the comeback bound.
  In an outcome in the band the return at every node is at least
  `1 - δ` plus capital's kept share of the least output in the
  band spread over the most capital in the band
  (`ret_ge_band`, reusing `all_ret`, `NodeLinks.capacity`, the
  levy caps, `Y_mono` and `K_in`; the `1 - δ` term is paid by
  the undepreciated capital stock carried in, not by output, the
  second by capital's kept share of output, that is capital's
  share net of its part of the levy, so this floor is a lower
  bound net of the levy. The levy part itself is NOWHERE in this
  accounting: the levy counts as used up and no receiver's budget
  is followed. The rent not invested is dropped only as a
  non-negative term paid to claims). So one comeback by a
  household doing some of the work, financing open, already
  forces patience times that return floor below (highest pay
  over lowest pay) to its curvature
  (`come_back_band_necessary`, reusing
  `come_back_eats_below_pay` and `Givens.wage_in`; pay bounds
  paid by the wage in the band). Contrapositive: if the pay
  ratio to the curvature is at most patience times the return
  floor and the household is out at `T`, it stays out from `T`
  on (`patient_out_stays_out`, first holding date; financing
  open is used, being the less patient is not). This condition
  and the impatience condition are not complements: the middle
  window is exactly where neither holds. `pair_patient_tail_one_outcome`
  and `pair_patient_agree_or_gap_close` join it to
  `tail_one_outcome` and `tail_agree_or_gap_positive_close`
  (two households, both working, unlike patience, same split
  and compute path, financing open): PARTIAL, capital agreement
  still assumed in the first and undecided in the second.
  `patient_condition_witness` meets the condition in numbers
  only; joint non-vacuity with `Givens` is OPEN. Dropping the
  condition, comeback is shown only at the margin level
  (`stays_out_NEGATIVE`); an outcome comeback in the middle
  window is OPEN.
- `ret_ge_own_capital` and `come_back_capital_necessary`: the
  comeback bound at the capital actually carried in. The return
  at every node is at least `1 - δ` plus capital's kept share of
  output at that node over capital carried into that node;
  `ret_ge_band` is that floor with output worsened to the band
  least and capital to the band most. One comeback therefore
  forces patience times the own floor at the comeback date,
  output there over the capital carried out of the out date,
  below (highest pay over lowest pay) to its curvature and below
  its own pay ratio into the comeback date to its curvature, and
  the claims carried out of the comeback date are below its pay
  there: the jump from holding nothing is paid out of that
  date's pay alone. Necessary only; sufficiency is OPEN, for the
  cross-date reason in `band_capital_comeback_NEGATIVE`.
- `come_back_often_own_capital`: the composition of
  `come_back_often_return_bound` with
  `come_back_capital_necessary`, at exactly their hypotheses:
  `Givens`, an outcome in the band, financing open, two
  distinguished households of unlike patience in a general
  household set (no two-household hypothesis), the less patient
  doing some of the work and holding claims at dates that never
  stop coming. Then after every date there is a comeback date at
  which it holds nothing, holds claims at the next date, eats
  below its pay there, its patience times the return into that
  date is at most its eating ratio there to its curvature, and
  the own-capital floor binds at that same date: patience times
  the band return floor is at most patience times the own floor,
  output at the comeback date over capital carried out of the
  out date, which is below (highest pay over lowest pay) to its
  curvature and below its own pay ratio into the comeback date
  to its curvature, and the claims carried out of the comeback
  date are below its pay there. Necessary, not sufficient; a
  comeback outcome in the middle window is OPEN. PAID: the own
  floor as in `ret_ge_own_capital`, a lower bound net of the
  levy; the pay bounds by the wage in the band; the jump by that
  date's pay, no claims coming in. NOWHERE: the levy part, which
  counts as used up with no receiver followed; the comeback
  shape itself is a hypothesis, not derived.
- `tail_gap_summable`: stays out in both, the capital gap is
  summable and tends to zero. Sharper than `tail_capital_close`:
  the eating-ratio step read at the gap standing at each date
  cuts the sole holder's eating ratio, at least one, by
  `1 + fall * gap` there (`Pair.ret_falls`, `holder_return_eq`,
  ordering by `tail_ordered`), so the ratio falls by at least
  `fall * gap` each date and the falls telescope. The gap tends
  to zero along every late date, not only a subsequence. Still
  not finite agreement: `summable_gap_not_exact_NEGATIVE`.
- `tail_agree_or_gap_positive_summable`: the composition of
  `tail_agree_or_gap_positive_close` with `tail_gap_summable`, at
  exactly their hypotheses: `Givens`, financing open, exactly two
  households of unlike patience, the more patient doing some of
  the work, two outcomes in one band with the same split and the
  same path of compute, the less patient out from date `T` on in
  both. Either capital, both households' claims and, after the
  meeting date, what each eats agree exactly from some date on,
  or the capital gap is nonzero at every date from `T` on, the
  shifted gaps are summable, the gap tends to zero along every
  late date, and it is arbitrarily small at dates that never
  stop coming. That second shape is the whole of what is left of
  the capital agreement, at its sharpest proved form; whether
  it occurs is OPEN, and summability alone does not close it
  (`summable_gap_not_exact_NEGATIVE`). PAID as in
  `tail_gap_summable`. This classifies a pair; it does not give
  one.
- `global_gap`: the gap half of the bridge, from the first date,
  with no staying out asked. Read in aggregate, capital coming
  in, capital carried out, everybody's eating added up and the
  return beside wear, two outcomes in one band with the same
  split and compute path are a `Gap` of `one_path` at every date,
  comeback shape included, aggregating over all households in
  the general household set: budgets added up (`CoreReads.ain_sum`,
  `VInf.Plain.y`, clearing) with `Pair.more_made` pay for `more`,
  and `Pair.ret_falls` pays for `less`. Every quantity in the
  `Gap` is paid by a named line, the return and the wage already
  entering net of the levy, whose own destination is NOWHERE as
  in `ret_ge_band`. The side half
  is what is missing globally: aggregate eating has no one
  patience or curvature. `global_one_outcome_of_side` is the
  composition at that exact price, PARTIAL: if aggregate eating
  in each outcome were one `Side` with one patience, curvature,
  floor and top, then capital and aggregate eating agree at
  every date, the common root being free (`CoreReads.kN_root`)
  where the tail had to assume capital agreement, by the
  backward worth comparison inside `one_path` (`worth_le`,
  `next_le`) read in both orders from that root. Each
  household's own claims and eating agreeing is not claimed.
- `eat_le_ge_le`, `worth_le_ge_le`, `next_le_le_ge` and
  `carried_out_le_of_ge_le_both`: how far the bridge steps
  upgrade when the margin equation is weakened
  asymmetrically, by quadrant. Write a quadrant as
  (smaller side, larger side). In the (Ge, Le) quadrant,
  the smaller side weakened to `euler_ge`, the inequality
  every household satisfies, and the larger side only to
  `euler_le`, which a holder gives through its equation,
  whoever holds more eats more (`eat_le_ge_le`) and values
  one more claim less (`worth_le_ge_le`, reusing
  `eat_le_ge_le` by name). So eating and worth propagate
  from a non-holder on the smaller side to a holder on the
  larger side. Claims carried out do not propagate in that
  quadrant (`next_le_ge_le_NEGATIVE`), and adding either
  missing direction alone still does not give them: with
  the smaller side holding outright, (Side, Le), it fails
  (`next_le_NEGATIVE_smaller_side`), and with the larger
  side holding outright, (Ge, Side), it fails
  (`next_le_NEGATIVE_larger_side`). In the pure opposite
  quadrant (Le, Ge) claims carried out do propagate
  (`next_le_le_ge`): a crossed carrying-out makes the
  primed side the smaller one at the next dates, where
  `eat_le_ge_le` and `worth_le_ge_le` read swapped, with
  the reverse `Gap`, give the crossed next-date worth, and
  the smaller side's `euler_le` with the larger side's
  `euler_ge` turn that into a crossed worth here; the
  `Gap`'s `more` field at this date, with the price case
  `q' = 1` against `q' ≠ 1` (where `full` and `keep` bound
  the carrying-out directly), contradicts the crossed
  worth. So of the four margin directions, exactly two
  are the price of the carried-out order, the smaller
  side's `euler_le` and the larger side's `euler_ge`:
  dropping either one is refuted in NEGATIVE below, even
  with the other three present, and those two alone
  suffice.
  `carried_out_le_of_ge_le_both`, both directions on both
  sides through `side_of_ge_le` and `next_le`, is a
  sufficient price, not the exact one. The failing steps
  of the original `next_le` proof in the (Ge, Le)
  quadrant are two, not one, and both spend the same
  missing pair: the eating and worth comparison at the
  next dates, where the sides have crossed, and the final
  conversion of crossed next-date worth into crossed
  worth here. Only the worth comparison at this date is
  available in that quadrant. PAID: the abstract
  `SideGe`, `SideLe` and `Gap` fields are hypotheses a
  caller must pay. For one household read in two outcomes
  the common curvature and patience are that household's
  own, its `euler_ge` is paid whether it holds or not,
  and its `euler_le` only through holding; but that
  household's `Gap` is unpaid outside the sole-saver
  tail, where `tail_gap` pays it, because there its
  claims are not the capital the return falls with and
  its budget alone does not give `more`. For aggregate
  eating no receiver pays a common curvature and patience
  at all, in either quadrant, so aggregate `SideGe` and
  `SideLe` at one `σ` and `β` are NOWHERE in an outcome,
  as in `global_one_outcome_of_side`. CANCELS: the
  patience and the weights in the one steps. NOWHERE:
  the fields themselves, and the aggregate receiver; no
  outcome, and no two outcomes, are claimed from these
  steps, so the outcome claim through a comeback is
  PARTIAL. `sideGe_of_side` and `sideLe_of_side` are the two
  plumbing steps from a `Side` to its weakenings; in this file
  `sideGe_of_side` is used in
  `worth_le_ge_le_NEGATIVE_ge_only` and `sideLe_of_side` has no
  caller. The witnesses `eat_le_ge_le_witness`,
  `worth_le_ge_le_witness` and
  `carried_out_le_of_ge_le_both_witness` for the (Ge, Le) steps
  and for both-directions are equal-sides constants at curvature
  one and show only that those hypotheses are not empty, with
  no strict order; the abstract `Side`/`SideGe`/`SideLe`
  theorems ask only positive curvature, so no above-one claim
  is made for them or for these witnesses.
  `next_le_le_ge_witness` is strict and pure,
  neither missing direction holding there.
- `come_back_segment_sigma_nonpos`: a finite segment between two
  out dates, priced at the worth of pay. One household doing
  some of the work in an outcome in the band, out at dates `T`
  and `S` with `T < S`; no pair, no two-household hypothesis,
  no financing-open hypothesis and no band condition on patience
  is needed, and curvature is above one by `Givens.base` as
  file-wide. The carried-weighted sum over the interior dates
  strictly between `T` and `S` of claims carried times patience
  to the date times pay to minus the curvature times one minus
  patience times the return into the next date times the pay
  ratio into that date to the curvature is at most zero. So a
  comeback segment between out dates must have that sum
  non-positive; eating relative to pay must rise,
  carried-weighted, over the segment. The proof reuses
  `CoreOneWhenUnlike.carried_loss` by name with loss rate one
  and the signed weight at each node equal to the worth of pay
  there minus the next date's worth of pay times the return,
  so no new varying-rate lemma is needed; the rival plan holds
  nothing strictly inside the segment and rejoins the
  household's own plan from `S` on, which the out date at `S`
  pays for, and the terminal term is zero by that out date, not
  dropped unpaid. This inequality is PROVED. It does not decide
  the middle window: whether the sum is positive, which would
  rule a comeback segment out, is not implied by band,
  clearing, budgets and margins
  (`come_back_segment_sigma_NEGATIVE_accounts`, accounts-level
  only, the `band_capital_comeback_NEGATIVE` numbers on the
  segment from date `1` to date `3`, where the interior term is
  negative), and the cross-date production link that might
  imply it is OPEN, so the middle window stays PARTIAL/OPEN in
  Limits below. `come_back_segment_sigma_witness` is a
  condition witness in numbers only, a positive sum and the
  equality case; no outcome meeting the headline hypotheses is
  constructed, so headline non-vacuity is OPEN. PAID: pay
  inside the segment and at `S` by holding nothing at `T` and
  inside the segment; rejoining after `S` by holding nothing
  at `S`; the terminal term by the out date at `S`. CANCELS:
  the chance weights, one at each date in a certain future by
  `CompleteLoopLongShare.chance_one`, and patience inside each
  date's worth-of-pay term. NOWHERE: the levy part, netted
  inside return and pay as file-wide; the rival plan's
  uncarried claims inside the segment have no receiver, which
  is the splice itself, and no aggregate side or one-household
  `Gap` through a comeback is paid by this.
## NEGATIVE

- `stays_out_NEGATIVE`: infinitely often cannot be upgraded to stays
  out from the margin equations, the bounds and the less patient's
  budget alone. Two paths meeting the margin equations at returns that
  alternate between `2` and `81 / 128`, patiences `8 / 9` and `25 / 32`,
  one curvature `2`. The more patient eats `3`, then `4`, then `3`
  again, meeting its margin equation at every date. The less patient
  eats `4`, then `5`, then `4` again, on a fixed pay of `13 / 3`,
  carrying `1 / 3` of claims at even dates and none at odd dates. Its
  margin equation holds at every date it carries claims, and the
  margin inequality holds at every date. What each eats stays between
  a fixed floor and a fixed top. So the less patient runs out again
  and again and comes back again and again: there is no date from
  which it stays out. These are paths meeting the equations, not an
  outcome of the core. The pay is assumed, not paid for by production;
  the more patient's budget, the clearing of claims, the vote and the
  link from capital to the return are all absent. That absence is the
  point: a stays-out proof in an outcome must use one of those, and
  the alternating return is what such a proof has to rule out.
- `band_capital_comeback_NEGATIVE`: band capital does not by itself
  rule the comeback bound out. The paths of `stays_out_NEGATIVE`
  with the accounts filled in: the more patient holds `3` always,
  the less patient `1 / 3` at even dates and nothing at odd dates,
  capital the sum, in the band from `3` to `10 / 3`, clearing at
  every date, both budgets at every date after the first, both
  margin conditions, pay and return positive and bounded, and the
  comeback bound met at every odd date. The low return into a
  comeback date follows low capital and the high return follows
  high capital, the opposite way from `Pair.ret_falls`, and the
  more patient's pay moves the opposite way from
  `Pair.more_made`. Those compare two outcomes at one date with the
  same split and compute path, not two dates of one outcome. The
  cross-date link from capital to return and pay, through
  `all_ret` and `Falls`, is the exact missing step; paths meeting
  the equations, not an outcome.
- `aggregate_euler_direction`: on the paths of
  `aggregate_euler_NEGATIVE`, aggregate eating meets `euler_ge` at
  the less patient's patience `2 / 9` and `euler_le` at the more
  patient's `8 / 9`, at the common curvature `2`. The ranges are
  sharp and disjoint: `euler_ge` at every date forces patience at
  most `200 / 441`, the first date's threshold, and `euler_le` at
  every date forces at least `8 / 9`, the tail's threshold. So the
  aggregate inequality in the direction every household satisfies
  is not refuted by these paths at the less patient's patience;
  whether it holds for aggregate eating in an outcome is OPEN.
  Paths meeting the equations, not an outcome.
- `band_aggregate_euler_NEGATIVE`: the paths of
  `band_capital_comeback_NEGATIVE`, capital in the band, clearing,
  both budgets, both margins, comeback bound met again and again,
  still do not make aggregate eating one side at the common
  curvature `2`: aggregate eating is `7` then `9`, and one margin
  equation would force patience `81 / 98` at the first date and
  `6272 / 6561` at the second. At some other curvature those two
  dates could be reconciled; that is not ruled out here. Paths
  meeting the equations, not an outcome.
- Dropping unlike patience, or the floor, or the top, breaks the who
  theorem the ways already shown: `equal_patience_witness_unlike_curvature`,
  `drift_witness_unlike_curvature` and the proportion counterexamples
  of `CoreProportionUnlikeCurvature`. No separate examples are claimed.
- `stays_out_witness`: the other shape also occurs at the margin
  level. At a fixed return of `9 / 8`, patiences `8 / 9` and
  `25 / 32`, one curvature `2`, the more patient eats `3` at every
  date and meets its margin equation, the less patient eats its pay
  of `4` and holds nothing at any date, meeting the margin
  inequality. So both shapes of `pair_out_for_good_or_back` occur
  for paths meeting the margin equations and the less patient's
  budget, with the pay and the return assumed as in
  `stays_out_NEGATIVE`; neither shape is ruled out there, and
  neither path is an outcome of the core.
- `sole_holder_capital_not_pinned_NEGATIVE`: the capital agreement
  in `tail_one_outcome` cannot be dropped at the margin level. Two
  sole holders with one patience `8 / 9`, one curvature `2`, one
  return `9 / 8`, each eating `3` at every date, meeting its margin
  equation and its budget at every date and holding a fixed
  positive amount of claims: one holds `8` on pay `2`, the other
  holds `16` on pay `1`. Holding everything does not pin how much
  there is. The pay differs and the return is the same at unlike
  capital; in an outcome the pay is a part of the wage and the
  return falls with capital, and those links are what a proof
  dropping the agreement must use. Paths meeting the equations,
  not outcomes, and no two outcomes are claimed from them.
- `gap_close_not_exact_NEGATIVE`: arbitrarily close does not
  upgrade to exactly meeting from the eating-ratio step alone.
  An eating ratio `1 + 1 / (t + 1)`, always at least one, cut at
  every date by the factor `1 + gap` with
  `gap = 1 / ((t + 1) * (t + 3))`, positive at every date and
  arbitrarily small at late dates, never zero. So the step
  `tail_capital_close` iterates, with the ordering, is met by a
  gap that never closes; exact agreement needs more than that
  step, or the meeting itself. These are numbers meeting the
  step, not an outcome of the core, and no two outcomes are
  claimed from them. Dropping the return falling with capital
  instead is `sole_holder_capital_not_pinned_NEGATIVE` above:
  there the gap does not even get close.
- `summable_gap_not_exact_NEGATIVE`: summable does not upgrade to
  exactly meeting either. A gap of `(1 / 2) ^ t` is positive at
  every date, summable and never zero, so `tail_gap_summable`
  alone does not give finite capital agreement. Numbers, not an
  outcome, and no two outcomes are claimed from them.
- `worth_le_ge_le_NEGATIVE_ge_only`: the worth comparison with
  `euler_ge` on both sides is false, on the constants of
  `euler_ge_only_NEGATIVE`: the smaller side meets the margin
  equation, the larger meets `euler_ge` and not `euler_le`,
  the `Gap` holds, claims coming in are ordered, and worth is
  not, `1` against `1 / 2`. Dropping the larger side's
  `euler_le` breaks worth as it breaks eating. Constant paths,
  not an outcome, and no two outcomes are claimed.
- `next_le_ge_le_NEGATIVE`, `next_le_NEGATIVE_smaller_side` and
  `next_le_NEGATIVE_larger_side`: the carried-out order under
  the asymmetry is false, and adding back either missing
  direction alone does not give it. In the family of
  `next_le_counterexample_of_returns` the two sides come in
  with nothing at the first date, eating and worth are ordered
  there, the `Gap` holds in both orders, and claims carried
  out are `1` against `1 / 2`; after that the larger side
  comes in with less by `(1 / 2) ^ t` and the reverse `Gap`
  is met exactly. With returns `1 / 2` against `3 / 2` after
  the first date neither missing direction holds; with
  `3 / 2` against `2` the smaller side meets the equation
  itself and only the larger side's `euler_ge` is missing;
  with `1 / 2` against `5 / 6` then `3 / 2` the larger side
  meets the equation itself and only the smaller side's
  `euler_le` is missing. So each of those two directions,
  the smaller side's `euler_le` and the larger side's
  `euler_ge`, is indispensable even with the other three
  present, and by `next_le_le_ge` those two alone suffice:
  that pair, not both directions on both sides, is the
  exact price of the carried-out order at this level, and
  the (Ge, Le) quadrant that eating and worth upgrade to
  is exactly the quadrant claims carried out do not.
  Paths meeting the stated fields, not an outcome, and no
  two outcomes are claimed from them.

## Limits

- The less patient runs out again and again. Under the impatience
  condition of `impatient_out_stays_out`, or under the
  return-floor condition of `patient_out_stays_out` (financing
  open), once it is out at one date it stays out from then on.
  The two conditions are not complements; in the middle window
  where neither holds it is not shown that it stays out in an
  outcome, and by `stays_out_NEGATIVE` that cannot follow from
  the margin equations and bounds alone. A
  comeback again and again must meet the return bound of
  `come_back_often_return_bound` and the pay bound of
  `come_back_often_pay_bound` at comeback dates that never stop
  coming, and each single comeback must meet the own-capital
  floor and own pay ratio of `come_back_capital_necessary`, with
  claims carried out below that date's pay. With stays out in
  both outcomes the capital gap is summable and tends to zero
  (`tail_gap_summable`), which still does not give finite
  agreement, at its sharpest form
  `tail_agree_or_gap_positive_summable`. A comeback segment
  between two out dates must meet the non-positive
  carried-weighted worth-of-pay sum of
  `come_back_segment_sigma_nonpos` (PROVED as an inequality,
  reusing `CoreOneWhenUnlike.carried_loss` at a signed weight), and a comeback again and again must
  meet the own-capital floor again and again
  (`come_back_often_own_capital`); neither decides the middle
  window, which is PARTIAL/OPEN at exactly the cross-date step
  below. Band capital with clearing, both budgets and both
  margins can meet the bound again and again
  (`band_capital_comeback_NEGATIVE`), with the return moving the
  wrong way against capital; whether capital in the band, tied to
  the return and the pay by production across dates, can keep
  meeting it in an outcome is OPEN. From the first date the gap
  half of a global bridge is proved (`global_gap`) and the
  common root is free, but the side half is not: aggregate
  eating meeting one margin equation does not follow from the
  households' own (`aggregate_euler_NEGATIVE`), so global
  uniqueness by that bridge is PARTIAL at exactly that price
  (`global_one_outcome_of_side`), and a side for one household
  globally would need it to hold at every date with its claims
  ordering capital, which sole holding gives only in the tail.
  The asymmetric bridge splits by quadrant: eating and
  worth propagate in the (Ge, Le) quadrant, from a
  non-holder on the smaller side to a holder on the larger
  side (`eat_le_ge_le`, `worth_le_ge_le`), and claims
  carried out propagate in the pure opposite (Le, Ge)
  quadrant (`next_le_le_ge`), but not in (Ge, Le)
  (`next_le_ge_le_NEGATIVE`, and either missing direction
  alone added back still does not give it). An asymmetric
  `one_path` through a comeback is still not available
  from these fields: it needs the carried-out order in
  both orders and the eating order in both orders, which
  between them spend all four directions, and in an
  outcome the receiver is missing anyway, aggregate
  `SideGe`/`SideLe` at a common curvature and patience
  being NOWHERE and one household's `Gap` unpaid outside
  the sole-saver tail. The failing steps of the original
  `next_le` proof in the (Ge, Le) quadrant are the
  next-date comparison and the final conversion, both
  spending the missing pair, as named in
  `carried_out_le_of_ge_le_both`.
- That an outcome in the band exists at all, with unlike patience, is
  not shown here, as in `CoreUnlikeCurvature`. The counterexample
  paths show the margin hypotheses are not empty; they are not an
  outcome and no outcome is claimed from them.
- A certain future with financing open is used. Real risk, and nodes
  where financing closes, are not covered.
- `tail_one_outcome` is for two households, the more patient doing
  some of the work, and the less patient out from one date on in
  both outcomes, with capital agreeing at that date. A more
  patient who never works, more households, and the comeback shape
  are not covered by it.

## OPEN

- Whether savers who differ in patience, or in curvature above
  one (curvature one and below are excluded by `VoteBase`), can give two
  outcomes with the split fixed, in a certain future or under real
  risk. By `pair_out_for_good_or_back`, in a certain future any such
  pair has the less patient out of claims at dates that never stop
  coming in both outcomes, and in each outcome it either stays out
  from some date on or comes back at dates that never stop coming.
  Which of those two shapes an outcome can take is OPEN: both occur
  at the margin level (`stays_out_witness`, `stays_out_NEGATIVE`),
  so deciding it needs the return tied to capital in the band, or
  the vote, or clearing beyond `somebody_holds`, none of which the
  margin equations carry. Under the impatience condition of
  `impatient_out_stays_out`, or the return-floor condition of
  `patient_out_stays_out`, the shape is decided once it is out
  at one date: it stays out. In the middle window where neither
  condition holds it is not. By `come_back_eats_below_pay` a comeback
  needs the return into the comeback date held down against the
  eating ratio there, and by `come_back_often_pay_bound` against
  the pay ratio there. Whether capital in the band can keep doing
  that, again and again, is the exact point left, and it is now
  narrowed to one step: `band_capital_comeback_NEGATIVE` meets the
  bound again and again with capital in a band, clearing, both
  budgets and both margins, so deciding it needs the cross-date
  link from capital to the return and the pay through production
  (`all_ret`, `Falls`), which `Pair.ret_falls` and
  `Pair.more_made` give only between two outcomes at one date with
  the same split and compute path. A construction must instead
  keep capital high at the out dates, so the return into the
  comeback date is low and the pay there is high, again and again,
  inside one outcome. With stays out in
  both outcomes, one outcome from that date on is now proved at
  the price of capital agreeing when the staying out starts, and
  the more patient doing some of the work (`tail_one_outcome`),
  and the capitals are now proved arbitrarily close at dates
  that never stop coming (`tail_capital_close`), by the return
  falling with capital. Whether that capital must ever agree
  exactly is OPEN, narrowed by
  `tail_agree_or_gap_positive_summable`, the composition of
  `tail_agree_or_gap_positive_close` with `tail_gap_summable`,
  to one shape: a gap nonzero at every date from `T` on,
  summable, tending to zero along every late date, and
  arbitrarily small at dates that never stop coming. By
  `gap_close_not_exact_NEGATIVE` that shape meets the
  eating-ratio step and the ordering, by
  `summable_gap_not_exact_NEGATIVE` summability alone does not
  force a meeting, and by
  `sole_holder_capital_not_pinned_NEGATIVE` exact agreement does
  not follow from the margin equations, the budget and holding
  everything alone. The comeback shape, and two outcomes in it,
  are likewise OPEN. No example of two outcomes is known here,
  and none is claimed.
- Whether the carried-out order, and with it an asymmetric
  `one_path`, holds in an outcome through a comeback. At
  the `SideGe`/`SideLe`/`Gap` level the quadrant question
  is settled: the order is false in (Ge, Le), with either
  missing direction alone added back still false
  (`next_le_ge_le_NEGATIVE` and the two variants), and
  true in the pure opposite (Le, Ge) quadrant
  (`next_le_le_ge`), while eating and worth propagate in
  (Ge, Le) (`eat_le_ge_le`, `worth_le_ge_le`). What is
  OPEN is the receiver in an outcome: no aggregate side
  at a common curvature and patience is paid, and one
  household's `Gap` is unpaid outside the sole-saver
  tail, so neither quadrant step is yet an outcome step
  through a comeback. A proof there must use what those
  fields do not carry: the return and the pay tied to
  capital across dates, clearing beyond the `Gap`, or the
  vote. That is the same cross-date link the comeback
  shape above is narrowed to, and it is OPEN. The
  finite segment inequality `come_back_segment_sigma_nonpos`
  does not close this receiver either: it is a one-household
  optimality condition, supplies no aggregate side at common
  curvature and patience and no one-household `Gap` outside the
  sole-saver tail, and headline non-vacuity for it, an outcome
  meeting its hypotheses, is OPEN.
-/

namespace CoreWhoRunsOut

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopNodeRange CompleteLoopVoteTreeHouse
  CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode CompleteLoopVoteTreeCut
  CompleteLoopVoteMarket CompleteLoopOneOutcome CompleteLoopOutcomes CrraGeneralSigma
  CorePriceWhenShut CoreOneWhenUnlike CoreUnlikePatience CoreUnlikeCurvature
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par dat dat_succ dat_mono dat_add dat_mul dsum_eq crraE crraE_eq)
open CorePartPrices (eatN)
open CompleteLoopLongShare (at' euler_line euler_ge)

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf Unit I κ J} {lbar c m0 M cT e : ℝ} {k : ℕ}
  {z z' : Plan (IHist Unit)} {a a' : I → IHist Unit → ℝ}

/-- **The weighted ratio falls while the less patient holds (PROVED).**
Two distinguished households in a general household set, unlike
patience and unlike curvature allowed, curvatures above one as
`VoteBase` requires and not asked equal. The less
patient `j` holds claims at date `t`; the more patient `i` need not
hold anything. What `j` eats, to the power of its own curvature, over
what `i` eats, to the power of its own, is multiplied by at most the
ratio of the patiences at the next date. The return is the same for
both, so it cancels. -/
theorem weighted_step_le (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1) {i j : I} {t : ℕ}
    (hj : 0 < a j (at' t)) :
    eatN W c z a j (at' (t + 1)) ^ W.σ j / eatN W c z a i (at' (t + 1)) ^ W.σ i
      ≤ (W.P.β j / W.P.β i)
        * (eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i) := by
  have hci : ∀ m, 0 < eatN W c z a i m := h.pos i
  have hcj : ∀ m, 0 < eatN W c z a j m := h.pos j
  have hβi : 0 < W.P.β i := b.reg.β_pos i
  have hβj : 0 < W.P.β j := b.reg.β_pos j
  -- the less patient holds, so its margin condition is an equality;
  -- the more patient's is the inequality every household satisfies
  have ej : eatN W c z a j (at' t) ^ (-W.σ j)
      = W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' (t + 1)) ^ (-W.σ j) :=
    euler_line b ho hk h hj
  have ei : W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' (t + 1)) ^ (-W.σ i)
      ≤ eatN W c z a i (at' t) ^ (-W.σ i) :=
    euler_ge b ho hk h i t
  have hR : 0 < W.r c z (at' (t + 1)) := by
    have h1 : (0 : ℝ) < W.P.β j * W.r c z (at' (t + 1))
        * eatN W c z a j (at' (t + 1)) ^ (-W.σ j) := by
      rw [← ej]; exact Real.rpow_pos_of_pos (hcj _) _
    exact pos_of_mul_pos_right
      (pos_of_mul_pos_left h1 (Real.rpow_pos_of_pos (hcj _) _).le) hβj.le
  -- both margin conditions read forwards
  have gj : eatN W c z a j (at' (t + 1)) ^ W.σ j
      = W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' t) ^ W.σ j := by
    have key : ∀ {A B β : ℝ}, 0 < β →
        A⁻¹ = β * W.r c z (at' (t + 1)) * B⁻¹ → B = β * W.r c z (at' (t + 1)) * A := by
      intro A B β hβ h1
      have h2 : B⁻¹ = A⁻¹ / (β * W.r c z (at' (t + 1))) := by
        rw [eq_div_iff (mul_ne_zero hβ.ne' hR.ne'), h1]
        ring
      calc B = (B⁻¹)⁻¹ := (inv_inv B).symm
        _ = (A⁻¹ / (β * W.r c z (at' (t + 1))))⁻¹ := congrArg Inv.inv h2
        _ = (β * W.r c z (at' (t + 1))) / A⁻¹ := inv_div _ _
        _ = β * W.r c z (at' (t + 1)) * A := div_inv_eq_mul _ _
    refine key hβj ?_
    rwa [Real.rpow_neg (hcj _).le, Real.rpow_neg (hcj _).le] at ej
  have gi : W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' t) ^ W.σ i
      ≤ eatN W c z a i (at' (t + 1)) ^ W.σ i := by
    rw [Real.rpow_neg (hci _).le, Real.rpow_neg (hci _).le] at ei
    have ei2 : (W.P.β i * W.r c z (at' (t + 1))) / eatN W c z a i (at' (t + 1)) ^ W.σ i
        ≤ 1 / eatN W c z a i (at' t) ^ W.σ i := by
      simpa [div_eq_mul_inv, one_div, mul_assoc] using ei
    have h3 := (div_le_div_iff₀ (Real.rpow_pos_of_pos (hci _) _)
      (Real.rpow_pos_of_pos (hci _) _)).1 ei2
    linarith
  calc eatN W c z a j (at' (t + 1)) ^ W.σ j / eatN W c z a i (at' (t + 1)) ^ W.σ i
      = (W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' t) ^ W.σ j)
          / eatN W c z a i (at' (t + 1)) ^ W.σ i := by rw [gj]
    _ ≤ (W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' t) ^ W.σ j)
          / (W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' t) ^ W.σ i) := by
        refine (div_le_div_iff₀ (Real.rpow_pos_of_pos (hci _) _)
          (mul_pos (mul_pos hβi hR) (Real.rpow_pos_of_pos (hci _) _))).2 ?_
        exact mul_le_mul_of_nonneg_left gi
          (mul_nonneg (mul_nonneg hβj.le hR.le)
            (Real.rpow_nonneg (hcj _).le _))
    _ = (W.P.β j / W.P.β i)
          * (eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i) := by
        field_simp [hR.ne', hβi.ne', (Real.rpow_pos_of_pos (hci (at' t)) (W.σ i)).ne']

/-- **The less patient runs out of claims, again and again (PROVED).**
The setting of `CoreOneWhenUnlike`, a certain future with financing
open. Two distinguished households in a general household set have
unlike patience, curvatures above one as `VoteBase` requires, not
asked equal and with no upper bound, and
the less patient does some of the work. In every outcome in the band,
after every date there is a later date at which the less patient
holds no claims. This is who the somebody of
`somebody_runs_out_unlike_curvature` is, and it is infinitely often. -/
theorem less_patient_runs_out_unlike_curvature [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {i j : I} (hβ : W.P.β j < W.P.β i)
    (hℓj : 0 < W.ℓ j) (T : ℕ) :
    ∃ t, T ≤ t ∧ a j (at' t) = 0 := by
  by_contra hno
  push Not at hno
  have hj : ∀ t, T ≤ t → 0 < a j (at' t) := fun t ht =>
    lt_of_le_of_ne (h.votes.limits j _).1 (Ne.symm (hno t ht))
  have hσi0 : 0 < W.σ i := by linarith [G.base.σ_gt_one i]
  have hσj0 : 0 < W.σ j := by linarith [G.base.σ_gt_one j]
  have hq0 : 0 < W.P.β j / W.P.β i :=
    div_pos (G.base.reg.β_pos j) (G.base.reg.β_pos i)
  have hq1 : W.P.β j / W.P.β i < 1 :=
    (div_lt_one (G.base.reg.β_pos i)).2 hβ
  -- the floor under what the less patient eats, paid for by its pay,
  -- with its own curvature
  obtain ⟨ylow, hylow, hy⟩ := CompleteLoopAmendForever.income_floor G.base G.ok
    G.m0_pos G.cT_pos h.votes.split_mem (fun n => (h.band n).1)
    (fun n => (h.cap n)) j hℓj
  have hr : ∀ n, 0 ≤ W.r c z n := fun n => by
    have h1 := (G.ret_le h n).1
    linarith [G.base.δ_lt_one]
  set fl : ℝ := ylow * (1 - W.P.β j) ^ (1 / (W.σ j - 1)) with hfl_def
  have hfl : 0 < fl :=
    mul_pos hylow (Real.rpow_pos_of_pos (by linarith [G.base.β_lt_one j]) _)
  have hflj : ∀ n, fl ≤ eatN W c z a j n :=
    fun n => even_floor G.base G.ok h.votes hr hylow hy n
  -- the top on what the more patient eats, paid for by the band
  have hain : ∀ n, ain (W.house c) i (a i) n ≤ M := by
    intro n
    have h1 : ain (W.house c) i (a i) n ≤ ∑ t, ain (W.house c) t (a t) n :=
      single_le_sum (f := fun t => ain (W.house c) t (a t) n)
        (fun t _ => CoreReads.ain_nonneg G.base
          (fun m => (h.votes.limits t m).1) n) (mem_univ i)
    rw [CoreReads.ain_sum G.base h.votes.clear n] at h1
    exact h1.trans (G.K_in h n).2
  set top : ℝ := ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1) * M
    + W.prod.ω * W.prod.top M with htop_def
  have htop : ∀ n, eatN W c z a i n ≤ top :=
    fun n => G.eat_top h i n (hain n)
  -- the weighted ratio falls by the ratio of the patiences at every
  -- date the less patient holds, which by assumption is every date
  -- from `T` on
  set u : ℕ → ℝ := fun t =>
    eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i with hu
  have hu0 : ∀ t, 0 < u t := fun t =>
    div_pos (Real.rpow_pos_of_pos (h.votes.pos j _) _)
      (Real.rpow_pos_of_pos (h.votes.pos i _) _)
  have hiter : ∀ s, u (T + s) ≤ (W.P.β j / W.P.β i) ^ s * u T := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      have hstep := weighted_step_le G.base G.ok h.votes hk
        (i := i) (j := j) (t := T + s) (hj (T + s) (by omega))
      have heq : T + (s + 1) = (T + s) + 1 := by omega
      rw [heq]
      have hstep' : u ((T + s) + 1) ≤ (W.P.β j / W.P.β i) * u (T + s) := hstep
      refine hstep'.trans ?_
      rw [pow_succ]
      have h2 := mul_le_mul_of_nonneg_left ih hq0.le
      linarith
  -- so what the less patient eats, to its curvature, falls below the
  -- floor its pay pays for
  have hbound : ∀ s, fl ^ W.σ j
      ≤ (top ^ W.σ i * u T) * (W.P.β j / W.P.β i) ^ s := by
    intro s
    have h1 : fl ^ W.σ j ≤ eatN W c z a j (at' (T + s)) ^ W.σ j :=
      Real.rpow_le_rpow hfl.le (hflj _) hσj0.le
    have h2 : eatN W c z a j (at' (T + s)) ^ W.σ j
        = u (T + s) * eatN W c z a i (at' (T + s)) ^ W.σ i := by
      rw [hu]
      exact (div_mul_cancel₀ _
        (Real.rpow_pos_of_pos (h.votes.pos i _) _).ne').symm
    have h3 : u (T + s) * eatN W c z a i (at' (T + s)) ^ W.σ i
        ≤ ((W.P.β j / W.P.β i) ^ s * u T) * top ^ W.σ i :=
      mul_le_mul (hiter s)
        (Real.rpow_le_rpow (h.votes.pos i _).le (htop _) hσi0.le)
        (Real.rpow_nonneg (h.votes.pos i _).le _)
        (mul_nonneg (pow_nonneg hq0.le s) (hu0 T).le)
    refine h1.trans (h2.le.trans (h3.trans (le_of_eq ?_)))
    ring
  obtain ⟨s, hs⟩ : ∃ s : ℕ,
      (top ^ W.σ i * u T) * (W.P.β j / W.P.β i) ^ s < fl ^ W.σ j := by
    have h1 : Tendsto (fun s : ℕ => (top ^ W.σ i * u T) * (W.P.β j / W.P.β i) ^ s)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul
        (top ^ W.σ i * u T)
    exact (h1.eventually_lt_const (Real.rpow_pos_of_pos hfl _)).exists
  linarith [hbound s]

/-- **In two outcomes, the less patient runs out in both (PROVED).**
Two outcomes in one band, with the same split and the same path of
compute, two distinguished savers in a general household set
differing in patience, curvatures above one, not asked equal, the less
patient doing some of the work. After every date, in each outcome
there is a later date at which the less patient holds no claims. A
second outcome in which the less patient eventually holds claims for
good does not exist, in either outcome. Two outcomes themselves are
neither given nor ruled out. -/
theorem pair_less_patient_runs_out [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (hβ : W.P.β j < W.P.β i) (hℓj : 0 < W.ℓ j)
    (h : Pair W c z a z' a' m0 M cT) (T : ℕ) :
    (∃ t, T ≤ t ∧ a j (at' t) = 0) ∧ ∃ t, T ≤ t ∧ a' j (at' t) = 0 :=
  ⟨less_patient_runs_out_unlike_curvature G h.one hk hβ hℓj T,
    less_patient_runs_out_unlike_curvature G h.two hk hβ hℓj T⟩

/-- **Stays out does not follow from the margin equations (NEGATIVE,
for the margin equations).** Paths at returns alternating between
`2` and `81 / 128`, patiences `8 / 9` and `25 / 32`, curvature `2`.
The more patient meets its margin equation at every date. The less
patient, on fixed pay `13 / 3`, carries claims at even dates and none
at odd dates, meets its margin equation at every date it carries, and
the margin inequality at every date. What each eats stays between a
fixed floor and a fixed top. The less patient runs out again and
again and comes back again and again. These are paths meeting the
equations, not an outcome of the core: the pay is assumed, and the
more patient's budget, clearing, the vote and the link from capital
to the return are absent. -/
theorem stays_out_NEGATIVE :
    ∃ ci cj aj r : ℕ → ℝ, ∃ βi βj σ y : ℝ,
      0 < βj ∧ βj < βi ∧ βi < 1 ∧ 1 < σ ∧ 0 < y ∧ (∀ t, 0 < r t) ∧
      (∀ t, 3 ≤ ci t ∧ ci t ≤ 4) ∧ (∀ t, 4 ≤ cj t ∧ cj t ≤ 5) ∧
      (∀ t, 0 ≤ aj t) ∧
      (∀ t, ci t ^ (-σ) = βi * r (t + 1) * ci (t + 1) ^ (-σ)) ∧
      (∀ t, βj * r (t + 1) * cj (t + 1) ^ (-σ) ≤ cj t ^ (-σ)) ∧
      (∀ t, 0 < aj t → cj t ^ (-σ) = βj * r (t + 1) * cj (t + 1) ^ (-σ)) ∧
      cj 0 = y - aj 0 ∧
      (∀ t, cj (t + 1) = y + r (t + 1) * aj t - aj (t + 1)) ∧
      (∀ T, ∃ t, T ≤ t ∧ aj t = 0) ∧ (∀ T, ∃ t, T ≤ t ∧ 0 < aj t) := by
  refine ⟨fun t => if Even t then 3 else 4,
    fun t => if Even t then 4 else 5,
    fun t => if Even t then 1 / 3 else 0,
    fun t => if Even t then 81 / 128 else 2,
    8 / 9, 25 / 32, 2, 13 / 3,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun t => by by_cases ht : Even t <;> simp [ht],
    fun t => by by_cases ht : Even t <;> simp [ht] <;> norm_num,
    fun t => by by_cases ht : Even t <;> simp [ht] <;> norm_num,
    fun t => by by_cases ht : Even t <;> simp [ht],
    ?_, ?_, ?_, by simp only [show Even (0 : ℕ) from ⟨0, by ring⟩, ite_true]; norm_num, ?_, ?_, ?_⟩
  · -- the more patient's margin equation at every date
    intro t
    have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) := fun x hx => by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by
        rw [Nat.even_add_one]; exact not_not_intro ht
      simp only [ht, ht1, ite_true, ite_false]
      rw [he 3 (by norm_num), he 4 (by norm_num)]
      norm_num
    · have ht1 : Even (t + 1) := by
        rw [Nat.even_add_one]; exact ht
      simp only [ht, ht1, ite_true, ite_false]
      rw [he 4 (by norm_num), he 3 (by norm_num)]
      norm_num
  · -- the less patient's margin inequality at every date
    intro t
    have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) := fun x hx => by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by
        rw [Nat.even_add_one]; exact not_not_intro ht
      simp only [ht, ht1, ite_true, ite_false]
      rw [he 4 (by norm_num), he 5 (by norm_num)]
      norm_num
    · have ht1 : Even (t + 1) := by
        rw [Nat.even_add_one]; exact ht
      simp only [ht, ht1, ite_true, ite_false]
      rw [he 5 (by norm_num), he 4 (by norm_num)]
      norm_num
  · -- and its margin equation at every date it carries claims
    intro t ht0
    have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) := fun x hx => by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by
        rw [Nat.even_add_one]; exact not_not_intro ht
      simp only [ht, ht1, ite_true, ite_false]
      rw [he 4 (by norm_num), he 5 (by norm_num)]
      norm_num
    · simp only [ht, ite_false] at ht0
      exact absurd ht0 (lt_irrefl 0)
  · -- the less patient's budget at every date
    intro t
    by_cases ht : Even t
    · have ht1 : ¬ Even (t + 1) := by
        rw [Nat.even_add_one]; exact not_not_intro ht
      simp only [ht, ht1, ite_true, ite_false]
      norm_num
    · have ht1 : Even (t + 1) := by
        rw [Nat.even_add_one]; exact ht
      simp only [ht, ht1, ite_true, ite_false]
      norm_num
  · -- out of claims at dates that never stop coming
    intro T
    refine ⟨2 * T + 1, by omega, ?_⟩
    have ht : ¬ Even (2 * T + 1) := by
      rintro ⟨k, hk⟩
      omega
    simp [ht]
  · -- and back in claims at dates that never stop coming
    intro T
    refine ⟨2 * (T + 1), by omega, ?_⟩
    have ht : Even (2 * (T + 1)) := ⟨T + 1, by ring⟩
    simp [ht]

/-- **The weighted ratio falls by at least the patience ratio while
the more patient holds (PROVED).** The reverse of `weighted_step_le`,
for two distinguished households in a general household set,
curvatures above one as `VoteBase` requires and not asked equal:
the more patient `i` holds claims at date `t`; the less patient `j`
need not hold anything. What `j` eats, to the power of its own
curvature, over what `i` eats, to the power of its own, is multiplied
by at least the ratio of the patiences at the next date. The return
is the same for both, so it cancels. -/
theorem weighted_step_ge (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1) {i j : I} {t : ℕ}
    (hi : 0 < a i (at' t)) :
    (W.P.β j / W.P.β i)
        * (eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i)
      ≤ eatN W c z a j (at' (t + 1)) ^ W.σ j
        / eatN W c z a i (at' (t + 1)) ^ W.σ i := by
  have hci : ∀ m, 0 < eatN W c z a i m := h.pos i
  have hcj : ∀ m, 0 < eatN W c z a j m := h.pos j
  have hβi : 0 < W.P.β i := b.reg.β_pos i
  have hβj : 0 < W.P.β j := b.reg.β_pos j
  -- the more patient holds, so its margin condition is an equality;
  -- the less patient's is the inequality every household satisfies
  have ei : eatN W c z a i (at' t) ^ (-W.σ i)
      = W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' (t + 1)) ^ (-W.σ i) :=
    euler_line b ho hk h hi
  have ej : W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' (t + 1)) ^ (-W.σ j)
      ≤ eatN W c z a j (at' t) ^ (-W.σ j) :=
    euler_ge b ho hk h j t
  have hR : 0 < W.r c z (at' (t + 1)) := by
    have h1 : (0 : ℝ) < W.P.β i * W.r c z (at' (t + 1))
        * eatN W c z a i (at' (t + 1)) ^ (-W.σ i) := by
      rw [← ei]; exact Real.rpow_pos_of_pos (hci _) _
    exact pos_of_mul_pos_right
      (pos_of_mul_pos_left h1 (Real.rpow_pos_of_pos (hci _) _).le) hβi.le
  -- both margin conditions read forwards
  have gi : eatN W c z a i (at' (t + 1)) ^ W.σ i
      = W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' t) ^ W.σ i := by
    have key : ∀ {A B β : ℝ}, 0 < β →
        A⁻¹ = β * W.r c z (at' (t + 1)) * B⁻¹ → B = β * W.r c z (at' (t + 1)) * A := by
      intro A B β hβ h1
      have h2 : B⁻¹ = A⁻¹ / (β * W.r c z (at' (t + 1))) := by
        rw [eq_div_iff (mul_ne_zero hβ.ne' hR.ne'), h1]
        ring
      calc B = (B⁻¹)⁻¹ := (inv_inv B).symm
        _ = (A⁻¹ / (β * W.r c z (at' (t + 1))))⁻¹ := congrArg Inv.inv h2
        _ = (β * W.r c z (at' (t + 1))) / A⁻¹ := inv_div _ _
        _ = β * W.r c z (at' (t + 1)) * A := div_inv_eq_mul _ _
    refine key hβi ?_
    rwa [Real.rpow_neg (hci _).le, Real.rpow_neg (hci _).le] at ei
  have gj : W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' t) ^ W.σ j
      ≤ eatN W c z a j (at' (t + 1)) ^ W.σ j := by
    rw [Real.rpow_neg (hcj _).le, Real.rpow_neg (hcj _).le] at ej
    have ej2 : (W.P.β j * W.r c z (at' (t + 1))) / eatN W c z a j (at' (t + 1)) ^ W.σ j
        ≤ 1 / eatN W c z a j (at' t) ^ W.σ j := by
      simpa [div_eq_mul_inv, one_div, mul_assoc] using ej
    have h3 := (div_le_div_iff₀ (Real.rpow_pos_of_pos (hcj _) _)
      (Real.rpow_pos_of_pos (hcj _) _)).1 ej2
    linarith
  calc (W.P.β j / W.P.β i)
        * (eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i)
      = (W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' t) ^ W.σ j)
          / (W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' t) ^ W.σ i) := by
        field_simp [hR.ne', hβi.ne', (Real.rpow_pos_of_pos (hci (at' t)) (W.σ i)).ne']
    _ ≤ eatN W c z a j (at' (t + 1)) ^ W.σ j
          / (W.P.β i * W.r c z (at' (t + 1)) * eatN W c z a i (at' t) ^ W.σ i) :=
        div_le_div_of_nonneg_right gj
          (mul_pos (mul_pos hβi hR) (Real.rpow_pos_of_pos (hci _) _)).le
    _ = eatN W c z a j (at' (t + 1)) ^ W.σ j
          / eatN W c z a i (at' (t + 1)) ^ W.σ i := by rw [gi]

/-- **Both holding, the weighted ratio falls by exactly the patience
ratio (PROVED).** `weighted_step_le` and `weighted_step_ge` together,
for two distinguished households in a general household set,
curvatures above one as `VoteBase` requires and not asked equal.
The ratio can climb back only on dates the more patient holds and the
less patient does not. -/
theorem weighted_step_eq (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1) {i j : I} {t : ℕ}
    (hi : 0 < a i (at' t)) (hj : 0 < a j (at' t)) :
    eatN W c z a j (at' (t + 1)) ^ W.σ j / eatN W c z a i (at' (t + 1)) ^ W.σ i
      = (W.P.β j / W.P.β i)
        * (eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i) :=
  le_antisymm (weighted_step_le b ho h hk hj) (weighted_step_ge b ho h hk hi)

/-- **Somebody holds claims at every date (PROVED).** In an outcome in
the band, the claims carried out at a date add up to a number at
least the floor of the band, by clearing, so they are not all zero.
The floor is paid for by the band; nothing named here is received
from nowhere, the levy netted inside return and pay, NOWHERE as
in `ret_ge_band`. -/
theorem somebody_holds (G : Givens W lbar k m0 M cT e)
    (h : Out W c z a m0 M cT) (t : ℕ) : ∃ m, 0 < a m (at' t) := by
  by_contra hno
  push Not at hno
  have hz : ∀ m, a m (at' t) = 0 := fun m =>
    le_antisymm (hno m) (h.votes.limits m _).1
  have hclear := h.votes.clear (at' t)
  rw [sum_eq_zero fun m _ => hz m] at hclear
  have hband := (h.band (at' t)).1
  linarith [G.m0_pos]

/-- **With two households, a date the less patient is out is a
reverse-step date (PROVED).** Somebody holds at that date by
`somebody_holds`, and it is not the less patient, so it is the more
patient, and `weighted_step_ge` applies: the weighted ratio is
multiplied by at least the ratio of the patiences. -/
theorem two_person_out_step_ge [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    {t : ℕ} (hj : a j (at' t) = 0) :
    (W.P.β j / W.P.β i)
        * (eatN W c z a j (at' t) ^ W.σ j / eatN W c z a i (at' t) ^ W.σ i)
      ≤ eatN W c z a j (at' (t + 1)) ^ W.σ j
        / eatN W c z a i (at' (t + 1)) ^ W.σ i := by
  obtain ⟨m, hm⟩ := somebody_holds G h t
  rcases h2 m with rfl | rfl
  · exact weighted_step_ge G.base G.ok h.votes hk hm
  · rw [hj] at hm
    exact absurd hm (lt_irrefl 0)

/-- **Coming back eats below pay, and needs the return held down
(PROVED).** If the less patient holds nothing at date `t` and holds
claims at date `t + 1`, then at date `t + 1` it eats less than its
pay there: no claims come into that date, and the claims it carries
out are taken off its pay in its budget. And its patience times the
return into date `t + 1` is at most what it eats there over what it
ate at date `t`, to its curvature, by its margin inequality. A return
into the comeback date above that eating ratio rules the comeback
out. The pay and the return are the outcome's own. -/
theorem come_back_eats_below_pay (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1)
    {j : I} {t : ℕ} (hj : a j (at' t) = 0) (hj1 : 0 < a j (at' (t + 1))) :
    eatN W c z a j (at' (t + 1)) < W.y c z j (at' (t + 1))
      ∧ W.P.β j * W.r c z (at' (t + 1))
        ≤ (eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t)) ^ W.σ j := by
  have hcj : ∀ m, 0 < eatN W c z a j m := h.pos j
  constructor
  · show W.r c z (at' (t + 1)) * ain (W.house c) j (a j) (at' (t + 1))
        + W.y c z j (at' (t + 1)) - a j (at' (t + 1)) < W.y c z j (at' (t + 1))
    rw [CompleteLoopLongShare.ain_succ, hj]
    simp
    exact hj1
  · have ej : W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' (t + 1)) ^ (-W.σ j)
        ≤ eatN W c z a j (at' t) ^ (-W.σ j) :=
      euler_ge b ho hk h j t
    rw [Real.rpow_neg (hcj _).le, Real.rpow_neg (hcj _).le] at ej
    have ej2 : (W.P.β j * W.r c z (at' (t + 1))) / eatN W c z a j (at' (t + 1)) ^ W.σ j
        ≤ 1 / eatN W c z a j (at' t) ^ W.σ j := by
      simpa [div_eq_mul_inv, one_div, mul_assoc] using ej
    have h3 := (div_le_div_iff₀ (Real.rpow_pos_of_pos (hcj _) _)
      (Real.rpow_pos_of_pos (hcj _) _)).1 ej2
    rw [Real.div_rpow (hcj _).le (hcj _).le,
      le_div_iff₀ (Real.rpow_pos_of_pos (hcj _) _)]
    linarith

/-- **In two outcomes, out for good or back again and again, in each
(PROVED).** Two outcomes in one band, with the same split and the
same path of compute, two distinguished savers in a general
household set differing in patience, curvatures above one, not
asked equal, the less patient doing some of the work. In each outcome
the less patient holds no claims at dates that never stop coming,
and in each it either stays out from some date on or comes back at
dates that never stop coming. There is no third shape, and which
shape occurs is not decided here. Two outcomes themselves are
neither given nor ruled out. -/
theorem pair_out_for_good_or_back [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (hβ : W.P.β j < W.P.β i) (hℓj : 0 < W.ℓ j)
    (h : Pair W c z a z' a' m0 M cT) :
    ((∃ T, ∀ t, T ≤ t → a j (at' t) = 0)
      ∨ (∀ T, ∃ t, T ≤ t ∧ 0 < a j (at' t)))
    ∧ ((∃ T, ∀ t, T ≤ t → a' j (at' t) = 0)
      ∨ (∀ T, ∃ t, T ≤ t ∧ 0 < a' j (at' t)))
    ∧ (∀ T, ∃ t, T ≤ t ∧ a j (at' t) = 0)
    ∧ (∀ T, ∃ t, T ≤ t ∧ a' j (at' t) = 0) := by
  have shape : ∀ {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ},
      Out W c z a m0 M cT →
      (∃ T, ∀ t, T ≤ t → a j (at' t) = 0)
        ∨ (∀ T, ∃ t, T ≤ t ∧ 0 < a j (at' t)) := by
    intro z a ha
    by_cases hstay : ∃ T, ∀ t, T ≤ t → a j (at' t) = 0
    · exact Or.inl hstay
    · refine Or.inr fun T => ?_
      push Not at hstay
      obtain ⟨t, htT, ht0⟩ := hstay T
      exact ⟨t, htT, lt_of_le_of_ne (ha.votes.limits j _).1 (Ne.symm ht0)⟩
  exact ⟨shape h.one, shape h.two,
    fun T => (pair_less_patient_runs_out G hk hβ hℓj h T).1,
    fun T => (pair_less_patient_runs_out G hk hβ hℓj h T).2⟩

/-- **Stays out also occurs at the margin level (witness).** Paths at
a fixed return of `9 / 8`, patiences `8 / 9` and `25 / 32`,
curvature `2`. The more patient eats `3` at every date and meets its
margin equation at every date. The less patient eats its pay of `4`
and holds nothing at any date, meeting the margin inequality and its
budget at every date. What each eats stays between the same floor
and top as in `stays_out_NEGATIVE`. These are paths meeting the
equations, not an outcome of the core: the pay is assumed, and the
more patient's budget, clearing, the vote and the link from capital
to the return are absent. With `stays_out_NEGATIVE`, both shapes of
`pair_out_for_good_or_back` occur at the margin level. -/
theorem stays_out_witness :
    ∃ ci cj aj r : ℕ → ℝ, ∃ βi βj σ y : ℝ,
      0 < βj ∧ βj < βi ∧ βi < 1 ∧ 1 < σ ∧ 0 < y ∧ (∀ t, 0 < r t) ∧
      (∀ t, 3 ≤ ci t ∧ ci t ≤ 4) ∧ (∀ t, 4 ≤ cj t ∧ cj t ≤ 5) ∧
      (∀ t, 0 ≤ aj t) ∧
      (∀ t, ci t ^ (-σ) = βi * r (t + 1) * ci (t + 1) ^ (-σ)) ∧
      (∀ t, βj * r (t + 1) * cj (t + 1) ^ (-σ) ≤ cj t ^ (-σ)) ∧
      (∀ t, 0 < aj t → cj t ^ (-σ) = βj * r (t + 1) * cj (t + 1) ^ (-σ)) ∧
      cj 0 = y - aj 0 ∧
      (∀ t, cj (t + 1) = y + r (t + 1) * aj t - aj (t + 1)) ∧
      (∀ T, ∃ t, T ≤ t ∧ aj t = 0) ∧ (∀ t, aj t = 0) := by
  have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) := fun x hx => by
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
  refine ⟨fun _ => 3, fun _ => 4, fun _ => 0, fun _ => 9 / 8,
    8 / 9, 25 / 32, 2, 4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun t => by norm_num,
    fun t => by norm_num,
    fun t => by norm_num,
    fun t => le_rfl,
    fun t => by rw [he 3 (by norm_num)]; norm_num,
    fun t => by rw [he 4 (by norm_num)]; norm_num,
    fun t ht0 => absurd ht0 (lt_irrefl 0),
    by norm_num,
    fun t => by norm_num,
    fun T => ⟨T, le_rfl, rfl⟩,
    fun t => rfl⟩

/-- **A holder pins the return to its eating growth (PROVED).** If a
household holds claims at date `t`, its patience times the return
into date `t + 1` is exactly what it eats at date `t + 1` over what
it eats at date `t`, to its curvature, by its margin equation
`CompleteLoopLongShare.euler_line`. So two outcomes in which the
same household holds at a date and the returns into the next date
differ are outcomes in which that household's eating growth differs
there; the return is the outcome's own, nothing is assumed. -/
theorem holder_return_eq (b : VoteBase W.toVData lbar)
    (ho : InfOK W lbar k) (h : W.VoteEq c z a) (hk : ∀ n, W.kap n = 1)
    {j : I} {t : ℕ} (hj : 0 < a j (at' t)) :
    W.P.β j * W.r c z (at' (t + 1))
      = (eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t)) ^ W.σ j := by
  have hcj : ∀ m, 0 < eatN W c z a j m := h.pos j
  have ej : eatN W c z a j (at' t) ^ (-W.σ j)
      = W.P.β j * W.r c z (at' (t + 1)) * eatN W c z a j (at' (t + 1)) ^ (-W.σ j) :=
    euler_line b ho hk h hj
  rw [Real.rpow_neg (hcj _).le, Real.rpow_neg (hcj _).le] at ej
  have ej2 : (1 : ℝ) / eatN W c z a j (at' t) ^ W.σ j
      = (W.P.β j * W.r c z (at' (t + 1))) / eatN W c z a j (at' (t + 1)) ^ W.σ j := by
    simpa [div_eq_mul_inv, one_div, mul_assoc] using ej
  have h3 := (div_eq_div_iff (Real.rpow_pos_of_pos (hcj _) _).ne'
    (Real.rpow_pos_of_pos (hcj _) _).ne').1 ej2
  rw [Real.div_rpow (hcj _).le (hcj _).le,
    eq_div_iff (Real.rpow_pos_of_pos (hcj _) _).ne']
  linarith

/-- **With two households, the more patient holds again and again
(PROVED).** The less patient is out at dates that never stop coming
by `less_patient_runs_out_unlike_curvature`, somebody holds at each
such date by `somebody_holds`, and with only the two households that
somebody is the more patient. It is not shown that the more patient
holds at every late date, and no such claim is made. -/
theorem two_person_more_patient_holds_often [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓj : 0 < W.ℓ j) (T : ℕ) :
    ∃ t, T ≤ t ∧ 0 < a i (at' t) := by
  obtain ⟨t, htT, ht0⟩ :=
    less_patient_runs_out_unlike_curvature G h hk hβ hℓj T
  obtain ⟨m, hm⟩ := somebody_holds G h t
  rcases h2 m with rfl | rfl
  · exact ⟨t, htT, hm⟩
  · rw [ht0] at hm
    exact absurd hm (lt_irrefl 0)

/-- **In two outcomes with two households, the more patient holds
again and again in both (PROVED).**
`two_person_more_patient_holds_often` applied to each outcome of the
pair. -/
theorem pair_more_patient_holds_often [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓj : 0 < W.ℓ j)
    (h : Pair W c z a z' a' m0 M cT) (T : ℕ) :
    (∃ t, T ≤ t ∧ 0 < a i (at' t)) ∧ ∃ t, T ≤ t ∧ 0 < a' i (at' t) :=
  ⟨two_person_more_patient_holds_often G h.one hk h2 hβ hℓj T,
    two_person_more_patient_holds_often G h.two hk h2 hβ hℓj T⟩

/-- **With two households, a date the less patient is out is a date the
more patient holds all the claims there are (PROVED).** Clearing
(`VoteEq.clear`) adds the two holdings to the capital carried out of
that date, the less patient's part is nothing, so the more patient's
part is the whole of it, and the band bounds it. Nothing is received:
the capital is the outcome's own, paid for by clearing against the
band (`Out.band`). -/
theorem two_person_out_holds_all (h : Out W c z a m0 M cT) {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hij : i ≠ j) {t : ℕ} (hj : a j (at' t) = 0) :
    a i (at' t) = z (at' t) 0 ∧ m0 ≤ a i (at' t) ∧ a i (at' t) ≤ M := by
  have huniv : (Finset.univ : Finset I) = {i, j} := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_iff]
    exact h2 m
  have hclear := h.votes.clear (at' t)
  rw [huniv, Finset.sum_pair hij, hj, add_zero] at hclear
  refine ⟨hclear.symm, ?_, ?_⟩ <;> rw [← hclear]
  · exact (h.band (at' t)).1
  · exact (h.band (at' t)).2

/-- **In two outcomes with two households, each outcome has dates
that never stop coming at which the more patient holds all the claims
there are (PROVED).** The less patient is out at such dates in each
outcome by `pair_less_patient_runs_out`, and at those dates the more
patient holds the whole capital by `two_person_out_holds_all`. The
dates in the two outcomes need not be the same dates, and the capital
at them need not agree. That agreement is the pin the tail theorem
below needs, and it is not given here. -/
theorem pair_sole_holder_often [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓj : 0 < W.ℓ j)
    (h : Pair W c z a z' a' m0 M cT) (T : ℕ) :
    (∃ t, T ≤ t ∧ a j (at' t) = 0 ∧ a i (at' t) = z (at' t) 0)
      ∧ ∃ t, T ≤ t ∧ a' j (at' t) = 0 ∧ a' i (at' t) = z' (at' t) 0 := by
  have hij : i ≠ j := fun he => by
    rw [he] at hβ
    exact lt_irrefl _ hβ
  obtain ⟨⟨t, htT, ht0⟩, ⟨t', htT', ht0'⟩⟩ :=
    pair_less_patient_runs_out G hk hβ hℓj h T
  exact ⟨⟨t, htT, ht0,
      (two_person_out_holds_all h.one h2 hij ht0).1⟩,
    ⟨t', htT', ht0',
      (two_person_out_holds_all h.two h2 hij ht0').1⟩⟩

/-- **The sole saver's tail, as one side of `one_path` (PROVED).**
Two households, financing open, the less patient out from date `T`
on, so the more patient holds all the claims from `T` on by
`two_person_out_holds_all` and saves rightly at the margin at every
date from `T + 1` on by `CompleteLoopLongShare.euler_line`, which
needs only that date's holding, not holding at every date there has
been. Read from `T + 1` on, that is a `Side` of
`CoreOneWhenUnlike.one_path`, with price one, since financing is
open. The floor under what the more patient eats is paid for by its
pay (`CompleteLoopAmendForever.income_floor` and `even_floor`, with
its own curvature), which is why the more patient is asked to do
some of the work. The top is paid for by the band
(`Givens.eat_top`, with the claims added up by `CoreReads.ain_sum`).
No other quantity named here is received, pay and return net of
the levy, whose part is NOWHERE as in `ret_ge_band`. Reuse, not
re-proof: the margin equation is `euler_line`, the floor and top are
the ones `less_patient_runs_out_unlike_curvature` already pays for. -/
theorem tail_side [W.Plain] (G : Givens W lbar k m0 M cT e)
    (h : Out W c z a m0 M cT) (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j) (hij : i ≠ j)
    (hℓi : 0 < W.ℓ i) {T : ℕ}
    (hout : ∀ t, T ≤ t → a j (at' t) = 0) :
    ∃ fl > 0, ∀ f, f ≤ fl →
      Side (S := Unit) (W.σ i) (W.P.β i) f
        (((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1) * M
          + W.prod.ω * W.prod.top M)
        (1 - W.P.δ) 0 (fun _ => 0) (fun _ => False) (fun _ => 1)
        (fun n => ain (W.house c) i (a i) (at' (n.1 + T + 1)))
        (fun n => a i (at' (n.1 + T + 1)))
        (fun n => eatN W c z a i (at' (n.1 + T + 1)))
        (fun _ => 1)
        (fun n => W.r c z (at' (n.1 + T + 1)) - (1 - W.P.δ)) := by
  have sole : ∀ t, T ≤ t → a i (at' t) = z (at' t) 0 := fun t ht =>
    (two_person_out_holds_all h h2 hij (hout t ht)).1
  obtain ⟨ylow, hylow, hy⟩ := CompleteLoopAmendForever.income_floor
    G.base G.ok G.m0_pos G.cT_pos h.votes.split_mem
    (fun n => (h.band n).1) (fun n => h.cap n) i hℓi
  have hr : ∀ n, 0 ≤ W.r c z n := fun n => by
    have h1 := (G.ret_le h n).1
    linarith [G.base.δ_lt_one]
  have hfl : ∀ n, ylow * (1 - W.P.β i) ^ (1 / (W.σ i - 1))
      ≤ eatN W c z a i n :=
    fun n => even_floor G.base G.ok h.votes hr hylow hy n
  have hain : ∀ n, ain (W.house c) i (a i) n ≤ M := by
    intro n
    have h1 : ain (W.house c) i (a i) n
        ≤ ∑ t, ain (W.house c) t (a t) n :=
      single_le_sum (f := fun t => ain (W.house c) t (a t) n)
        (fun t _ => CoreReads.ain_nonneg G.base
          (fun m => (h.votes.limits t m).1) n) (mem_univ i)
    rw [CoreReads.ain_sum G.base h.votes.clear n] at h1
    exact h1.trans (G.K_in h n).2
  refine ⟨ylow * (1 - W.P.β i) ^ (1 / (W.σ i - 1)), mul_pos hylow
    (Real.rpow_pos_of_pos (by linarith [G.base.β_lt_one i]) _),
    fun f hf => ?_⟩
  refine
    { next := fun n s => ?_
      eat := fun _ => ⟨hf.trans (hfl _), G.eat_top h i _ (hain _)⟩
      price := fun _ => le_rfl
      pay := fun _ => G.pay_pos h _
      euler := fun n => ?_
      full := fun _ hn => (hn rfl).elim
      keep := fun _ hs => hs.elim }
  · show ain (W.house c) i (a i) (at' ((ich n s).1 + T + 1))
      = a i (at' (n.1 + T + 1))
    have hd : (ich n s).1 + T + 1 = (n.1 + T + 1) + 1 := by
      show n.1 + 1 + T + 1 = (n.1 + T + 1) + 1
      omega
    rw [hd]
    exact CompleteLoopLongShare.ain_succ i (a i) (n.1 + T + 1)
  · have su : ∀ g : Unit → ℝ, ∑ s, g s = g () :=
      fun g => Fintype.sum_unique g
    have ha : 0 < a i (at' (n.1 + T + 1)) := by
      rw [sole _ (by omega)]
      exact G.m0_pos.trans_le (h.band _).1
    have e : eatN W c z a i (at' (n.1 + T + 1)) ^ (-W.σ i)
        = W.P.β i * W.r c z (at' ((n.1 + T + 1) + 1))
          * eatN W c z a i (at' ((n.1 + T + 1) + 1)) ^ (-W.σ i) :=
      euler_line G.base G.ok hk h.votes ha
    show (1 : ℝ) * (eatN W c z a i (at' (n.1 + T + 1)) ^ (-W.σ i) * 1)
      = W.P.β i * ∑ s, (1 : ℝ)
        * (eatN W c z a i (at' ((ich n s).1 + T + 1)) ^ (-W.σ i)
          * ((W.r c z (at' ((ich n s).1 + T + 1)) - (1 - W.P.δ))
            + (1 - W.P.δ) * 1))
    rw [su]
    have hd : (ich n ()).1 + T + 1 = (n.1 + T + 1) + 1 := by
      show n.1 + 1 + T + 1 = (n.1 + T + 1) + 1
      omega
    rw [hd, e]
    ring

/-- **The gap between two sole-saver tails (PROVED).** Two outcomes
in one band, with the same split and the same path of compute, two
households, the less patient out from date `T` on in both. From
`T + 1` on the more patient's claims coming in are the whole capital
coming in, in each outcome: they are what it carried out of the
date before, which by `two_person_out_holds_all` is the whole
capital carried out of that date. So the gap `Pair.more_made` and
`Pair.ret_falls` already prove for capital is a gap for the sole
saver's claims, eating and return, in the form
`CoreOneWhenUnlike.one_path` takes. The wage part of what the sole
saver eats is its part of the wage, by `VInf.Plain.y`. Nothing is
received that those two theorems and clearing do not pay for. -/
theorem tail_gap [W.Plain] (G : Givens W lbar k m0 M cT e)
    (h : Pair W c z a z' a' m0 M cT)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j) (hij : i ≠ j) {T : ℕ}
    (hout : ∀ t, T ≤ t → a j (at' t) = 0)
    (hout' : ∀ t, T ≤ t → a' j (at' t) = 0) :
    Gap (S := Unit) (fall W lbar m0 M cT e) (1 - W.P.δ)
      (fun n => ain (W.house c) i (a i) (at' (n.1 + T + 1)))
      (fun n => a i (at' (n.1 + T + 1)))
      (fun n => eatN W c z a i (at' (n.1 + T + 1)))
      (fun n => W.r c z (at' (n.1 + T + 1)) - (1 - W.P.δ))
      (fun n => ain (W.house c) i (a' i) (at' (n.1 + T + 1)))
      (fun n => a' i (at' (n.1 + T + 1)))
      (fun n => eatN W c z' a' i (at' (n.1 + T + 1)))
      (fun n => W.r c z' (at' (n.1 + T + 1)) - (1 - W.P.δ)) := by
  have sole : ∀ t, T ≤ t → a i (at' t) = z (at' t) 0 := fun t ht =>
    (two_person_out_holds_all h.one h2 hij (hout t ht)).1
  have sole' : ∀ t, T ≤ t → a' i (at' t) = z' (at' t) 0 := fun t ht =>
    (two_person_out_holds_all h.two h2 hij (hout' t ht)).1
  have hAeq : ∀ n : IHist Unit, ain (W.house c) i (a i) (at' (n.1 + T + 1))
      = kN (W.full c) plain z (at' (n.1 + T + 1)) := by
    intro n
    have e1 : ain (W.house c) i (a i) (at' (n.1 + T + 1))
        = z (at' (n.1 + T)) 0 := by
      show ain (W.house c) i (a i) (at' ((n.1 + T) + 1)) = _
      rw [CompleteLoopLongShare.ain_succ, sole _ (by omega)]
    have e2 : kN (W.full c) plain z (at' (n.1 + T + 1))
        = z (at' (n.1 + T)) 0 := by
      show kN (W.full c) plain z (at' ((n.1 + T) + 1)) = _
      rw [← CompleteLoopLongShare.at_succ]
      exact CoreForgetsStart.kN_ich W c z (at' (n.1 + T)) ()
    rw [e1, e2]
  have hAeq' : ∀ n : IHist Unit, ain (W.house c) i (a' i) (at' (n.1 + T + 1))
      = kN (W.full c) plain z' (at' (n.1 + T + 1)) := by
    intro n
    have e1 : ain (W.house c) i (a' i) (at' (n.1 + T + 1))
        = z' (at' (n.1 + T)) 0 := by
      show ain (W.house c) i (a' i) (at' ((n.1 + T) + 1)) = _
      rw [CompleteLoopLongShare.ain_succ, sole' _ (by omega)]
    have e2 : kN (W.full c) plain z' (at' (n.1 + T + 1))
        = z' (at' (n.1 + T)) 0 := by
      show kN (W.full c) plain z' (at' ((n.1 + T) + 1)) = _
      rw [← CompleteLoopLongShare.at_succ]
      exact CoreForgetsStart.kN_ich W c z' (at' (n.1 + T)) ()
    rw [e1, e2]
  obtain ⟨-, -, hf⟩ := G.top_ret
  refine ⟨fun n hA => ?_, fun n hA => ?_⟩
  · have hK : kN (W.full c) plain z (at' (n.1 + T + 1))
        ≤ kN (W.full c) plain z' (at' (n.1 + T + 1)) := by
      rw [← hAeq n, ← hAeq' n]
      exact hA
    obtain ⟨k1, k2⟩ := h.more_made G hK
    have e1 : a i (at' (n.1 + T + 1))
        + eatN W c z a i (at' (n.1 + T + 1))
        = W.r c z (at' (n.1 + T + 1))
          * ain (W.house c) i (a i) (at' (n.1 + T + 1))
          + W.ℓ i * wgN (W.full c) plain z (at' (n.1 + T + 1)) := by
      show a i (at' (n.1 + T + 1))
          + (W.r c z (at' (n.1 + T + 1))
            * ain (W.house c) i (a i) (at' (n.1 + T + 1))
            + W.y c z i (at' (n.1 + T + 1)) - a i (at' (n.1 + T + 1)))
        = _
      rw [VInf.Plain.y]
      ring
    have e2 : a' i (at' (n.1 + T + 1))
        + eatN W c z' a' i (at' (n.1 + T + 1))
        = W.r c z' (at' (n.1 + T + 1))
          * ain (W.house c) i (a' i) (at' (n.1 + T + 1))
          + W.ℓ i * wgN (W.full c) plain z' (at' (n.1 + T + 1)) := by
      show a' i (at' (n.1 + T + 1))
          + (W.r c z' (at' (n.1 + T + 1))
            * ain (W.house c) i (a' i) (at' (n.1 + T + 1))
            + W.y c z' i (at' (n.1 + T + 1))
            - a' i (at' (n.1 + T + 1)))
        = _
      rw [VInf.Plain.y]
      ring
    show a i (at' (n.1 + T + 1)) + eatN W c z a i (at' (n.1 + T + 1))
        + (1 - W.P.δ) * (ain (W.house c) i (a' i) (at' (n.1 + T + 1))
          - ain (W.house c) i (a i) (at' (n.1 + T + 1)))
      ≤ a' i (at' (n.1 + T + 1))
        + eatN W c z' a' i (at' (n.1 + T + 1))
    rw [e1, e2, hAeq n, hAeq' n]
    have k3 := mul_le_mul_of_nonneg_left k2 (G.base.ℓ_nonneg i)
    linarith
  · have hK : kN (W.full c) plain z (at' (n.1 + T + 1))
        ≤ kN (W.full c) plain z' (at' (n.1 + T + 1)) := by
      rw [← hAeq n, ← hAeq' n]
      exact hA
    have k1 := h.ret_falls G hK
    have hd0 : 0 < 1 - W.P.δ := by linarith [G.base.δ_lt_one]
    have k2 := mul_nonneg (mul_nonneg hf.le (sub_nonneg.2 hK)) hd0.le
    show (1 + fall W lbar m0 M cT e
          * (ain (W.house c) i (a' i) (at' (n.1 + T + 1))
            - ain (W.house c) i (a i) (at' (n.1 + T + 1))))
        * (W.r c z' (at' (n.1 + T + 1)) - (1 - W.P.δ))
        ≤ W.r c z (at' (n.1 + T + 1)) - (1 - W.P.δ)
      ∧ (1 + fall W lbar m0 M cT e
          * (ain (W.house c) i (a' i) (at' (n.1 + T + 1))
            - ain (W.house c) i (a i) (at' (n.1 + T + 1))))
        * ((W.r c z' (at' (n.1 + T + 1)) - (1 - W.P.δ)) + (1 - W.P.δ))
        ≤ (W.r c z (at' (n.1 + T + 1)) - (1 - W.P.δ)) + (1 - W.P.δ)
    rw [hAeq n, hAeq' n]
    constructor
    · linarith
    · simp only [sub_add_cancel]
      exact k1

/-- **Two outcomes that stay out agree from then on, if capital
agrees when the staying out starts (PROVED).** A certain future
with financing open, exactly two households of unlike patience,
curvatures above one, not asked equal, the more patient doing
some of the work. Two outcomes in
one band, with the same split and the same path of compute. In both
the less patient holds no claims from date `T` on, and the capital
carried out of date `T` is the same in both. Then capital and both
households' claims agree at every date from `T` on, and what each
eats agrees at every later date. This is
`CoreOneWhenUnlike.one_path` read on the two sole-saver tails
(`tail_side`, `tail_gap`): the claims coming into date `T + 1` are
the capital carried out of date `T`, so the agreement asked for is
exactly the one start `one_path` needs, and no other agreement is
assumed. What is eaten at date `T` itself is not claimed, and
nothing before `T` is claimed. Whether capital at `T` must agree
when the less patient stays out in both outcomes is not shown here,
and by `sole_holder_capital_not_pinned_NEGATIVE` it does not follow
from the margin equations, the sole saver's budget and holding all
the claims alone: there the pay and the return are not tied to
capital. Two outcomes themselves are neither given nor ruled out. -/
theorem tail_one_outcome [W.Plain] (G : Givens W lbar k m0 M cT e)
    (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓi : 0 < W.ℓ i)
    (h : Pair W c z a z' a' m0 M cT) {T : ℕ}
    (hout : ∀ t, T ≤ t → a j (at' t) = 0)
    (hout' : ∀ t, T ≤ t → a' j (at' t) = 0)
    (hcap : z (at' T) 0 = z' (at' T) 0) :
    (∀ t, T ≤ t → z (at' t) 0 = z' (at' t) 0)
      ∧ (∀ t, T ≤ t → a i (at' t) = a' i (at' t))
      ∧ (∀ t, T ≤ t → a j (at' t) = a' j (at' t))
      ∧ ∀ t, T < t →
        eatN W c z a i (at' t) = eatN W c z' a' i (at' t)
        ∧ eatN W c z a j (at' t) = eatN W c z' a' j (at' t) := by
  have hij : i ≠ j := fun he => by
    rw [he] at hβ
    exact lt_irrefl _ hβ
  have sole : ∀ t, T ≤ t → a i (at' t) = z (at' t) 0 := fun t ht =>
    (two_person_out_holds_all h.one h2 hij (hout t ht)).1
  have sole' : ∀ t, T ≤ t → a' i (at' t) = z' (at' t) 0 := fun t ht =>
    (two_person_out_holds_all h.two h2 hij (hout' t ht)).1
  obtain ⟨f1, p1, q1⟩ := tail_side G h.one hk h2 hij hℓi hout
  obtain ⟨f2, p2, q2⟩ := tail_side G h.two hk h2 hij hℓi hout'
  obtain ⟨-, -, hf⟩ := G.top_ret
  have key := one_path (row := fun _ => 0) (shut := fun _ => False)
    (p := fun _ => 1)
    (by linarith [G.base.σ_gt_one i]) (G.base.reg.β_pos i)
    (by linarith [G.base.δ_lt_one]) (by linarith [G.base.δ_pos])
    hf (lt_min p1 p2) (fun _ => le_rfl) (fun _ _ hs => hs.elim)
    (fun _ => one_pos)
    (q1 _ (min_le_left _ _)) (q2 _ (min_le_right _ _))
    (tail_gap G h h2 hij hout hout')
    (tail_gap G h.swap h2 hij hout' hout)
    (fun n hn => by
      have hn0 : n.1 = 0 := by
        by_contra hne
        have hpar : ipar n = some (at' (n.1 - 1)) := by
          conv_lhs => rw [CompleteLoopLongShare.at_eq n,
            show n.1 = (n.1 - 1) + 1 by omega,
            ← CompleteLoopLongShare.at_succ]
          exact ipar_ich _ _
        rw [hn] at hpar
        cases hpar
      show ain (W.house c) i (a i) (at' (n.1 + T + 1))
        = ain (W.house c) i (a' i) (at' (n.1 + T + 1))
      rw [hn0]
      simp only [zero_add]
      rw [CompleteLoopLongShare.ain_succ,
        CompleteLoopLongShare.ain_succ, sole T le_rfl, sole' T le_rfl,
        hcap])
  have hz : ∀ t, T ≤ t → z (at' t) 0 = z' (at' t) 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | _ht1
    · exact hcap
    · obtain ⟨s, rfl⟩ : ∃ s, t = T + 1 + s := ⟨t - (T + 1), by omega⟩
      have h1 := (key (at' s)).2.1
      show z (at' (T + 1 + s)) 0 = z' (at' (T + 1 + s)) 0
      have hd : T + 1 + s = s + T + 1 := by omega
      rw [hd, ← sole _ (by omega), ← sole' _ (by omega)]
      exact h1
  refine ⟨hz, fun t ht => by rw [sole t ht, sole' t ht, hz t ht],
    fun t ht => by rw [hout t ht, hout' t ht], fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = T + 1 + s := ⟨t - (T + 1), by omega⟩
  have hd : T + 1 + s = s + T + 1 := by omega
  constructor
  · have h1 := (key (at' s)).2.2
    show eatN W c z a i (at' (T + 1 + s))
      = eatN W c z' a' i (at' (T + 1 + s))
    rw [hd]
    exact h1
  · have hK : kN (W.full c) plain z (at' (T + 1 + s))
        = kN (W.full c) plain z' (at' (T + 1 + s)) := by
      have e1 : kN (W.full c) plain z (at' (T + 1 + s))
          = z (at' (T + s)) 0 := by
        rw [show T + 1 + s = (T + s) + 1 by omega,
          ← CompleteLoopLongShare.at_succ]
        exact CoreForgetsStart.kN_ich W c z (at' (T + s)) ()
      have e2 : kN (W.full c) plain z' (at' (T + 1 + s))
          = z' (at' (T + s)) 0 := by
        rw [show T + 1 + s = (T + s) + 1 by omega,
          ← CompleteLoopLongShare.at_succ]
        exact CoreForgetsStart.kN_ich W c z' (at' (T + s)) ()
      rw [e1, e2]
      exact hz _ (by omega)
    obtain ⟨hr, hw⟩ := h.same_nums G hK
    have hain : ain (W.house c) j (a j) (at' (T + 1 + s)) = 0 := by
      rw [show T + 1 + s = (T + s) + 1 by omega,
        CompleteLoopLongShare.ain_succ, hout _ (by omega)]
    have hain' : ain (W.house c) j (a' j) (at' (T + 1 + s)) = 0 := by
      rw [show T + 1 + s = (T + s) + 1 by omega,
        CompleteLoopLongShare.ain_succ, hout' _ (by omega)]
    show W.r c z (at' (T + 1 + s))
          * ain (W.house c) j (a j) (at' (T + 1 + s))
          + W.y c z j (at' (T + 1 + s)) - a j (at' (T + 1 + s))
        = W.r c z' (at' (T + 1 + s))
          * ain (W.house c) j (a' j) (at' (T + 1 + s))
          + W.y c z' j (at' (T + 1 + s)) - a' j (at' (T + 1 + s))
    rw [hain, hain', hout _ (by omega), hout' _ (by omega), hr,
      VInf.Plain.y, VInf.Plain.y, hw]

/-- **Two outcomes that stay out cannot cross (PROVED).** As
`tail_one_outcome`, but capital at date `T` is only ordered, not
equal. Then capital and the more patient's claims stay ordered
that way at every date from `T` on, and what the more patient eats
stays ordered at every later date. This is
`CoreOneWhenUnlike.next_le` and `CoreOneWhenUnlike.eat_le` read on
the two sole-saver tails (`tail_side`, `tail_gap`), stepped date by
date. Whether capital at `T` must agree is still not shown, and by
`sole_holder_capital_not_pinned_NEGATIVE` it does not follow from
the margin equations, the sole saver's budget and holding all the
claims alone. Two outcomes themselves are neither given nor ruled
out. -/
theorem tail_ordered [W.Plain] (G : Givens W lbar k m0 M cT e)
    (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓi : 0 < W.ℓ i)
    (h : Pair W c z a z' a' m0 M cT) {T : ℕ}
    (hout : ∀ t, T ≤ t → a j (at' t) = 0)
    (hout' : ∀ t, T ≤ t → a' j (at' t) = 0)
    (hcap : z (at' T) 0 ≤ z' (at' T) 0) :
    (∀ t, T ≤ t → z (at' t) 0 ≤ z' (at' t) 0)
      ∧ (∀ t, T ≤ t → a i (at' t) ≤ a' i (at' t))
      ∧ ∀ t, T < t →
        eatN W c z a i (at' t) ≤ eatN W c z' a' i (at' t) := by
  have hij : i ≠ j := fun he => by
    rw [he] at hβ
    exact lt_irrefl _ hβ
  have sole : ∀ t, T ≤ t → a i (at' t) = z (at' t) 0 := fun t ht =>
    (two_person_out_holds_all h.one h2 hij (hout t ht)).1
  have sole' : ∀ t, T ≤ t → a' i (at' t) = z' (at' t) 0 := fun t ht =>
    (two_person_out_holds_all h.two h2 hij (hout' t ht)).1
  obtain ⟨f1, p1, q1⟩ := tail_side G h.one hk h2 hij hℓi hout
  obtain ⟨f2, p2, q2⟩ := tail_side G h.two hk h2 hij hℓi hout'
  obtain ⟨-, -, hf⟩ := G.top_ret
  have hside := q1 (min f1 f2) (min_le_left _ _)
  have hside' := q2 (min f1 f2) (min_le_right _ _)
  have hgap := tail_gap G h h2 hij hout hout'
  have hgap' := tail_gap G h.swap h2 hij hout' hout
  have hA : ∀ s, z (at' (T + s)) 0 ≤ z' (at' (T + s)) 0 →
      ain (W.house c) i (a i) (at' (s + T + 1))
        ≤ ain (W.house c) i (a' i) (at' (s + T + 1)) := by
    intro s hs
    have hd : s + T + 1 = (T + s) + 1 := by omega
    rw [hd, CompleteLoopLongShare.ain_succ,
      CompleteLoopLongShare.ain_succ, sole _ (by omega),
      sole' _ (by omega)]
    exact hs
  have hz : ∀ s, z (at' (T + s)) 0 ≤ z' (at' (T + s)) 0 := by
    intro s
    induction s with
    | zero => simpa using hcap
    | succ s ih =>
      have hB : a i (at' (s + T + 1)) ≤ a' i (at' (s + T + 1)) :=
        next_le (n := at' s) (row := fun _ => 0) (shut := fun _ => False)
          (p := fun _ => 1)
          (by linarith [G.base.σ_gt_one i]) (G.base.reg.β_pos i)
          (by linarith [G.base.δ_lt_one]) (by linarith [G.base.δ_pos])
          hf (lt_min p1 p2) (fun _ => le_rfl) (fun _ _ hs => hs.elim)
          (fun _ => one_pos) hside hside' hgap hgap' (hA s ih)
      rw [sole _ (by omega), sole' _ (by omega)] at hB
      have hd : T + (s + 1) = s + T + 1 := by omega
      rw [hd]
      exact hB
  have heat : ∀ s, eatN W c z a i (at' (s + T + 1))
      ≤ eatN W c z' a' i (at' (s + T + 1)) := fun s =>
    eat_le (n := at' s) (row := fun _ => 0) (shut := fun _ => False)
      (p := fun _ => 1)
      (by linarith [G.base.σ_gt_one i]) (G.base.reg.β_pos i)
      (by linarith [G.base.δ_lt_one]) (by linarith [G.base.δ_pos])
      hf (lt_min p1 p2) (fun _ => le_rfl) (fun _ _ hs => hs.elim)
      (fun _ => one_pos) hside hside' hgap (hA s (hz s))
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨s, rfl⟩ : ∃ s, t = T + s := ⟨t - T, by omega⟩
    exact hz s
  · rw [sole t ht, sole' t ht]
    obtain ⟨s, rfl⟩ : ∃ s, t = T + s := ⟨t - T, by omega⟩
    exact hz s
  · obtain ⟨s, rfl⟩ : ∃ s, t = T + 1 + s := ⟨t - (T + 1), by omega⟩
    have hd : T + 1 + s = s + T + 1 := by omega
    rw [hd]
    exact heat s

/-- **Two outcomes: comeback in at least one, or ordered tails
(PROVED).** Two households of unlike patience, both doing some of
the work, two outcomes in one band with the same split and the same
path of compute, financing open. Either the less patient comes back
again and again in at least one outcome, or it stays out in both
from some date on and the two tails are ordered one way from then
on: capital and the more patient's claims at every date from then
on, and what the more patient eats at every later date. This is
`pair_out_for_good_or_back` with `tail_ordered` read on the
stays-out shape in both outcomes, in whichever order capital stands
when the staying out starts. It does not rule two outcomes out:
the comeback shape in an outcome, and whether capital must agree
in the stays-out shape, are both still open, and by
`stays_out_NEGATIVE` and `sole_holder_capital_not_pinned_NEGATIVE`
neither is settled by the margin equations alone. Two outcomes
themselves are neither given nor ruled out. -/
theorem pair_comeback_or_ordered [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓi : 0 < W.ℓ i) (hℓj : 0 < W.ℓ j)
    (h : Pair W c z a z' a' m0 M cT) :
    ((∀ T, ∃ t, T ≤ t ∧ 0 < a j (at' t))
      ∨ (∀ T, ∃ t, T ≤ t ∧ 0 < a' j (at' t)))
    ∨ ∃ T, (∀ t, T ≤ t → a j (at' t) = 0)
      ∧ (∀ t, T ≤ t → a' j (at' t) = 0)
      ∧ (((∀ t, T ≤ t → z (at' t) 0 ≤ z' (at' t) 0)
          ∧ (∀ t, T ≤ t → a i (at' t) ≤ a' i (at' t))
          ∧ ∀ t, T < t →
            eatN W c z a i (at' t) ≤ eatN W c z' a' i (at' t))
        ∨ ((∀ t, T ≤ t → z' (at' t) 0 ≤ z (at' t) 0)
          ∧ (∀ t, T ≤ t → a' i (at' t) ≤ a i (at' t))
          ∧ ∀ t, T < t →
            eatN W c z' a' i (at' t) ≤ eatN W c z a i (at' t))) := by
  obtain ⟨hshape, hshape', -, -⟩ :=
    pair_out_for_good_or_back G hk hβ hℓj h
  rcases hshape with ⟨T₁, hout₁⟩ | hback
  · rcases hshape' with ⟨T₂, hout₂⟩ | hback'
    · refine Or.inr ⟨max T₁ T₂, fun t ht => hout₁ t (le_trans (le_max_left _ _) ht),
        fun t ht => hout₂ t (le_trans (le_max_right _ _) ht), ?_⟩
      rcases le_total (z (at' (max T₁ T₂)) 0) (z' (at' (max T₁ T₂)) 0) with hle | hle
      · exact Or.inl (tail_ordered G hk h2 hβ hℓi h
          (fun t ht => hout₁ t (le_trans (le_max_left _ _) ht))
          (fun t ht => hout₂ t (le_trans (le_max_right _ _) ht)) hle)
      · exact Or.inr (tail_ordered G hk h2 hβ hℓi h.swap
          (fun t ht => hout₂ t (le_trans (le_max_right _ _) ht))
          (fun t ht => hout₁ t (le_trans (le_max_left _ _) ht)) hle)
    · exact Or.inl (Or.inr hback')
  · exact Or.inl (Or.inl hback)

/-- **Holding all the claims does not pin how many there are, at the
margin level (NEGATIVE, for the margin equations).** Two sole
holders with one patience `8 / 9`, one curvature `2` and one return
`9 / 8`, each eating `3` at every date and meeting its margin
equation at every date, each holding a fixed positive amount of
claims at every date and meeting its budget at every date. One
holds `8` on pay `2`, the other holds `16` on pay `1`. So the
margin equation, the budget and holding everything do not pin the
claims, the capital or the pay: the pay differs, and the return is
the same at unlike capital. In an outcome the pay is a part of the
wage and the return falls with capital, and those two links, or the
capital agreement `tail_one_outcome` asks for, are what a proof
that drops the agreement has to use. These are paths meeting the
equations, not outcomes of the core, and no two outcomes are
claimed from them. -/
theorem sole_holder_capital_not_pinned_NEGATIVE :
    ∃ β σ r y₁ y₂ : ℝ, ∃ c₁ c₂ a₁ a₂ : ℕ → ℝ,
      0 < β ∧ β < 1 ∧ 1 < σ ∧ 0 < r ∧ 0 < y₁ ∧ 0 < y₂ ∧ y₁ ≠ y₂ ∧
      (∀ t, 0 < a₁ t) ∧ (∀ t, 0 < a₂ t) ∧
      (∀ t, c₁ t ^ (-σ) = β * r * c₁ (t + 1) ^ (-σ)) ∧
      (∀ t, c₂ t ^ (-σ) = β * r * c₂ (t + 1) ^ (-σ)) ∧
      (∀ t, c₁ (t + 1) = y₁ + r * a₁ t - a₁ (t + 1)) ∧
      (∀ t, c₂ (t + 1) = y₂ + r * a₂ t - a₂ (t + 1)) ∧
      c₁ 0 = y₁ + r * a₁ 0 - a₁ 0 ∧
      c₂ 0 = y₂ + r * a₂ 0 - a₂ 0 ∧
      a₁ 0 ≠ a₂ 0 := by
  have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) :=
    fun x hx => by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
  refine ⟨8 / 9, 2, 9 / 8, 2, 1, fun _ => 3, fun _ => 3,
    fun _ => 8, fun _ => 16,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    fun t => by norm_num, fun t => by norm_num,
    fun t => by rw [he 3 (by norm_num)]; norm_num,
    fun t => by rw [he 3 (by norm_num)]; norm_num,
    fun t => by norm_num, fun t => by norm_num,
    by norm_num, by norm_num, by norm_num⟩

/-- **Two outcomes that stay out have capital arbitrarily close
again and again (PROVED).** As `tail_ordered`: a certain future
with financing open, exactly two households of unlike patience,
curvatures above one, not asked equal, the more patient doing
some of the work, two outcomes in
one band with the same split and the same path of compute, the
less patient out from date `T` on in both. No capital agreement
is assumed. Then for every positive size and every date there is
a later date at which the two capitals differ by less than that
size. For if the gap stayed at least that size, the outcome with
more capital would pay a return lower by the factor
`1 + fall * size` at every date, by `Pair.ret_falls`, the return
tied to capital in the band; the sole holder's margin equation,
`holder_return_eq`, would cut what it eats against what the
other sole holder eats by that factor at every date, the
patience cancelling; and that eating ratio, to the curvature,
would fall below one, against the ordering `tail_ordered`
proves. The return gap is paid for by `Pair.ret_falls`, the
eating order by `tail_ordered`, the sole holding by
`two_person_out_holds_all` against the band; nothing named here
is received from nowhere, return and pay net of the levy,
NOWHERE as in `ret_ge_band`, and the size is only the test the gap is measured
against. Exact agreement is not claimed: see
`tail_agree_or_gap_positive_close` for the shape that is left,
and `gap_close_not_exact_NEGATIVE` for why this step alone does
not close it. Two outcomes themselves are neither given nor
ruled out. -/
theorem tail_capital_close [W.Plain] (G : Givens W lbar k m0 M cT e)
    (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓi : 0 < W.ℓ i)
    (h : Pair W c z a z' a' m0 M cT) {T : ℕ}
    (hout : ∀ t, T ≤ t → a j (at' t) = 0)
    (hout' : ∀ t, T ≤ t → a' j (at' t) = 0) :
    ∀ ε > 0, ∀ T₀, ∃ t, T₀ ≤ t
      ∧ |z (at' t) 0 - z' (at' t) 0| < ε := by
  have hij : i ≠ j := fun he => by
    rw [he] at hβ
    exact lt_irrefl _ hβ
  -- one ordering direction: capital in the second outcome stays
  -- above capital in the first, and the gap gets below any size
  have key : ∀ {z z' : Plan (IHist Unit)}
      {a a' : I → IHist Unit → ℝ},
      Pair W c z a z' a' m0 M cT →
      (∀ t, T ≤ t → a j (at' t) = 0) →
      (∀ t, T ≤ t → a' j (at' t) = 0) →
      z (at' T) 0 ≤ z' (at' T) 0 →
      ∀ ε > 0, ∀ T₀, ∃ t, T₀ ≤ t
        ∧ z' (at' t) 0 - z (at' t) 0 < ε
        ∧ 0 ≤ z' (at' t) 0 - z (at' t) 0 := by
    intro z z' a a' h hout hout' hcap ε hε T₀
    by_contra hno
    obtain ⟨hzord, -, heatord⟩ :=
      tail_ordered G hk h2 hβ hℓi h hout hout' hcap
    obtain ⟨-, -, hf⟩ := G.top_ret
    have hfe : 0 < 1 + fall W lbar m0 M cT e * ε := by
      have h1 : 0 < fall W lbar m0 M cT e * ε := mul_pos hf hε
      linarith
    have hS1 : T + 1 ≤ max (T + 1) T₀ := le_max_left _ _
    have hS2 : T₀ ≤ max (T + 1) T₀ := le_max_right _ _
    -- the gap staying at least the size, from the start date on
    have hgap : ∀ t, max (T + 1) T₀ ≤ t →
        ε ≤ z' (at' t) 0 - z (at' t) 0 := by
      intro t ht
      have h0 : 0 ≤ z' (at' t) 0 - z (at' t) 0 :=
        sub_nonneg.2 (hzord t (by omega))
      by_contra hlt
      push Not at hlt
      exact hno ⟨t, le_trans hS2 ht, hlt, h0⟩
    -- what the sole holder eats in the second outcome, to its
    -- curvature, over the same in the first: at least one, by the
    -- ordering, and cut by the return factor at every date
    set X : ℕ → ℝ := fun t =>
      eatN W c z' a' i (at' t) ^ W.σ i
        / eatN W c z a i (at' t) ^ W.σ i with hX
    have hci : ∀ m, 0 < eatN W c z a i m := h.one.votes.pos i
    have hci' : ∀ m, 0 < eatN W c z' a' i m := h.two.votes.pos i
    have hσ : 0 < W.σ i := by linarith [G.base.σ_gt_one i]
    have hXge : ∀ t, max (T + 1) T₀ ≤ t → 1 ≤ X t := by
      intro t ht
      rw [hX]
      show 1 ≤ eatN W c z' a' i (at' t) ^ W.σ i
        / eatN W c z a i (at' t) ^ W.σ i
      rw [one_le_div (Real.rpow_pos_of_pos (hci _) _)]
      exact Real.rpow_le_rpow (hci _).le
        (heatord t (by omega)) hσ.le
    have hstep : ∀ t, max (T + 1) T₀ ≤ t →
        X (t + 1) ≤ X t / (1 + fall W lbar m0 M cT e * ε) := by
      intro t ht
      have htT : T ≤ t := by omega
      have ha : 0 < a i (at' t) := by
        rw [(two_person_out_holds_all h.one h2 hij
          (hout t htT)).1]
        exact G.m0_pos.trans_le (h.one.band _).1
      have ha' : 0 < a' i (at' t) := by
        rw [(two_person_out_holds_all h.two h2 hij
          (hout' t htT)).1]
        exact G.m0_pos.trans_le (h.two.band _).1
      have he := holder_return_eq G.base G.ok h.one.votes hk ha
      have he' := holder_return_eq G.base G.ok h.two.votes hk ha'
      have hkN : kN (W.full c) plain z (at' (t + 1))
          = z (at' t) 0 := by
        rw [← CompleteLoopLongShare.at_succ]
        exact CoreForgetsStart.kN_ich W c z (at' t) ()
      have hkN' : kN (W.full c) plain z' (at' (t + 1))
          = z' (at' t) 0 := by
        rw [← CompleteLoopLongShare.at_succ]
        exact CoreForgetsStart.kN_ich W c z' (at' t) ()
      have hK : kN (W.full c) plain z (at' (t + 1))
          ≤ kN (W.full c) plain z' (at' (t + 1)) := by
        rw [hkN, hkN']
        exact hzord t htT
      have hret := h.ret_falls G hK
      rw [hkN, hkN'] at hret
      have hβi : 0 < W.P.β i := G.base.reg.β_pos i
      have hrpos : 0 < W.r c z (at' (t + 1)) := by
        have h1 : 0 < W.P.β i * W.r c z (at' (t + 1)) := by
          rw [he]
          exact Real.rpow_pos_of_pos
            (div_pos (hci _) (hci _)) _
        exact pos_of_mul_pos_right h1 hβi.le
      have hr'pos : 0 < W.r c z' (at' (t + 1)) := by
        have h1 : 0 < W.P.β i * W.r c z' (at' (t + 1)) := by
          rw [he']
          exact Real.rpow_pos_of_pos
            (div_pos (hci' _) (hci' _)) _
        exact pos_of_mul_pos_right h1 hβi.le
      have hfactor : (1 + fall W lbar m0 M cT e * ε)
          * W.r c z' (at' (t + 1)) ≤ W.r c z (at' (t + 1)) := by
        refine le_trans ?_ hret
        refine mul_le_mul_of_nonneg_right ?_ hr'pos.le
        have h1 := mul_le_mul_of_nonneg_left (hgap t ht) hf.le
        linarith
      have e1 : eatN W c z' a' i (at' (t + 1)) ^ W.σ i
          = W.P.β i * W.r c z' (at' (t + 1))
            * eatN W c z' a' i (at' t) ^ W.σ i := by
        rw [Real.div_rpow (hci' _).le (hci' _).le,
          eq_div_iff (Real.rpow_pos_of_pos (hci' _) _).ne'] at he'
        linarith
      have e0 : eatN W c z a i (at' (t + 1)) ^ W.σ i
          = W.P.β i * W.r c z (at' (t + 1))
            * eatN W c z a i (at' t) ^ W.σ i := by
        rw [Real.div_rpow (hci _).le (hci _).le,
          eq_div_iff (Real.rpow_pos_of_pos (hci _) _).ne'] at he
        linarith
      rw [hX]
      show eatN W c z' a' i (at' (t + 1)) ^ W.σ i
          / eatN W c z a i (at' (t + 1)) ^ W.σ i
        ≤ (eatN W c z' a' i (at' t) ^ W.σ i
            / eatN W c z a i (at' t) ^ W.σ i)
          / (1 + fall W lbar m0 M cT e * ε)
      rw [e1, e0, div_div, div_le_div_iff₀
        (mul_pos (mul_pos hβi hrpos)
          (Real.rpow_pos_of_pos (hci _) _))
        (mul_pos (Real.rpow_pos_of_pos (hci _) _) hfe)]
      have h1 := mul_le_mul_of_nonneg_left hfactor
        (mul_nonneg hβi.le (mul_nonneg
          (Real.rpow_nonneg (hci' (at' t)).le (W.σ i))
          (Real.rpow_nonneg (hci (at' t)).le (W.σ i))))
      nlinarith
    have hiter : ∀ n, X (max (T + 1) T₀ + n)
        ≤ X (max (T + 1) T₀)
          / (1 + fall W lbar m0 M cT e * ε) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hd : max (T + 1) T₀ + (n + 1)
            = (max (T + 1) T₀ + n) + 1 := by omega
        rw [hd]
        refine (hstep _ (by omega)).trans ?_
        rw [pow_succ, ← div_div]
        exact div_le_div_of_nonneg_right ih hfe.le
    obtain ⟨n, hn⟩ : ∃ n, X (max (T + 1) T₀)
        / (1 + fall W lbar m0 M cT e * ε) ^ n < 1 := by
      have hq0 : (0 : ℝ) < (1 + fall W lbar m0 M cT e * ε)⁻¹ :=
        inv_pos.2 hfe
      have hq1 : (1 + fall W lbar m0 M cT e * ε)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by
          have h1 : 0 < fall W lbar m0 M cT e * ε :=
            mul_pos hf hε
          linarith)
      have h1 : Tendsto (fun n : ℕ => X (max (T + 1) T₀)
          * ((1 + fall W lbar m0 M cT e * ε)⁻¹) ^ n)
          atTop (𝓝 0) := by
        simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul
            (X (max (T + 1) T₀))
      obtain ⟨n, hn⟩ := (h1.eventually_lt_const one_pos).exists
      refine ⟨n, ?_⟩
      rw [div_eq_mul_inv, ← inv_pow]
      exact hn
    have h2 := (hXge _ (by omega : max (T + 1) T₀
      ≤ max (T + 1) T₀ + n)).trans (hiter n)
    linarith
  intro ε hε T₀
  rcases le_total (z (at' T) 0) (z' (at' T) 0) with hcap | hcap
  · obtain ⟨t, ht, hlt, h0⟩ := key h hout hout' hcap ε hε T₀
    refine ⟨t, ht, ?_⟩
    rw [abs_of_nonpos (by linarith)]
    linarith
  · obtain ⟨t, ht, hlt, h0⟩ :=
      key h.swap hout' hout hcap ε hε T₀
    refine ⟨t, ht, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    exact hlt

/-- **Stays out in both: exact agreement from some date, or a gap
positive always and arbitrarily small again and again (PROVED).**
As `tail_capital_close`. Either the capitals meet at some date
from `T` on, and then capital, both households' claims and, after
that date, what each eats agree from then on, by
`tail_one_outcome` read from the meeting date; or the capitals
differ at every date from `T` on, and still differ by less than
any given size at dates that never stop coming, by
`tail_capital_close`. The second shape is the exact obstruction
left for the capital agreement: nothing weaker is left open, and
by `gap_close_not_exact_NEGATIVE` the eating-ratio step and the
ordering alone do not rule it out. Which shape occurs is OPEN.
Two outcomes themselves are neither given nor ruled out. -/
theorem tail_agree_or_gap_positive_close [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓi : 0 < W.ℓ i)
    (h : Pair W c z a z' a' m0 M cT) {T : ℕ}
    (hout : ∀ t, T ≤ t → a j (at' t) = 0)
    (hout' : ∀ t, T ≤ t → a' j (at' t) = 0) :
    (∃ S, T ≤ S
      ∧ (∀ t, S ≤ t → z (at' t) 0 = z' (at' t) 0)
      ∧ (∀ t, S ≤ t → a i (at' t) = a' i (at' t))
      ∧ (∀ t, S ≤ t → a j (at' t) = a' j (at' t))
      ∧ ∀ t, S < t →
        eatN W c z a i (at' t) = eatN W c z' a' i (at' t)
        ∧ eatN W c z a j (at' t) = eatN W c z' a' j (at' t))
    ∨ ((∀ t, T ≤ t → z (at' t) 0 ≠ z' (at' t) 0)
      ∧ ∀ ε > 0, ∀ T₀, ∃ t, T₀ ≤ t
        ∧ |z (at' t) 0 - z' (at' t) 0| < ε) := by
  by_cases hmeet : ∃ S, T ≤ S ∧ z (at' S) 0 = z' (at' S) 0
  · obtain ⟨S, hS, heq⟩ := hmeet
    obtain ⟨h1, h2', h3, h4⟩ := tail_one_outcome G hk h2 hβ hℓi h
      (fun t ht => hout t (le_trans hS ht))
      (fun t ht => hout' t (le_trans hS ht)) heq
    exact Or.inl ⟨S, hS, h1, h2', h3, h4⟩
  · refine Or.inr ⟨fun t ht heq => hmeet ⟨t, ht, heq⟩,
      tail_capital_close G hk h2 hβ hℓi h hout hout'⟩

/-- **Two outcomes: comeback in at least one, or stays out in both
with capital arbitrarily close again and again (PROVED).** Two
households of unlike patience, both doing some of the work, two
outcomes in one band with the same split and the same path of
compute, financing open. Either the less patient comes back
again and again in at least one outcome, or it stays out in both
from some date on and the two capitals differ by less than any
given size at dates that never stop coming. This is
`pair_comeback_or_ordered` with `tail_capital_close` read on the
stays-out shape. It does not rule two outcomes out: the comeback
shape in an outcome, and exact capital agreement in the
stays-out shape, narrowed to
`tail_agree_or_gap_positive_close`, are both still open. Two
outcomes themselves are neither given nor ruled out. -/
theorem pair_comeback_or_close [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓi : 0 < W.ℓ i) (hℓj : 0 < W.ℓ j)
    (h : Pair W c z a z' a' m0 M cT) :
    ((∀ T, ∃ t, T ≤ t ∧ 0 < a j (at' t))
      ∨ (∀ T, ∃ t, T ≤ t ∧ 0 < a' j (at' t)))
    ∨ ∃ T, (∀ t, T ≤ t → a j (at' t) = 0)
      ∧ (∀ t, T ≤ t → a' j (at' t) = 0)
      ∧ ∀ ε > 0, ∀ T₀, ∃ t, T₀ ≤ t
        ∧ |z (at' t) 0 - z' (at' t) 0| < ε := by
  rcases pair_comeback_or_ordered G hk h2 hβ hℓi hℓj h with
    hback | ⟨T, hout, hout', -⟩
  · exact Or.inl hback
  · exact Or.inr ⟨T, hout, hout',
      tail_capital_close G hk h2 hβ hℓi h hout hout'⟩

/-- **Arbitrarily close does not upgrade to exactly meeting, from
the eating-ratio step alone (NEGATIVE, for that step).** Numbers
meeting the step `tail_capital_close` iterates: an eating ratio
`1 + 1 / (t + 1)`, at least one at every date, cut at every date
by the factor `1 + gap` where `gap = 1 / ((t + 1) * (t + 3))` is
positive at every date, arbitrarily small at late dates, and
never zero. So the step, with the ordering, is met by a gap that
never closes: exact capital agreement needs more than that step,
or the meeting itself. Dropping the return falling with capital
instead, the gap need not even get close:
`sole_holder_capital_not_pinned_NEGATIVE`. These are numbers
meeting the step, not an outcome of the core, and no two outcomes
are claimed from them. -/
theorem gap_close_not_exact_NEGATIVE :
    ∃ ρ gap : ℕ → ℝ,
      (∀ t, 1 ≤ ρ t) ∧ (∀ t, 0 < gap t) ∧ (∀ t, gap t ≠ 0) ∧
      (∀ ε > 0, ∃ t, gap t < ε) ∧
      ∀ t, ρ (t + 1) ^ 2 ≤ ρ t ^ 2 / (1 + gap t) := by
  refine ⟨fun t => 1 + 1 / ((t : ℝ) + 1),
    fun t => 1 / (((t : ℝ) + 1) * ((t : ℝ) + 3)),
    fun t => by
      have h1 : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
      linarith,
    fun t => by positivity,
    fun t => ne_of_gt (by positivity),
    ?_, ?_⟩
  · intro ε hε
    obtain ⟨t, ht⟩ := exists_nat_gt (1 / ε + 1)
    refine ⟨t, ?_⟩
    have ht1 : (1 : ℝ) < t := by
      have h1 : (0 : ℝ) < 1 / ε := by positivity
      have h2 : (1 : ℝ) < 1 / ε + 1 := by linarith
      exact h2.trans ht
    have h3 : (1 : ℝ) / (((t : ℝ) + 1) * ((t : ℝ) + 3))
        < 1 / (t : ℝ) := by
      refine one_div_lt_one_div_of_lt (by linarith) ?_
      have h4 : (0 : ℝ) ≤ t := by positivity
      nlinarith
    refine h3.trans ?_
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < t)]
    have h4 : (1 : ℝ) / ε < t := by linarith
    rw [div_lt_iff₀ hε] at h4
    linarith
  · intro t
    have ht : (0 : ℝ) ≤ t := by positivity
    have hgap : (0 : ℝ) < 1 / ((t + 1) * (t + 3)) := by
      positivity
    have heq : (1 + 1 / ((t : ℝ) + 1))
        = (1 + 1 / (((t : ℝ) + 1) * ((t : ℝ) + 3)))
          * (1 + 1 / ((t : ℝ) + 1 + 1)) := by
      field_simp
      ring
    have hρ : (0 : ℝ) < 1 + 1 / ((t : ℝ) + 1 + 1) := by
      positivity
    show (1 + 1 / (((t + 1 : ℕ) : ℝ) + 1)) ^ 2
      ≤ (1 + 1 / ((t : ℝ) + 1)) ^ 2
        / (1 + 1 / (((t : ℝ) + 1) * ((t : ℝ) + 3)))
    push_cast
    rw [heq, le_div_iff₀ (by linarith : (0 : ℝ)
      < 1 + 1 / (((t : ℝ) + 1) * ((t : ℝ) + 3)))]
    have h1 : (1 : ℝ) ≤ 1 + 1 / (((t : ℝ) + 1) * ((t : ℝ) + 3)) := by
      linarith
    nlinarith [sq_nonneg (1 + 1 / ((t : ℝ) + 1 + 1)),
      mul_le_mul_of_nonneg_left h1
        (sq_nonneg (1 + 1 / ((t : ℝ) + 1 + 1)))]

/-- **Too impatient to come back (PROVED).** A certain future, an
outcome in the band, a household doing some of the work whose
patience times the highest return in the band times (highest pay
over lowest pay) to its curvature is below one. If it holds no
claims at date `T`, it holds no claims at any date from `T` on.
This is `CoreOneWhenUnlike.Givens.impatient` for the condition,
then the spliced plan: the household's own plan up to `T`, nothing
after. Before and at `T` the spliced plan eats what the household
eats; after `T` it eats its pay, because no claims come into
`T + 1` (it held none at `T`) and it carries none after. The
difference between the two plans is what it carries after `T`, and
`CoreOneWhenUnlike.carried_loss` prices that difference at the
worth of pay, exactly as in `CoreOneWhenUnlike.never_saves`,
except the rival plan is the splice and not never saving. That is
why no starting claims are asked for: `never_saves` needs
`W.x0 j = 0` because its rival eats pay from the first date, and
out at `T` does not give that; the splice eats pay only after
`T`, where out at `T` pays for it. Financing open is not needed
for this step, and neither is being the less patient of two: the
condition alone, against the band, keeps it out. The floor and
top on pay and the top on the return are paid for by the band
(`Givens.wage_in`, `Givens.ret_le`, through `Givens.impatient`);
the eating after `T` is paid for by pay alone, no claims coming
in. Nothing named here is received from nowhere, pay and return
net of the levy, whose part is NOWHERE as in `ret_ge_band`.
Dropping the condition,
coming back occurs at the margin level (`stays_out_NEGATIVE`:
patience `25 / 32`, returns up to `2`, fixed pay, so patience
times the highest return is above one there, and it is out and
back again and again); those are paths meeting the margin
equations, not an outcome, and an outcome-level example without
the condition is still open. The condition is not empty:
`Givens.workers_never_save` is the same condition with no
starting claims, where the household is out at every date. -/
theorem impatient_out_stays_out [W.Plain] (G : Givens W lbar k m0 M cT e)
    (h : Out W c z a m0 M cT) {j : I} (hℓj : 0 < W.ℓ j)
    (hβ : W.P.β j * ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1)
      * (W.prod.ω * W.prod.top M
        / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0)) ^ W.σ j < 1)
    {T : ℕ} (houtT : a j (at' T) = 0) :
    ∀ t, T ≤ t → a j (at' t) = 0 := by
  obtain ⟨hy, ε, hε, hh⟩ := Givens.impatient (c := c) (z := z)
    G.base G.ok hℓj G.pay_bounds.1 G.pay_bounds.2 (fun n => by
      rw [VInf.Plain.y]
      exact ⟨mul_le_mul_of_nonneg_left (G.wage_in h n).1 hℓj.le,
        mul_le_mul_of_nonneg_left (G.wage_in h n).2 hℓj.le⟩)
    (G.ret_le h) hβ
  -- the spliced plan `g`: the household's own plan up to `T`,
  -- nothing after; `f` is what it carries after `T`
  set g : IHist Unit → ℝ := fun n => if n.1 ≤ T then a j n else 0
    with hg_def
  set f : IHist Unit → ℝ := fun n => if T < n.1 then a j n else 0
    with hf_def
  have hg_at : ∀ t, g (at' t) = if t ≤ T then a j (at' t) else 0 :=
    fun t => rfl
  have hf_at : ∀ t, f (at' t) = if T < t then a j (at' t) else 0 :=
    fun t => rfl
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => by
    show 0 ≤ if T < n.1 then a j n else 0
    split_ifs
    · exact (h.votes.limits j n).1
    · exact le_rfl
  have hcN : ∀ (q : IHist Unit → ℝ) t,
      cN (W.house c) (W.r c z) (W.y c z) j q (at' t)
        = W.r c z (at' t) * ain (W.house c) j q (at' t)
          + W.y c z j (at' t) - q (at' t) := fun q t => rfl
  have hinn0 : inn f (at' 0) = 0 := by
    rw [show at' 0 = (⟨0, fun _ => ()⟩ : IHist Unit) from rfl]
    unfold inn ipar
    simp
  have hinn_succ : ∀ s, inn f (at' (s + 1)) = f (at' s) := fun s => by
    rw [← CompleteLoopLongShare.at_succ, inn_ich]
  -- claims coming into the spliced plan: the household's own up
  -- to `T`, none after, paid for by holding none at `T`
  have hain_g_le : ∀ t, t ≤ T →
      ain (W.house c) j g (at' t) = ain (W.house c) j (a j) (at' t) := by
    intro t ht
    cases t with
    | zero =>
      rw [CompleteLoopLongShare.ain_zero,
        CompleteLoopLongShare.ain_zero]
    | succ s =>
      rw [CompleteLoopLongShare.ain_succ,
        CompleteLoopLongShare.ain_succ, hg_at s, ite_eq_left (by omega)]
  have hain_g_gt : ∀ t, T < t → ain (W.house c) j g (at' t) = 0 := by
    intro t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [CompleteLoopLongShare.ain_succ, hg_at s]
    by_cases hs : s = T
    · subst hs
      rw [ite_eq_left le_rfl]
      exact houtT
    · rw [ite_eq_right (by omega)]
  -- so the splice eats what the household eats up to `T`, and
  -- its pay after `T`
  have hcNg_le : ∀ t, t ≤ T →
      cN (W.house c) (W.r c z) (W.y c z) j g (at' t)
        = cN (W.house c) (W.r c z) (W.y c z) j (a j) (at' t) := by
    intro t ht
    rw [hcN, hcN, hain_g_le t ht, hg_at t, ite_eq_left ht]
  have hcNg_gt : ∀ t, T < t →
      cN (W.house c) (W.r c z) (W.y c z) j g (at' t)
        = W.y c z j (at' t) := by
    intro t ht
    rw [hcN, hain_g_gt t ht, hg_at t, ite_eq_right (not_le.2 ht)]
    ring
  have hdiff : ∀ t,
      cN (W.house c) (W.r c z) (W.y c z) j (a j) (at' t)
        - cN (W.house c) (W.r c z) (W.y c z) j g (at' t)
        = W.r c z (at' t) * inn f (at' t) - f (at' t) := by
    intro t
    have hain_diff : ain (W.house c) j (a j) (at' t)
        - ain (W.house c) j g (at' t) = inn f (at' t) := by
      cases t with
      | zero =>
        rw [CompleteLoopLongShare.ain_zero,
          CompleteLoopLongShare.ain_zero, hinn0]
        ring
      | succ s =>
        rw [CompleteLoopLongShare.ain_succ,
          CompleteLoopLongShare.ain_succ, hinn_succ, hg_at s, hf_at s]
        by_cases hs : s ≤ T
        · rw [ite_eq_left hs, ite_eq_right (not_lt.2 hs)]
          ring
        · rw [ite_eq_right hs, ite_eq_left (not_le.1 hs)]
          ring
    have hag : a j (at' t) - g (at' t) = f (at' t) := by
      rw [hg_at t, hf_at t]
      by_cases ht : t ≤ T
      · rw [ite_eq_left ht, ite_eq_right (not_lt.2 ht)]
        ring
      · rw [ite_eq_right ht, ite_eq_left (not_le.1 ht)]
        ring
    rw [hcN, hcN]
    have e : (W.r c z (at' t) * ain (W.house c) j (a j) (at' t)
          + W.y c z j (at' t) - a j (at' t))
        - (W.r c z (at' t) * ain (W.house c) j g (at' t)
          + W.y c z j (at' t) - g (at' t))
        = W.r c z (at' t)
            * (ain (W.house c) j (a j) (at' t)
              - ain (W.house c) j g (at' t))
          - (a j (at' t) - g (at' t)) := by ring
    rw [e, hain_diff, hag]
  have hzero_le : ∀ t, t ≤ T →
      W.r c z (at' t) * inn f (at' t) - f (at' t) = 0 := by
    intro t ht
    rw [hf_at t, ite_eq_right (not_lt.2 ht)]
    cases t with
    | zero => rw [hinn0]; ring
    | succ s =>
      rw [hinn_succ, hf_at s, ite_eq_right (by omega : ¬ T < s)]
      ring
  -- the splice keeps the limits and eats a positive amount, so
  -- the household's best plan is compared against it
  have hl : Limits (W.house c) j g := by
    intro n
    rw [CompleteLoopLongShare.at_eq n]
    rcases le_or_gt n.1 T with ht | ht
    · rw [hg_at n.1, ite_eq_left ht, hain_g_le n.1 ht]
      exact h.votes.limits j _
    · rw [hg_at n.1, ite_eq_right (not_le.2 ht), hain_g_gt n.1 ht]
      exact ⟨le_rfl, fun _ => by simp⟩
  have hgpos : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j g n := by
    intro n
    rw [CompleteLoopLongShare.at_eq n]
    rcases le_or_gt n.1 T with ht | ht
    · rw [hcNg_le n.1 ht]
      exact h.votes.pos j _
    · rw [hcNg_gt n.1 ht]
      exact hy _
  have hσ : 0 < W.σ j := by linarith [G.base.σ_gt_one j]
  have hσ1 : W.σ j ≠ 1 := by linarith [G.base.σ_gt_one j]
  have hπ : ∀ n, 0 < odds W j n := fun n =>
    mul_pos (pow_pos (G.base.reg.β_pos j) _) (G.ok.pr_pos n)
  have hval : ∀ q, (∀ m, 0 < cN (W.house c) (W.r c z) (W.y c z) j q m)
      → ∀ N, valN (W.at c z (W.y c z)) 0 j q N
        = dsum N fun m => odds W j m
          * crraUtility (W.σ j)
            (cN (W.house c) (W.r c z) (W.y c z) j q m) :=
    fun q hq N => dsum_congr fun m _ => by
      show odds W j m * crraE (W.σ j)
          (cN (W.house c) (W.r c z) (W.y c z) j q m) = _
      rw [crraE_eq (hq m)]
  -- carrying claims after `T` loses, by `carried_loss` at the
  -- worth of pay, as in `saving_loses`
  have hsave : ∀ N, valN (W.at c z (W.y c z)) 0 j (a j) (N + 1)
      + ε * dsum N (fun n => odds W j n * f n)
      ≤ valN (W.at c z (W.y c z)) 0 j g (N + 1) := by
    intro N
    have key := carried_loss
      (g := fun n => odds W j n * W.y c z j n ^ (-W.σ j))
      (R := W.r c z) (w := odds W j) hf_nonneg hh N
    have h1 : 0 ≤ dat N fun n =>
        odds W j n * W.y c z j n ^ (-W.σ j) * f n :=
      sum_nonneg fun v _ => mul_nonneg
        (mul_nonneg (hπ _).le (Real.rpow_nonneg (hy _).le _))
        (hf_nonneg _)
    have h2 : dsum (N + 1) (fun m => odds W j m
          * crraUtility (W.σ j)
            (cN (W.house c) (W.r c z) (W.y c z) j (a j) m))
        ≤ dsum (N + 1) (fun m => odds W j m
            * crraUtility (W.σ j)
              (cN (W.house c) (W.r c z) (W.y c z) j g m))
          + dsum (N + 1) (fun n => odds W j n
              * W.y c z j n ^ (-W.σ j)
              * (W.r c z n * inn f n - f n)) := by
      unfold dsum
      rw [← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      set n : IHist Unit := ⟨t, v⟩
      dsimp only
      have hsg := (crra_supergradient_general hσ hσ1 (hgpos n)).2
        _ (h.votes.pos j n)
      have hcoef : (cN (W.house c) (W.r c z) (W.y c z) j g n)
            ^ (-W.σ j)
          * (cN (W.house c) (W.r c z) (W.y c z) j (a j) n
            - cN (W.house c) (W.r c z) (W.y c z) j g n)
          ≤ W.y c z j n ^ (-W.σ j)
            * (W.r c z n * inn f n - f n) := by
        rcases le_or_gt n.1 T with ht | ht
        · have e1 := hcNg_le n.1 ht
          rw [← CompleteLoopLongShare.at_eq n] at e1
          have e2 := hzero_le n.1 ht
          rw [← CompleteLoopLongShare.at_eq n] at e2
          rw [show cN (W.house c) (W.r c z) (W.y c z) j (a j) n
              - cN (W.house c) (W.r c z) (W.y c z) j g n = 0 by
            linarith [e1], mul_zero, e2, mul_zero]
        · have e1 := hcNg_gt n.1 ht
          rw [← CompleteLoopLongShare.at_eq n] at e1
          have e2 := hdiff n.1
          rw [← CompleteLoopLongShare.at_eq n] at e2
          rw [← e2, e1]
      have h3 := mul_le_mul_of_nonneg_left hsg (hπ n).le
      have h4 := mul_le_mul_of_nonneg_left hcoef (hπ n).le
      rw [mul_add] at h3
      refine h3.trans ?_
      have h5 : odds W j n
            * (cN (W.house c) (W.r c z) (W.y c z) j g n
                ^ (-W.σ j)
              * (cN (W.house c) (W.r c z) (W.y c z) j (a j) n
                - cN (W.house c) (W.r c z) (W.y c z) j g n))
          ≤ odds W j n * W.y c z j n ^ (-W.σ j)
            * (W.r c z n * inn f n - f n) := by
        convert h4 using 1
        ring
      exact add_le_add le_rfl h5
    rw [hval (a j) (h.votes.pos j), hval g hgpos]
    linarith
  intro t htT
  rcases eq_or_lt_of_le htT with rfl | htT
  · exact houtT
  · by_contra hne
    have ha : 0 < a j (at' t) :=
      lt_of_le_of_ne (h.votes.limits j _).1 (Ne.symm hne)
    have hg0 : 0 < ε * (odds W j (at' t) * a j (at' t)) :=
      mul_pos hε (mul_pos (hπ (at' t)) ha)
    obtain ⟨N, h1, h2⟩ := ((h.votes.best j g hl hgpos
      (ε * (odds W j (at' t) * a j (at' t)) / 2)
      (by linarith)).and (eventually_gt_atTop (t + 1))).exists
    obtain ⟨S, rfl⟩ : ∃ S, N = S + 1 := ⟨N - 1, by omega⟩
    have hdsum_ge : odds W j (at' t) * a j (at' t)
        ≤ dsum S (fun n => odds W j n * f n) := by
      have hle := single_le_sum
        (f := fun s => odds W j (at' s) * f (at' s))
        (fun s _ => mul_nonneg (hπ _).le (hf_nonneg _))
        (mem_range.2 (by omega : t < S))
      rw [hf_at t, ite_eq_left htT] at hle
      have hd : dsum S (fun n => odds W j n * f n)
          = ∑ s ∈ range S, odds W j (at' s) * f (at' s) :=
        CompleteLoopLongShare.dsum_line S _
      rw [hd]
      exact hle
    have h3 := mul_le_mul_of_nonneg_left hdsum_ge hε.le
    have h4 := hsave S
    linarith

/-- **Two outcomes, the impatient household out at one date in
both, agree from then on if capital agrees at that date
(PARTIAL).** Two households of unlike patience, both doing some
of the work, financing open, two outcomes in one band with the
same split and the same path of compute. The less patient meets
the condition of `impatient_out_stays_out`, and holds no claims
at date `T` in either outcome. Then it stays out from `T` on in
both outcomes, derived and not assumed, and if the capital
carried out of date `T` agrees in both, capital, both
households' claims and, after `T`, what each eats agree from
`T` on, by `tail_one_outcome`. The capital agreement at `T` is
still assumed, not proved, so this is PARTIAL: two outcomes
themselves are neither given nor ruled out, and the comeback
shape without the condition, and exact capital agreement in the
stays-out shape, remain open. No two outcomes are claimed from
paths that only meet the margin equations. -/
theorem pair_impatient_tail_one_outcome [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓi : 0 < W.ℓ i) (hℓj : 0 < W.ℓ j)
    (hβcond : W.P.β j
      * ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1)
      * (W.prod.ω * W.prod.top M
        / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0))
        ^ W.σ j < 1)
    (h : Pair W c z a z' a' m0 M cT) {T : ℕ}
    (houtT : a j (at' T) = 0) (houtT' : a' j (at' T) = 0)
    (hcap : z (at' T) 0 = z' (at' T) 0) :
    (∀ t, T ≤ t → z (at' t) 0 = z' (at' t) 0)
      ∧ (∀ t, T ≤ t → a i (at' t) = a' i (at' t))
      ∧ (∀ t, T ≤ t → a j (at' t) = a' j (at' t))
      ∧ ∀ t, T < t →
        eatN W c z a i (at' t) = eatN W c z' a' i (at' t)
        ∧ eatN W c z a j (at' t) = eatN W c z' a' j (at' t) :=
  tail_one_outcome G hk h2 hβ hℓi h
    (impatient_out_stays_out G h.one hℓj hβcond houtT)
    (impatient_out_stays_out G h.two hℓj hβcond houtT') hcap

/-- **Two outcomes, the impatient household out at one date in
both: exact agreement from some date on, or a positive capital
gap arbitrarily small again and again (PARTIAL).** As
`pair_impatient_tail_one_outcome`, but capital agreement at `T`
is not assumed. Staying out from `T` on in both outcomes is
derived by `impatient_out_stays_out`, and then
`tail_agree_or_gap_positive_close` gives the two shapes: the
capitals meet at some date from `T` on and the outcomes agree
exactly from then on, or the capital gap is positive at every
date from `T` on and arbitrarily small at dates that never stop
coming. Which shape occurs is not decided, so this is PARTIAL:
exact capital agreement, the comeback shape without the
condition, and two outcomes themselves remain open. -/
theorem pair_impatient_agree_or_gap_close [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓi : 0 < W.ℓ i) (hℓj : 0 < W.ℓ j)
    (hβcond : W.P.β j
      * ((W.prod.α + W.prod.γ) * W.prod.top M / m0 + 1)
      * (W.prod.ω * W.prod.top M
        / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0))
        ^ W.σ j < 1)
    (h : Pair W c z a z' a' m0 M cT) {T : ℕ}
    (houtT : a j (at' T) = 0) (houtT' : a' j (at' T) = 0) :
    (∃ S, T ≤ S
      ∧ (∀ t, S ≤ t → z (at' t) 0 = z' (at' t) 0)
      ∧ (∀ t, S ≤ t → a i (at' t) = a' i (at' t))
      ∧ (∀ t, S ≤ t → a j (at' t) = a' j (at' t))
      ∧ ∀ t, S < t →
        eatN W c z a i (at' t) = eatN W c z' a' i (at' t)
        ∧ eatN W c z a j (at' t) = eatN W c z' a' j (at' t))
    ∨ ((∀ t, T ≤ t → z (at' t) 0 ≠ z' (at' t) 0)
      ∧ ∀ ε > 0, ∀ T₀, ∃ t, T₀ ≤ t
        ∧ |z (at' t) 0 - z' (at' t) 0| < ε) :=
  tail_agree_or_gap_positive_close G hk h2 hβ hℓi h
    (impatient_out_stays_out G h.one hℓj hβcond houtT)
    (impatient_out_stays_out G h.two hℓj hβcond houtT')

/-- **Coming back again and again needs the return held down again
and again (PROVED).** Two distinguished households in a general
household set, unlike patience, curvatures above one, not asked
equal, the less patient doing some of the work, an outcome in
the band, and the less patient holding claims at dates that never
stop coming. Then comeback dates never stop coming either: after
every date `T` there is a date `t` at which it holds nothing,
holds claims at `t + 1`, eats less than its pay at `t + 1`, and
its patience times the return into `t + 1` is at most what it eats
at `t + 1` over what it ate at `t`, to its curvature. The out date
is `less_patient_runs_out_unlike_curvature`; the comeback date is
the first date from then on at which it holds claims at the next
date, so it holds nothing at that date itself; the two bounds are
`come_back_eats_below_pay`. This is the exact sequence condition a
comeback shape must meet, at the outcome's own dates, with the
outcome's own pay and return, already net of the levy, whose
part is NOWHERE as in `ret_ge_band`: nothing is assumed. It is
necessary, not sufficient. Whether
capital in the band can keep holding the return down this way,
again and again, and whether a comeback outcome exists without
the impatience condition, remain OPEN. -/
theorem come_back_often_return_bound [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {i j : I} (hβ : W.P.β j < W.P.β i)
    (hℓj : 0 < W.ℓ j)
    (hback : ∀ T, ∃ t, T ≤ t ∧ 0 < a j (at' t)) (T : ℕ) :
    ∃ t, T ≤ t ∧ a j (at' t) = 0 ∧ 0 < a j (at' (t + 1))
      ∧ eatN W c z a j (at' (t + 1)) < W.y c z j (at' (t + 1))
      ∧ W.P.β j * W.r c z (at' (t + 1))
        ≤ (eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t)) ^ W.σ j := by
  classical
  obtain ⟨s, hsT, hs0⟩ :=
    less_patient_runs_out_unlike_curvature G h hk hβ hℓj T
  obtain ⟨u, hu, hu0⟩ := hback (s + 1)
  obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  have hex : ∃ t, s ≤ t ∧ 0 < a j (at' (t + 1)) := ⟨v, by omega, hu0⟩
  set t := Nat.find hex with ht_def
  obtain ⟨hts, ht1⟩ := Nat.find_spec hex
  have ht0 : a j (at' t) = 0 := by
    rcases eq_or_lt_of_le hts with hst | hst
    · rw [ht_def]; exact hst ▸ hs0
    · have hmin := Nat.find_min' hex (m := t - 1)
      have hnot : ¬ (s ≤ t - 1 ∧ 0 < a j (at' (t - 1 + 1))) := by
        intro hcon
        exact absurd (hmin hcon) (by omega)
      have hle : a j (at' t) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hnot ⟨by omega, by rwa [show t - 1 + 1 = t by omega]⟩
      exact le_antisymm hle (h.votes.limits j _).1
  obtain ⟨heats, hbound⟩ :=
    come_back_eats_below_pay G.base G.ok h.votes hk ht0 ht1
  exact ⟨t, hsT.trans hts, ht0, ht1, heats, hbound⟩

/-- **The impatience condition is not empty (witness).** Patience
`1 / 2`, return top `9 / 8`, lowest pay `10`, highest pay `11` and
curvature `2` meet the condition of `impatient_out_stays_out` as a
condition on those quantities: patience times the return top times
(highest pay over lowest pay) to the curvature is below one. These
are numbers meeting the condition, not an outcome of the core and
not a `Givens` economy; no outcome meeting it is claimed here. -/
theorem impatient_condition_witness :
    ∃ β R lo hi σ : ℝ, 0 < β ∧ β < 1 ∧ 1 < R ∧ 0 < lo ∧ lo < hi
      ∧ 1 < σ ∧ β * R * (hi / lo) ^ σ < 1 := by
  refine ⟨1 / 2, 9 / 8, 10, 11, 2, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hpow : ((11 : ℝ) / 10) ^ (2 : ℝ) = 121 / 100 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hpow]
  norm_num

/-- **Coming back again and again needs the pay to jump against the
return, again and again (PROVED).** The comeback dates of
`come_back_often_return_bound`, with the eating ratio replaced by the
pay ratio. At the out date `t` the less patient carries nothing out,
so what it eats there is at least its pay there: the return on the
claims coming in is not negative (`Givens.ret_le`, with
`VoteBase.δ_lt_one`), the claims coming in are not negative
(`CoreReads.ain_nonneg`), and nothing is taken off for claims carried
out. At the comeback date `t + 1` it eats below its pay there, by
`come_back_often_return_bound`. So the eating ratio there is below
the pay ratio there, and its patience times the return into `t + 1`
is below the pay ratio to its curvature. In particular, at a comeback
date where the return is at least one over its patience, its pay
must rise into the comeback date. The pay is the outcome's own, paid
for by the wage in the band (`Givens.wage_in`, `Givens.pay_bounds`,
labour share positive); the return is the outcome's own, both
already net of the levy, whose part is NOWHERE as in
`ret_ge_band`. This is necessary, not sufficient. Whether
capital in the band, tied to the return and the pay by production,
can keep making the pay jump this way, again and again, is OPEN:
`band_capital_comeback_NEGATIVE` shows the band, clearing, both
budgets and both margin conditions together do not rule it out, so a
proof either way must use the link from capital to the return and
the pay across dates, which no theorem here yet gives. -/
theorem come_back_often_pay_bound [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {i j : I} (hβ : W.P.β j < W.P.β i)
    (hℓj : 0 < W.ℓ j)
    (hback : ∀ T, ∃ t, T ≤ t ∧ 0 < a j (at' t)) (T : ℕ) :
    ∃ t, T ≤ t ∧ a j (at' t) = 0 ∧ 0 < a j (at' (t + 1))
      ∧ eatN W c z a j (at' (t + 1)) < W.y c z j (at' (t + 1))
      ∧ W.P.β j * W.r c z (at' (t + 1))
        ≤ (eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t)) ^ W.σ j
      ∧ W.P.β j * W.r c z (at' (t + 1))
        < (W.y c z j (at' (t + 1)) / W.y c z j (at' t)) ^ W.σ j := by
  obtain ⟨t, htT, ht0, ht1, heats, hbound⟩ :=
    come_back_often_return_bound G h hk hβ hℓj hback T
  have hy : ∀ n, 0 < W.y c z j n := by
    intro n
    rw [VInf.Plain.y]
    exact mul_pos hℓj (G.pay_bounds.1.trans_le (G.wage_in h n).1)
  have hr : 0 ≤ W.r c z (at' t) := by
    have h1 := (G.ret_le h (at' t)).1
    linarith [G.base.δ_lt_one]
  have hain : 0 ≤ ain (W.house c) j (a j) (at' t) :=
    CoreReads.ain_nonneg G.base (fun m => (h.votes.limits j m).1) _
  have hge : W.y c z j (at' t) ≤ eatN W c z a j (at' t) := by
    show W.y c z j (at' t)
      ≤ W.r c z (at' t) * ain (W.house c) j (a j) (at' t)
        + W.y c z j (at' t) - a j (at' t)
    rw [ht0]
    have := mul_nonneg hr hain
    linarith
  have hσ : 0 < W.σ j := by linarith [G.base.σ_gt_one j]
  have hratio : eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t)
      < W.y c z j (at' (t + 1)) / W.y c z j (at' t) :=
    (div_lt_div_of_pos_right heats (h.votes.pos j _)).trans_le
      (div_le_div_of_nonneg_left (hy _).le (hy _) hge)
  have hpow : (eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t)) ^ W.σ j
      < (W.y c z j (at' (t + 1)) / W.y c z j (at' t)) ^ W.σ j :=
    Real.rpow_lt_rpow
      (div_pos (h.votes.pos j _) (h.votes.pos j _)).le hratio hσ
  exact ⟨t, htT, ht0, ht1, heats, hbound, hbound.trans_lt hpow⟩

/-- **Band capital, clearing, both budgets and both margins do not
rule out meeting the comeback bound again and again (NEGATIVE, for
those conditions).** The paths of `stays_out_NEGATIVE`, with the
missing accounts filled in at the sequence level. The more patient
holds `3` at every date; the less patient holds `1 / 3` at even dates
and nothing at odd dates; capital is the sum, `10 / 3` at even dates
and `3` at odd dates, in the band from `3` to `10 / 3`, so clearing
holds at every date. The more patient's pay is `525 / 128` at even
dates and `1` at odd dates, the less patient's pay is fixed at
`13 / 3`, both positive and bounded, and both budgets hold at every
date after the first, at the alternating returns `81 / 128` and `2`.
Both margin conditions hold as in `stays_out_NEGATIVE`, and at every
odd date the less patient is out, holds claims at the next date,
eats below its pay there, and meets the comeback return bound of
`come_back_often_return_bound` there. So capital staying in a band,
clearing, both budgets, both margins and bounded pay and return,
together, can meet the bound again and again. What is still absent
is the link from capital to the return and the pay: here the low
return `81 / 128` into a comeback date follows the low capital `3`,
and the high return `2` follows the high capital `10 / 3`, the
opposite way from `Pair.ret_falls`, and the more patient's pay is
high after low capital and low after high capital, the opposite way
from `Pair.more_made`. Those two theorems compare two outcomes at
one date with the same split and the same path of compute; they do
not compare two dates of one outcome, where the split, the compute
and the investment differ. That cross-date link, from `all_ret` and
`Falls`, is the exact step still missing: whether it rules the
comeback shape out, or an outcome in the band meets the bound again
and again with capital high at the out dates, is OPEN. These are
paths meeting the stated equations, not an outcome of the core, and
no outcome is claimed from them. -/
theorem band_capital_comeback_NEGATIVE :
    ∃ ci cj ai aj K r yi yj : ℕ → ℝ, ∃ βi βj σ : ℝ,
      0 < βj ∧ βj < βi ∧ βi < 1 ∧ 1 < σ ∧
      (∀ t, 0 < r t ∧ r t ≤ 2) ∧
      (∀ t, 0 < yi t ∧ yi t ≤ 525 / 128) ∧ (∀ t, yj t = 13 / 3) ∧
      (∀ t, 3 ≤ ci t ∧ ci t ≤ 4) ∧ (∀ t, 4 ≤ cj t ∧ cj t ≤ 5) ∧
      (∀ t, ai t = 3) ∧ (∀ t, 0 ≤ aj t) ∧
      (∀ t, K t = ai t + aj t) ∧ (∀ t, 3 ≤ K t ∧ K t ≤ 10 / 3) ∧
      (∀ t, ci t ^ (-σ) = βi * r (t + 1) * ci (t + 1) ^ (-σ)) ∧
      (∀ t, βj * r (t + 1) * cj (t + 1) ^ (-σ) ≤ cj t ^ (-σ)) ∧
      (∀ t, 0 < aj t → cj t ^ (-σ) = βj * r (t + 1) * cj (t + 1) ^ (-σ)) ∧
      (∀ t, ci (t + 1) = yi (t + 1) + r (t + 1) * ai t - ai (t + 1)) ∧
      (∀ t, cj (t + 1) = yj (t + 1) + r (t + 1) * aj t - aj (t + 1)) ∧
      (∀ t, Even t → K t = 10 / 3 ∧ r (t + 1) = 2) ∧
      (∀ t, ¬ Even t → K t = 3 ∧ r (t + 1) = 81 / 128) ∧
      ∀ T, ∃ t, T ≤ t ∧ aj t = 0 ∧ 0 < aj (t + 1)
        ∧ cj (t + 1) < yj (t + 1)
        ∧ βj * r (t + 1) ≤ (cj (t + 1) / cj t) ^ σ := by
  have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) := fun x hx => by
    rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
  have hodd : ∀ t : ℕ, Even t → ¬ Even (t + 1) := by
    intro t ht
    rw [Nat.even_add_one]
    exact not_not_intro ht
  have heven : ∀ t : ℕ, ¬ Even t → Even (t + 1) := by
    intro t ht
    rw [Nat.even_add_one]
    exact ht
  refine ⟨fun t => if Even t then 3 else 4,
    fun t => if Even t then 4 else 5,
    fun _ => 3,
    fun t => if Even t then 1 / 3 else 0,
    fun t => if Even t then 10 / 3 else 3,
    fun t => if Even t then 81 / 128 else 2,
    fun t => if Even t then 525 / 128 else 1,
    fun _ => 13 / 3,
    8 / 9, 25 / 32, 2,
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun t => by by_cases ht : Even t <;> norm_num [ht],
    fun t => by by_cases ht : Even t <;> norm_num [ht],
    fun _ => rfl,
    fun t => by by_cases ht : Even t <;> simp [ht] <;> norm_num,
    fun t => by by_cases ht : Even t <;> simp [ht] <;> norm_num,
    fun _ => rfl,
    fun t => by by_cases ht : Even t <;> simp [ht],
    fun t => by by_cases ht : Even t <;> norm_num [ht],
    fun t => by by_cases ht : Even t <;> simp [ht] <;> norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : Even t
    · simp only [ht, hodd t ht, ite_true, ite_false]
      rw [he 3 (by norm_num), he 4 (by norm_num)]
      norm_num
    · simp only [ht, heven t ht, ite_true, ite_false]
      rw [he 4 (by norm_num), he 3 (by norm_num)]
      norm_num
  · intro t
    by_cases ht : Even t
    · simp only [ht, hodd t ht, ite_true, ite_false]
      rw [he 4 (by norm_num), he 5 (by norm_num)]
      norm_num
    · simp only [ht, heven t ht, ite_true, ite_false]
      rw [he 5 (by norm_num), he 4 (by norm_num)]
      norm_num
  · intro t ht0
    by_cases ht : Even t
    · simp only [ht, hodd t ht, ite_true, ite_false]
      rw [he 4 (by norm_num), he 5 (by norm_num)]
      norm_num
    · simp only [ht, ite_false] at ht0
      exact absurd ht0 (lt_irrefl 0)
  · intro t
    by_cases ht : Even t
    · simp only [ite_eq_right (hodd t ht)]
      norm_num
    · simp only [ite_eq_left (heven t ht)]
      norm_num
  · intro t
    by_cases ht : Even t
    · simp only [ht, hodd t ht, ite_true, ite_false]
      norm_num
    · simp only [ht, heven t ht, ite_true, ite_false]
      norm_num
  · intro t ht
    simp only [ht, hodd t ht, ite_true, ite_false]
    exact ⟨trivial, trivial⟩
  · intro t ht
    simp only [ht, heven t ht, ite_true, ite_false]
    exact ⟨trivial, trivial⟩
  · intro T
    refine ⟨2 * T + 1, by omega, ?_, ?_, ?_, ?_⟩
    · have ht : ¬ Even (2 * T + 1) := by
        rintro ⟨k, hk⟩
        omega
      simp [ht]
    · have ht : Even (2 * T + 1 + 1) := ⟨T + 1, by ring⟩
      simp [ht]
    · have ht : Even (2 * T + 1 + 1) := ⟨T + 1, by ring⟩
      simp only [ht, ite_true]
      norm_num
    · have ht : ¬ Even (2 * T + 1) := by
        rintro ⟨k, hk⟩
        omega
      have ht1 : Even (2 * T + 1 + 1) := ⟨T + 1, by ring⟩
      simp only [ht, ht1, ite_true, ite_false]
      have hpow : ((4 : ℝ) / 5) ^ (2 : ℝ) = 16 / 25 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      rw [hpow]
      norm_num


/-- **The band holds the return up (PROVED).** In an outcome in the
band, the return at every node is at least what is left of capital
after wear, plus capital's kept share of the least output in the
band, spread over the most capital in the band. Claims earn
capital's part of output and the rent that is not invested
(`CoreOneWhenUnlike.all_ret`); the rent not invested is not
negative (`NodeLinks.capacity`), capital's kept share is at least
`α - thi * lbar` because the levy split and the levy rate are each
held down, output is at least `Y cT m0` in the band, and capital
coming in is at most `M`, so spreading the same earnings over it
cannot pay less per unit than spreading them over `M`. The
`1 - δ` term is paid by the undepreciated capital stock carried
in, not by output; the second term is paid by capital's kept
share of output in the band, that is capital's share net of its
part of the levy, so this floor is a lower bound net of the levy.
The levy part itself is NOWHERE in this accounting: the levy
counts as used up and no receiver's budget is followed. The rest
of output goes to its other receivers (wages and rent, the rent
not invested being dropped here only as a non-negative term in
`all_ret`, paid to claims). This is the floor under the return that
`come_back_often_return_bound` needs tested: capital in the band
cannot hold the return below it, at any date. -/
theorem ret_ge_band (G : Givens W lbar k m0 M cT e)
    (h : Out W c z a m0 M cT) (n : IHist Unit) :
    (1 - W.P.δ) + (W.prod.α - W.thi * lbar) * W.prod.Y cT m0 / M
      ≤ W.r c z n := by
  have H := G.base.mreg
  have hM : 0 < M := G.top_ret.1
  have hKb := G.K_in h n
  have hY : W.prod.Y cT m0 ≤ yN (W.full c) plain z n :=
    H.Y_mono G.cT_pos (G.C_in h n) G.m0_pos hKb.1
  have hY0 : 0 < W.prod.Y cT m0 := H.Y_pos G.cT_pos G.m0_pos
  have hα : 0 < W.prod.α - W.thi * lbar := by linarith [G.base.cap_ok]
  have hlev : z n 2 * W.lam n ≤ W.thi * lbar :=
    mul_le_mul ((W.full c).wide (h.votes.split_mem n)).2 (G.ok.lam_le n)
      (G.ok.lam_nonneg n) (G.base.tlo_nonneg.trans G.base.tlo_le)
  have hcap : (W.prod.α - W.thi * lbar) * W.prod.Y cT m0
      ≤ (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n :=
    mul_le_mul (by linarith) hY hY0.le (by linarith)
  have hret := all_ret (h.links n)
  have hrn : iN (W.full c) plain z n ≤ rnN (W.full c) plain z n :=
    (h.links n).capacity.2.1
  have hge : (W.prod.α - W.thi * lbar) * W.prod.Y cT m0
      ≤ (W.r c z n - (1 - W.P.δ)) * kN (W.full c) plain z n := by
    have heq : (W.r c z n - (1 - W.P.δ)) * kN (W.full c) plain z n
        = (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
          + (rnN (W.full c) plain z n - iN (W.full c) plain z n) := by
      rw [sub_mul, hret]; ring
    rw [heq]; linarith
  have hnonneg : 0 ≤ W.r c z n - (1 - W.P.δ) := (G.ret_le h n).1
  have hMge : (W.prod.α - W.thi * lbar) * W.prod.Y cT m0
      ≤ (W.r c z n - (1 - W.P.δ)) * M :=
    hge.trans (mul_le_mul_of_nonneg_left hKb.2 hnonneg)
  have hdiv : (W.prod.α - W.thi * lbar) * W.prod.Y cT m0 / M
      ≤ W.r c z n - (1 - W.P.δ) := (div_le_iff₀ hM).2 hMge
  linarith

/-- **One comeback already tests the band (PROVED).** If a household
doing some of the work holds nothing at date `t` and holds claims
at date `t + 1` in an outcome in the band, then its patience times
the band's return floor of `ret_ge_band` is below (highest pay
over lowest pay) to its curvature. For at the comeback date it
eats below its pay (`come_back_eats_below_pay`), so below its
share of the highest pay in the band; at the out date it eats its
pay and whatever its claims coming in return, so at least its
share of the lowest pay. Its eating ratio into the comeback date
is therefore below highest pay over lowest pay, and
`come_back_eats_below_pay` bounds patience times the return into
that date by that ratio to its curvature, while `ret_ge_band`
holds that return up. So capital in the band can meet the
comeback bound of `come_back_often_return_bound`, once or again
and again, only when this condition on the givens holds: patience
times the return floor below the pay ratio to the curvature. Financing open
(`hk`) is used, through `come_back_eats_below_pay`. The pay
bounds are paid by the wage in the band (`Givens.wage_in`); the
return floor is paid as in `ret_ge_band` (undepreciated stock
plus capital's kept share of output); the eating below pay at
the comeback date is paid for by holding nothing at `t`, so no
claims come in. The return floor is a lower bound net of the
levy, whose part is NOWHERE as in `ret_ge_band`. The condition is
necessary, not sufficient: meeting it does not give a comeback,
in one outcome or again and again, and that remains OPEN. -/
theorem come_back_band_necessary [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {j : I} (hℓj : 0 < W.ℓ j)
    {t : ℕ} (hj : a j (at' t) = 0) (hj1 : 0 < a j (at' (t + 1))) :
    W.P.β j * ((1 - W.P.δ)
        + (W.prod.α - W.thi * lbar) * W.prod.Y cT m0 / M)
      < (W.prod.ω * W.prod.top M
        / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0))
        ^ W.σ j := by
  obtain ⟨heats, hbound⟩ :=
    come_back_eats_below_pay G.base G.ok h.votes hk hj hj1
  set lo : ℝ := (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0 with hlo_def
  set hi : ℝ := W.prod.ω * W.prod.top M with hhi_def
  have hlo : 0 < lo := G.pay_bounds.1
  have hhi : 0 < hi := G.pay_bounds.2
  have hy : ∀ n, W.ℓ j * lo ≤ W.y c z j n ∧ W.y c z j n ≤ W.ℓ j * hi :=
    fun n => by
      rw [VInf.Plain.y]
      exact ⟨mul_le_mul_of_nonneg_left (G.wage_in h n).1 hℓj.le,
        mul_le_mul_of_nonneg_left (G.wage_in h n).2 hℓj.le⟩
  have hcj0 : W.ℓ j * lo ≤ eatN W c z a j (at' t) := by
    have hr0 : 0 ≤ W.r c z (at' t) := by
      have h1 := (G.ret_le h (at' t)).1
      linarith [G.base.δ_lt_one]
    have hain0 : 0 ≤ ain (W.house c) j (a j) (at' t) :=
      CoreReads.ain_nonneg G.base (fun m => (h.votes.limits j m).1) (at' t)
    have heq : eatN W c z a j (at' t)
        = W.r c z (at' t) * ain (W.house c) j (a j) (at' t)
          + W.y c z j (at' t) := by
      show W.r c z (at' t) * ain (W.house c) j (a j) (at' t)
          + W.y c z j (at' t) - a j (at' t) = _
      rw [hj]; ring
    rw [heq]
    have h2 := mul_nonneg hr0 hain0
    linarith [(hy (at' t)).1]
  have hcj1 : eatN W c z a j (at' (t + 1)) < W.ℓ j * hi :=
    heats.trans_le (hy _).2
  have hpos0 : 0 < eatN W c z a j (at' t) :=
    (mul_pos hℓj hlo).trans_le hcj0
  have hratio : eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t)
      < hi / lo := by
    rw [div_lt_iff₀ hpos0]
    calc eatN W c z a j (at' (t + 1)) < W.ℓ j * hi := hcj1
      _ = (hi / lo) * (W.ℓ j * lo) := by field_simp
      _ ≤ (hi / lo) * eatN W c z a j (at' t) :=
          mul_le_mul_of_nonneg_left hcj0 (div_pos hhi hlo).le
  have hσ : 0 < W.σ j := by linarith [G.base.σ_gt_one j]
  have hpow : (eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t))
        ^ W.σ j
      < (hi / lo) ^ W.σ j :=
    Real.rpow_lt_rpow (div_pos (h.votes.pos j _) hpos0).le hratio hσ
  have hβ : 0 < W.P.β j := G.base.reg.β_pos j
  have hfloor : W.P.β j * ((1 - W.P.δ)
        + (W.prod.α - W.thi * lbar) * W.prod.Y cT m0 / M)
      ≤ W.P.β j * W.r c z (at' (t + 1)) :=
    mul_le_mul_of_nonneg_left (ret_ge_band G h (at' (t + 1))) hβ.le
  exact (hfloor.trans hbound).trans_lt hpow

/-- **Patient enough against the return floor, out stays out
(PROVED).** The other side of `impatient_out_stays_out`. A
household doing some of the work whose patience times the band's
return floor of `ret_ge_band` is at least (highest pay over
lowest pay) to its curvature, and which holds no claims at date
`T`, holds none at any date from `T` on. For the first date after
`T` at which it held claims would be a comeback date, and
`come_back_band_necessary` says one comeback already needs
patience times the return floor below the pay ratio to the
curvature. Capital in the band cannot hold the return down
enough for this household to come back, once or again and again:
the comeback bound of `come_back_often_return_bound` cannot be
met at any comeback date, because eating at a comeback date is
below the highest pay and eating at the out date before it is at
least the lowest pay, so the eating ratio the bound needs is
capped by the pay ratio while the return is floored by the band.
Financing open (`hk`) is used, through
`come_back_band_necessary`; being the less patient is not
needed for this step. This condition and the impatience
condition of `impatient_out_stays_out` are not complements:
the middle window is exactly where neither holds, that is,
patience times the highest return in the band times the pay
ratio to the curvature is at least one (impatience fails) and
the pay ratio to the curvature is above patience times the
return floor (this condition fails). Dropping the condition, coming back occurs at the margin
level (`stays_out_NEGATIVE`: patience `25 / 32`, comeback return
`81 / 128`, fixed pay, so patience times that return is below
one, the pay ratio there, and it is out and back again and
again); those are paths meeting the margin equations, not an
outcome, and an outcome-level comeback when the condition fails
is still OPEN. The condition is not empty:
`patient_condition_witness`. -/
theorem patient_out_stays_out [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {j : I} (hℓj : 0 < W.ℓ j)
    (hcond : (W.prod.ω * W.prod.top M
        / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0))
        ^ W.σ j
      ≤ W.P.β j * ((1 - W.P.δ)
        + (W.prod.α - W.thi * lbar) * W.prod.Y cT m0 / M))
    {T : ℕ} (houtT : a j (at' T) = 0) :
    ∀ t, T ≤ t → a j (at' t) = 0 := by
  intro t htT
  rcases eq_or_lt_of_le htT with rfl | htT
  · exact houtT
  · by_contra hne
    have hpos : 0 < a j (at' t) :=
      lt_of_le_of_ne (h.votes.limits j _).1 (Ne.symm hne)
    have hex : ∃ s, T < s ∧ 0 < a j (at' s) := ⟨t, htT, hpos⟩
    set s := Nat.find hex with hs_def
    obtain ⟨hsT, hspos⟩ := Nat.find_spec hex
    have hprev : a j (at' (s - 1)) = 0 := by
      by_cases hs1 : s - 1 = T
      · rw [hs1]; exact houtT
      · by_contra hne'
        have hpos' : 0 < a j (at' (s - 1)) :=
          lt_of_le_of_ne (h.votes.limits j _).1 (Ne.symm hne')
        have hmin := Nat.find_min' hex (m := s - 1) ⟨by omega, hpos'⟩
        omega
    have hback := come_back_band_necessary G h hk hℓj (t := s - 1) hprev
      (by rwa [show s - 1 + 1 = s by omega])
    linarith

/-- **Two outcomes, the patient household out at one date in both:
one outcome from then on, at the price of capital agreeing
(PARTIAL).** As `pair_impatient_tail_one_outcome`, with
`patient_out_stays_out` in place of `impatient_out_stays_out`:
two households only, both doing some of the work, unlike
patience with `j` the less patient, two outcomes in one band
with the same split of the levy and the same path of compute
(`Pair`), financing open, the less patient meeting the
return-floor condition and out at `T` in both outcomes, staying out is derived in both, because
capital in the band cannot hold the return down enough for a
comeback, and `tail_one_outcome` then gives exact agreement from
`T` on if capital agrees at `T`. Capital agreement is still
assumed, so this is PARTIAL: exact capital agreement, the
comeback shape when neither condition holds, and two outcomes
themselves remain open. -/
theorem pair_patient_tail_one_outcome [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓi : 0 < W.ℓ i) (hℓj : 0 < W.ℓ j)
    (hcond : (W.prod.ω * W.prod.top M
        / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0))
        ^ W.σ j
      ≤ W.P.β j * ((1 - W.P.δ)
        + (W.prod.α - W.thi * lbar) * W.prod.Y cT m0 / M))
    (h : Pair W c z a z' a' m0 M cT) {T : ℕ}
    (houtT : a j (at' T) = 0) (houtT' : a' j (at' T) = 0)
    (hcap : z (at' T) 0 = z' (at' T) 0) :
    (∀ t, T ≤ t → z (at' t) 0 = z' (at' t) 0)
      ∧ (∀ t, T ≤ t → a i (at' t) = a' i (at' t))
      ∧ (∀ t, T ≤ t → a j (at' t) = a' j (at' t))
      ∧ ∀ t, T < t →
        eatN W c z a i (at' t) = eatN W c z' a' i (at' t)
        ∧ eatN W c z a j (at' t) = eatN W c z' a' j (at' t) :=
  tail_one_outcome G hk h2 hβ hℓi h
    (patient_out_stays_out G h.one hk hℓj hcond houtT)
    (patient_out_stays_out G h.two hk hℓj hcond houtT') hcap

/-- **Two outcomes, the patient household out at one date in both:
exact agreement from some date on, or a positive capital gap
arbitrarily small again and again (PARTIAL).** As
`pair_impatient_agree_or_gap_close`, with `patient_out_stays_out`
in place of `impatient_out_stays_out`: two households only,
both doing some of the work, unlike patience with `j` the less
patient, two outcomes in one band with the same split of the
levy and the same path of compute (`Pair`), financing open,
the less patient meeting the return-floor condition and out at
`T` in both outcomes: staying out from `T` on in both outcomes
is derived, and then
`tail_agree_or_gap_positive_close` gives the two shapes. Which
shape occurs is not decided, so this is PARTIAL: exact capital
agreement, the comeback shape when neither condition holds, and
two outcomes themselves remain open. -/
theorem pair_patient_agree_or_gap_close [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓi : 0 < W.ℓ i) (hℓj : 0 < W.ℓ j)
    (hcond : (W.prod.ω * W.prod.top M
        / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0))
        ^ W.σ j
      ≤ W.P.β j * ((1 - W.P.δ)
        + (W.prod.α - W.thi * lbar) * W.prod.Y cT m0 / M))
    (h : Pair W c z a z' a' m0 M cT) {T : ℕ}
    (houtT : a j (at' T) = 0) (houtT' : a' j (at' T) = 0) :
    (∃ S, T ≤ S
      ∧ (∀ t, S ≤ t → z (at' t) 0 = z' (at' t) 0)
      ∧ (∀ t, S ≤ t → a i (at' t) = a' i (at' t))
      ∧ (∀ t, S ≤ t → a j (at' t) = a' j (at' t))
      ∧ ∀ t, S < t →
        eatN W c z a i (at' t) = eatN W c z' a' i (at' t)
        ∧ eatN W c z a j (at' t) = eatN W c z' a' j (at' t))
    ∨ ((∀ t, T ≤ t → z (at' t) 0 ≠ z' (at' t) 0)
      ∧ ∀ ε > 0, ∀ T₀, ∃ t, T₀ ≤ t
        ∧ |z (at' t) 0 - z' (at' t) 0| < ε) :=
  tail_agree_or_gap_positive_close G hk h2 hβ hℓi h
    (patient_out_stays_out G h.one hk hℓj hcond houtT)
    (patient_out_stays_out G h.two hk hℓj hcond houtT')

/-- **The return-floor condition is not empty (witness).** Patience
`19 / 20`, return floor `6 / 5`, lowest pay `20`, highest pay
`21` and curvature `2` meet the condition of
`patient_out_stays_out` as a condition on those quantities:
(highest pay over lowest pay) to the curvature is at most
patience times the return floor. These are numbers meeting the
condition, not an outcome of the core and not a `Givens` economy;
joint non-vacuity with the `Givens` band conditions is OPEN and
no outcome meeting it is claimed here. -/
theorem patient_condition_witness :
    ∃ β Rlo lo hi σ : ℝ, 0 < β ∧ β < 1 ∧ 1 < Rlo ∧ 0 < lo ∧ lo < hi
      ∧ 1 < σ ∧ (hi / lo) ^ σ ≤ β * Rlo := by
  refine ⟨19 / 20, 6 / 5, 20, 21, 2, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hpow : ((21 : ℝ) / 20) ^ (2 : ℝ) = 441 / 400 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hpow]
  norm_num

/-- **The return floor at the capital actually carried in (PROVED).**
Sharper than `ret_ge_band`: at every node the return is at least
`1 - δ` plus capital's kept share of the output at that node spread
over the capital carried into that node, not the least output in
the band spread over the most capital in the band. The `1 - δ`
term is paid by the undepreciated capital stock carried in, the
second by capital's kept share of output net of its part of the
levy, so this floor is a lower bound net of the levy, the levy
part NOWHERE as in `ret_ge_band`, the rent not invested dropped
only as a non-negative term paid to claims, exactly as there;
the only change is that neither the output nor the capital is
replaced by its band extreme. So `ret_ge_band` is this floor with
both quantities worsened to the band, and wherever output is above
its band least or capital below its band most, this floor is
strictly higher. -/
theorem ret_ge_own_capital (G : Givens W lbar k m0 M cT e)
    (h : Out W c z a m0 M cT) (n : IHist Unit) :
    (1 - W.P.δ) + (W.prod.α - W.thi * lbar)
        * yN (W.full c) plain z n / kN (W.full c) plain z n
      ≤ W.r c z n := by
  have H := G.base.mreg
  have hKb := G.K_in h n
  have hKpos : 0 < kN (W.full c) plain z n :=
    G.m0_pos.trans_le hKb.1
  have hY0 : 0 < yN (W.full c) plain z n :=
    H.Y_pos (G.cT_pos.trans_le (G.C_in h n)) hKpos
  have hlev : z n 2 * W.lam n ≤ W.thi * lbar :=
    mul_le_mul ((W.full c).wide (h.votes.split_mem n)).2 (G.ok.lam_le n)
      (G.ok.lam_nonneg n) (G.base.tlo_nonneg.trans G.base.tlo_le)
  have hcap : (W.prod.α - W.thi * lbar) * yN (W.full c) plain z n
      ≤ (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n :=
    mul_le_mul_of_nonneg_right (by linarith) hY0.le
  have hret := all_ret (h.links n)
  have hrn : iN (W.full c) plain z n ≤ rnN (W.full c) plain z n :=
    (h.links n).capacity.2.1
  have hge : (W.prod.α - W.thi * lbar) * yN (W.full c) plain z n
      ≤ (W.r c z n - (1 - W.P.δ)) * kN (W.full c) plain z n := by
    have heq : (W.r c z n - (1 - W.P.δ)) * kN (W.full c) plain z n
        = (W.prod.α - z n 2 * W.lam n) * yN (W.full c) plain z n
          + (rnN (W.full c) plain z n - iN (W.full c) plain z n) := by
      rw [sub_mul, hret]; ring
    rw [heq]; linarith
  have hdiv : (W.prod.α - W.thi * lbar) * yN (W.full c) plain z n
        / kN (W.full c) plain z n
      ≤ W.r c z n - (1 - W.P.δ) := (div_le_iff₀ hKpos).2 hge
  linarith

/-- **One comeback, at the capital actually carried into it
(PROVED).** Sharper than `come_back_band_necessary` in three
places, all necessary conditions only. A household doing some of
the work holds nothing at date `t` and holds claims at date
`t + 1`. First, the band return floor of `ret_ge_band` is at most
the own-capital floor of `ret_ge_own_capital` at the comeback
date, output there over the capital `z (at' t) 0` carried out of
the out date into the comeback date. Second, patience times that
own floor is below (highest pay over lowest pay) to its curvature,
and below its own pay ratio into the comeback date, pay at
`t + 1` over pay at `t`, to its curvature: at the out date it
eats at least its pay, at the comeback date below its pay
(`come_back_eats_below_pay`), so the eating ratio the margin
inequality bounds is below both ratios. Third, the claims it
carries out of the comeback date are below its pay there, since
no claims come into that date and what it eats there is positive:
the jump from holding nothing to holding claims in one date is
paid for out of that date's pay alone. The pay bounds are paid by
the wage in the band (`Givens.wage_in`); the own floor is paid as
in `ret_ge_own_capital`, a lower bound net of the levy, whose
part is NOWHERE as there.
Meeting any of these does not give a comeback: sufficiency, once
or again and again, is OPEN, for the cross-date reason in
`band_capital_comeback_NEGATIVE`. -/
theorem come_back_capital_necessary [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {j : I} (hℓj : 0 < W.ℓ j)
    {t : ℕ} (hj : a j (at' t) = 0) (hj1 : 0 < a j (at' (t + 1))) :
    W.P.β j * ((1 - W.P.δ)
        + (W.prod.α - W.thi * lbar) * W.prod.Y cT m0 / M)
      ≤ W.P.β j * ((1 - W.P.δ)
        + (W.prod.α - W.thi * lbar)
            * yN (W.full c) plain z (at' (t + 1)) / z (at' t) 0)
    ∧ W.P.β j * ((1 - W.P.δ)
        + (W.prod.α - W.thi * lbar)
            * yN (W.full c) plain z (at' (t + 1)) / z (at' t) 0)
      < (W.prod.ω * W.prod.top M
        / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0))
        ^ W.σ j
    ∧ W.P.β j * ((1 - W.P.δ)
        + (W.prod.α - W.thi * lbar)
            * yN (W.full c) plain z (at' (t + 1)) / z (at' t) 0)
      < (W.y c z j (at' (t + 1)) / W.y c z j (at' t)) ^ W.σ j
    ∧ a j (at' (t + 1)) < W.y c z j (at' (t + 1)) := by
  obtain ⟨heats, hbound⟩ :=
    come_back_eats_below_pay G.base G.ok h.votes hk hj hj1
  have H := G.base.mreg
  have hβ : 0 < W.P.β j := G.base.reg.β_pos j
  have hα : 0 < W.prod.α - W.thi * lbar := by linarith [G.base.cap_ok]
  have hkN : kN (W.full c) plain z (at' (t + 1)) = z (at' t) 0 := by
    rw [← CompleteLoopLongShare.at_succ]
    exact CoreForgetsStart.kN_ich W c z (at' t) ()
  have hfloor : (1 - W.P.δ)
        + (W.prod.α - W.thi * lbar)
            * yN (W.full c) plain z (at' (t + 1)) / z (at' t) 0
      ≤ W.r c z (at' (t + 1)) := by
    have h1 := ret_ge_own_capital G h (at' (t + 1))
    rwa [hkN] at h1
  have hβfloor : W.P.β j * ((1 - W.P.δ)
        + (W.prod.α - W.thi * lbar)
            * yN (W.full c) plain z (at' (t + 1)) / z (at' t) 0)
      ≤ W.P.β j * W.r c z (at' (t + 1)) :=
    mul_le_mul_of_nonneg_left hfloor hβ.le
  -- the band floor is the own floor with both quantities worsened
  have hband_le : W.P.β j * ((1 - W.P.δ)
        + (W.prod.α - W.thi * lbar) * W.prod.Y cT m0 / M)
      ≤ W.P.β j * ((1 - W.P.δ)
        + (W.prod.α - W.thi * lbar)
            * yN (W.full c) plain z (at' (t + 1)) / z (at' t) 0) := by
    have hY : W.prod.Y cT m0 ≤ yN (W.full c) plain z (at' (t + 1)) :=
      H.Y_mono G.cT_pos (G.C_in h _) G.m0_pos (G.K_in h _).1
    have hdiv : W.prod.Y cT m0 / M
        ≤ yN (W.full c) plain z (at' (t + 1)) / z (at' t) 0 :=
      div_le_div₀ (H.Y_pos (G.cT_pos.trans_le (G.C_in h _))
        (G.m0_pos.trans_le (G.K_in h _).1)).le hY
        (G.m0_pos.trans_le (h.band _).1) (h.band _).2
    have hmul := mul_le_mul_of_nonneg_left hdiv hα.le
    rw [← mul_div_assoc, ← mul_div_assoc] at hmul
    exact mul_le_mul_of_nonneg_left (by linarith) hβ.le
  set lo : ℝ := (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0 with hlo_def
  set hi : ℝ := W.prod.ω * W.prod.top M with hhi_def
  have hlo : 0 < lo := G.pay_bounds.1
  have hhi : 0 < hi := G.pay_bounds.2
  have hy : ∀ n, W.ℓ j * lo ≤ W.y c z j n ∧ W.y c z j n ≤ W.ℓ j * hi :=
    fun n => by
      rw [VInf.Plain.y]
      exact ⟨mul_le_mul_of_nonneg_left (G.wage_in h n).1 hℓj.le,
        mul_le_mul_of_nonneg_left (G.wage_in h n).2 hℓj.le⟩
  have hypos : ∀ n, 0 < W.y c z j n :=
    fun n => (mul_pos hℓj hlo).trans_le (hy n).1
  have hr0 : 0 ≤ W.r c z (at' t) := by
    have h1 := (G.ret_le h (at' t)).1
    linarith [G.base.δ_lt_one]
  have hain0 : 0 ≤ ain (W.house c) j (a j) (at' t) :=
    CoreReads.ain_nonneg G.base (fun m => (h.votes.limits j m).1) (at' t)
  have heq0 : eatN W c z a j (at' t)
      = W.r c z (at' t) * ain (W.house c) j (a j) (at' t)
        + W.y c z j (at' t) := by
    show W.r c z (at' t) * ain (W.house c) j (a j) (at' t)
        + W.y c z j (at' t) - a j (at' t) = _
    rw [hj]; ring
  have hge_y : W.y c z j (at' t) ≤ eatN W c z a j (at' t) := by
    rw [heq0]
    have h2 := mul_nonneg hr0 hain0
    linarith
  have hcj0 : W.ℓ j * lo ≤ eatN W c z a j (at' t) :=
    (hy _).1.trans hge_y
  have hcj1 : eatN W c z a j (at' (t + 1)) < W.ℓ j * hi :=
    heats.trans_le (hy _).2
  have hpos0 : 0 < eatN W c z a j (at' t) :=
    (mul_pos hℓj hlo).trans_le hcj0
  have hσ : 0 < W.σ j := by linarith [G.base.σ_gt_one j]
  have hratio_band : eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t)
      < hi / lo := by
    rw [div_lt_iff₀ hpos0]
    calc eatN W c z a j (at' (t + 1)) < W.ℓ j * hi := hcj1
      _ = (hi / lo) * (W.ℓ j * lo) := by field_simp
      _ ≤ (hi / lo) * eatN W c z a j (at' t) :=
          mul_le_mul_of_nonneg_left hcj0 (div_pos hhi hlo).le
  have hpow_band : (eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t))
        ^ W.σ j
      < (hi / lo) ^ W.σ j :=
    Real.rpow_lt_rpow (div_pos (h.votes.pos j _) hpos0).le hratio_band hσ
  have hratio_own : eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t)
      < W.y c z j (at' (t + 1)) / W.y c z j (at' t) :=
    (div_lt_div_of_pos_right heats (h.votes.pos j _)).trans_le
      (div_le_div_of_nonneg_left (hypos _).le (hypos _) hge_y)
  have hpow_own : (eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t))
        ^ W.σ j
      < (W.y c z j (at' (t + 1)) / W.y c z j (at' t)) ^ W.σ j :=
    Real.rpow_lt_rpow
      (div_pos (h.votes.pos j _) hpos0).le hratio_own hσ
  have hjump : a j (at' (t + 1)) < W.y c z j (at' (t + 1)) := by
    have heq1 : eatN W c z a j (at' (t + 1))
        = W.y c z j (at' (t + 1)) - a j (at' (t + 1)) := by
      show W.r c z (at' (t + 1)) * ain (W.house c) j (a j) (at' (t + 1))
          + W.y c z j (at' (t + 1)) - a j (at' (t + 1)) = _
      rw [CompleteLoopLongShare.ain_succ, hj]
      ring
    have hpos1 : 0 < eatN W c z a j (at' (t + 1)) := h.votes.pos j _
    linarith
  exact ⟨hband_le, (hβfloor.trans hbound).trans_lt hpow_band,
    (hβfloor.trans hbound).trans_lt hpow_own, hjump⟩

/-- **Stays out in both: the capital gap is summable, so it tends
to zero (PROVED).** Sharper than `tail_capital_close`, which gives
the gap arbitrarily small at dates that never stop coming. Here
the whole tail of gaps adds up to a finite total, so the gap
tends to zero along every late date, not only along a subsequence.
The step is the one `tail_capital_close` iterates, read at the
gap actually standing at each date instead of at a fixed size:
with capital ordered by `tail_ordered`, the sole holder's eating
ratio `X`, at least one after the staying out starts, is cut at
each date by the factor `1 + fall * gap` at that date, because
the outcome with more capital pays the lower return
(`Pair.ret_falls`, paid for by the same split and the same path
of compute) and the sole holder's margin equation
(`holder_return_eq`) turns that return gap into the eating cut,
the patience cancelling. So `X` falls at each date by at least
`fall * gap`, since `X` stays at least one; the falls telescope
against the starting value of `X`, and the gaps are summable.
Nothing named here is received from nowhere, return and pay net
of the levy, NOWHERE as in `ret_ge_band`: the return gap is paid by
`Pair.ret_falls`, the eating order by `tail_ordered`, the sole
holding by `two_person_out_holds_all` against the band. Summable
is still not finite agreement: a gap positive at every date can
be summable (`summable_gap_not_exact_NEGATIVE`), and whether the
capitals must ever meet exactly is still OPEN, narrowed by
`tail_agree_or_gap_positive_close` to a gap positive always and
now summable. No two outcomes are claimed. -/
theorem tail_gap_summable [W.Plain] (G : Givens W lbar k m0 M cT e)
    (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓi : 0 < W.ℓ i)
    (h : Pair W c z a z' a' m0 M cT) {T : ℕ}
    (hout : ∀ t, T ≤ t → a j (at' t) = 0)
    (hout' : ∀ t, T ≤ t → a' j (at' t) = 0) :
    Summable (fun t => |z (at' (T + t)) 0 - z' (at' (T + t)) 0|)
      ∧ Tendsto (fun t => |z (at' (T + t)) 0 - z' (at' (T + t)) 0|)
          atTop (𝓝 0) := by
  have hij : i ≠ j := fun he => by
    rw [he] at hβ
    exact lt_irrefl _ hβ
  -- one ordering direction: the signed gap from the date the
  -- staying out starts is summable
  have key : ∀ {z z' : Plan (IHist Unit)}
      {a a' : I → IHist Unit → ℝ},
      Pair W c z a z' a' m0 M cT →
      (∀ t, T ≤ t → a j (at' t) = 0) →
      (∀ t, T ≤ t → a' j (at' t) = 0) →
      z (at' T) 0 ≤ z' (at' T) 0 →
      Summable (fun t => z' (at' (T + t)) 0 - z (at' (T + t)) 0) := by
    intro z z' a a' h hout hout' hcap
    obtain ⟨hzord, -, heatord⟩ :=
      tail_ordered G hk h2 hβ hℓi h hout hout' hcap
    obtain ⟨-, -, hf⟩ := G.top_ret
    set X : ℕ → ℝ := fun t =>
      eatN W c z' a' i (at' t) ^ W.σ i
        / eatN W c z a i (at' t) ^ W.σ i with hX
    have hci : ∀ m, 0 < eatN W c z a i m := h.one.votes.pos i
    have hci' : ∀ m, 0 < eatN W c z' a' i m := h.two.votes.pos i
    have hσ : 0 < W.σ i := by linarith [G.base.σ_gt_one i]
    have hXge : ∀ t, T + 1 ≤ t → 1 ≤ X t := by
      intro t ht
      rw [hX]
      show 1 ≤ eatN W c z' a' i (at' t) ^ W.σ i
        / eatN W c z a i (at' t) ^ W.σ i
      rw [one_le_div (Real.rpow_pos_of_pos (hci _) _)]
      exact Real.rpow_le_rpow (hci _).le
        (heatord t (by omega)) hσ.le
    have hstep : ∀ t, T + 1 ≤ t →
        X (t + 1) ≤ X t
          / (1 + fall W lbar m0 M cT e
              * (z' (at' t) 0 - z (at' t) 0)) := by
      intro t ht
      have htT : T ≤ t := by omega
      have ha : 0 < a i (at' t) := by
        rw [(two_person_out_holds_all h.one h2 hij
          (hout t htT)).1]
        exact G.m0_pos.trans_le (h.one.band _).1
      have ha' : 0 < a' i (at' t) := by
        rw [(two_person_out_holds_all h.two h2 hij
          (hout' t htT)).1]
        exact G.m0_pos.trans_le (h.two.band _).1
      have he := holder_return_eq G.base G.ok h.one.votes hk ha
      have he' := holder_return_eq G.base G.ok h.two.votes hk ha'
      have hkN : kN (W.full c) plain z (at' (t + 1))
          = z (at' t) 0 := by
        rw [← CompleteLoopLongShare.at_succ]
        exact CoreForgetsStart.kN_ich W c z (at' t) ()
      have hkN' : kN (W.full c) plain z' (at' (t + 1))
          = z' (at' t) 0 := by
        rw [← CompleteLoopLongShare.at_succ]
        exact CoreForgetsStart.kN_ich W c z' (at' t) ()
      have hK : kN (W.full c) plain z (at' (t + 1))
          ≤ kN (W.full c) plain z' (at' (t + 1)) := by
        rw [hkN, hkN']
        exact hzord t htT
      have hfactor := h.ret_falls G hK
      rw [hkN, hkN'] at hfactor
      have hβi : 0 < W.P.β i := G.base.reg.β_pos i
      have hrpos : 0 < W.r c z (at' (t + 1)) := by
        have h1 : 0 < W.P.β i * W.r c z (at' (t + 1)) := by
          rw [he]
          exact Real.rpow_pos_of_pos
            (div_pos (hci _) (hci _)) _
        exact pos_of_mul_pos_right h1 hβi.le
      have hgap0 : 0 ≤ z' (at' t) 0 - z (at' t) 0 :=
        sub_nonneg.2 (hzord t htT)
      have hfe : 0 < 1 + fall W lbar m0 M cT e
          * (z' (at' t) 0 - z (at' t) 0) := by
        have h1 : 0 ≤ fall W lbar m0 M cT e
            * (z' (at' t) 0 - z (at' t) 0) := mul_nonneg hf.le hgap0
        linarith
      have e1 : eatN W c z' a' i (at' (t + 1)) ^ W.σ i
          = W.P.β i * W.r c z' (at' (t + 1))
            * eatN W c z' a' i (at' t) ^ W.σ i := by
        rw [Real.div_rpow (hci' _).le (hci' _).le,
          eq_div_iff (Real.rpow_pos_of_pos (hci' _) _).ne'] at he'
        linarith
      have e0 : eatN W c z a i (at' (t + 1)) ^ W.σ i
          = W.P.β i * W.r c z (at' (t + 1))
            * eatN W c z a i (at' t) ^ W.σ i := by
        rw [Real.div_rpow (hci _).le (hci _).le,
          eq_div_iff (Real.rpow_pos_of_pos (hci _) _).ne'] at he
        linarith
      rw [hX]
      show eatN W c z' a' i (at' (t + 1)) ^ W.σ i
          / eatN W c z a i (at' (t + 1)) ^ W.σ i
        ≤ (eatN W c z' a' i (at' t) ^ W.σ i
            / eatN W c z a i (at' t) ^ W.σ i)
          / (1 + fall W lbar m0 M cT e
              * (z' (at' t) 0 - z (at' t) 0))
      rw [e1, e0, div_div, div_le_div_iff₀
        (mul_pos (mul_pos hβi hrpos)
          (Real.rpow_pos_of_pos (hci _) _))
        (mul_pos (Real.rpow_pos_of_pos (hci _) _) hfe)]
      have h1 := mul_le_mul_of_nonneg_left hfactor
        (mul_nonneg hβi.le (mul_nonneg
          (Real.rpow_nonneg (hci' (at' t)).le (W.σ i))
          (Real.rpow_nonneg (hci (at' t)).le (W.σ i))))
      nlinarith
    -- the eating ratio falls by at least `fall` times the gap
    have hfall_gap : ∀ t, T + 1 ≤ t →
        fall W lbar m0 M cT e * (z' (at' t) 0 - z (at' t) 0)
          ≤ X t - X (t + 1) := by
      intro t ht
      have hgap0 : 0 ≤ z' (at' t) 0 - z (at' t) 0 :=
        sub_nonneg.2 (hzord t (by omega))
      have hfe : 0 < 1 + fall W lbar m0 M cT e
          * (z' (at' t) 0 - z (at' t) 0) := by
        have h1 : 0 ≤ fall W lbar m0 M cT e
            * (z' (at' t) 0 - z (at' t) 0) := mul_nonneg hf.le hgap0
        linarith
      have hmul : X (t + 1)
            * (1 + fall W lbar m0 M cT e
                * (z' (at' t) 0 - z (at' t) 0))
          ≤ X t := (le_div_iff₀ hfe).1 (hstep t ht)
      have hexp : X (t + 1)
            * (1 + fall W lbar m0 M cT e
                * (z' (at' t) 0 - z (at' t) 0))
          = X (t + 1) + X (t + 1)
            * (fall W lbar m0 M cT e
                * (z' (at' t) 0 - z (at' t) 0)) := by ring
      rw [hexp] at hmul
      have hX1 : 1 ≤ X (t + 1) := hXge (t + 1) (by omega)
      have h2 : fall W lbar m0 M cT e * (z' (at' t) 0 - z (at' t) 0)
          ≤ X (t + 1)
            * (fall W lbar m0 M cT e
                * (z' (at' t) 0 - z (at' t) 0)) :=
        le_mul_of_one_le_left (mul_nonneg hf.le hgap0) hX1
      linarith
    -- the falls telescope, so the gaps from `T + 1` on add up
    have hsum : ∀ n,
        ∑ s ∈ Finset.range n,
            fall W lbar m0 M cT e
              * (z' (at' (T + 1 + s)) 0 - z (at' (T + 1 + s)) 0)
          ≤ X (T + 1) - X (T + 1 + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have h1 := hfall_gap (T + 1 + n) (by omega)
        have hd : T + 1 + n + 1 = T + 1 + (n + 1) := by omega
        rw [hd] at h1
        linarith
    have hXpos : ∀ t, 0 < X t := by
      intro t
      rw [hX]
      exact div_pos (Real.rpow_pos_of_pos (hci' _) _)
        (Real.rpow_pos_of_pos (hci _) _)
    have hsummable_shift :
        Summable (fun s =>
          z' (at' (T + 1 + s)) 0 - z (at' (T + 1 + s)) 0) := by
      refine summable_of_sum_range_le
        (c := X (T + 1) / fall W lbar m0 M cT e)
        (fun s => sub_nonneg.2 (hzord _ (by omega))) (fun n => ?_)
      have h1 : ∑ s ∈ Finset.range n,
            (z' (at' (T + 1 + s)) 0 - z (at' (T + 1 + s)) 0)
          = (∑ s ∈ Finset.range n,
              fall W lbar m0 M cT e
                * (z' (at' (T + 1 + s)) 0 - z (at' (T + 1 + s)) 0))
            / fall W lbar m0 M cT e := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun s _ => by
          rw [mul_div_cancel_left₀ _ hf.ne'])
      rw [h1]
      refine (div_le_div_iff_of_pos_right hf).2 ?_
      have h2 := hsum n
      have h3 : 0 < X (T + 1 + n) := hXpos _
      linarith
    have hshift : (fun s =>
          z' (at' (T + (s + 1))) 0 - z (at' (T + (s + 1))) 0)
        = fun s =>
          z' (at' (T + 1 + s)) 0 - z (at' (T + 1 + s)) 0 :=
      funext (fun s => by rw [show T + (s + 1) = T + 1 + s from by omega])
    exact (summable_nat_add_iff 1).1
      ((congrArg Summable hshift).mpr hsummable_shift)
  have hsummable :
      Summable (fun t => |z (at' (T + t)) 0 - z' (at' (T + t)) 0|) := by
    rcases le_total (z (at' T) 0) (z' (at' T) 0) with hcap | hcap
    · obtain ⟨hzord, -, -⟩ :=
        tail_ordered G hk h2 hβ hℓi h hout hout' hcap
      have heq : (fun t => |z (at' (T + t)) 0 - z' (at' (T + t)) 0|)
          = fun t => z' (at' (T + t)) 0 - z (at' (T + t)) 0 :=
        funext (fun t => by
          rw [abs_of_nonpos (by
            have h1 := hzord (T + t) (by omega)
            linarith)]
          ring)
      rw [heq]
      exact key h hout hout' hcap
    · obtain ⟨hzord, -, -⟩ :=
        tail_ordered G hk h2 hβ hℓi h.swap hout' hout hcap
      have heq : (fun t => |z (at' (T + t)) 0 - z' (at' (T + t)) 0|)
          = fun t => z (at' (T + t)) 0 - z' (at' (T + t)) 0 :=
        funext (fun t => abs_of_nonneg (by
          have h1 := hzord (T + t) (by omega)
          linarith))
      rw [heq]
      exact key h.swap hout' hout hcap
  exact ⟨hsummable, hsummable.tendsto_atTop_zero⟩

/-- **Summable does not upgrade to exactly meeting (NEGATIVE, for
that upgrade).** A gap of `(1 / 2) ^ t` is positive at every date,
summable, and never zero. So `tail_gap_summable` alone does not
give finite capital agreement: exact agreement still needs the
meeting itself, or more than the eating-ratio step, as in
`gap_close_not_exact_NEGATIVE`. These are numbers, not an outcome
of the core, and no two outcomes are claimed from them. -/
theorem summable_gap_not_exact_NEGATIVE :
    ∃ g : ℕ → ℝ, (∀ t, 0 < g t) ∧ Summable g ∧ ∀ t, g t ≠ 0 :=
  ⟨fun t => (1 / 2) ^ t, fun t => pow_pos (by norm_num) t,
    summable_geometric_of_lt_one (by norm_num) (by norm_num),
    fun t => (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) t).ne'⟩

/-- **The gap between two outcomes, from the first date, with no
staying out asked (PROVED).** Read the two outcomes in aggregate:
capital coming in, capital carried out, what everybody eats added
up, and the return beside the part wear leaves. That is a `Gap` of
`CoreOneWhenUnlike.one_path` at every date, in whichever shape the
less patient takes, comeback included. The `more` field is the two
budgets added up: what everybody eats plus the capital carried out
is the return times the capital coming in plus the wage, the claims
coming in adding up to capital by `CoreReads.ain_sum`, the parts of
the wage adding up to the wage by `VInf.Plain.y` and `G.base.ℓ_sum`,
and the claims carried out adding up to capital by clearing. Then
`Pair.more_made` pays for the return part and the wage part when
capital coming in is ordered, the same split and the same path of
compute being what those are paid by. The `less` field is
`Pair.ret_falls` at the same ordered capital. Every quantity in the `Gap` is the outcome's own, return and
wage already net of the levy, whose part is NOWHERE as in
`ret_ge_band`, and the only
ordering asked is capital coming in at that date. What this does
not give is a `Side`: aggregate eating, over all households in
the general household set, has no one patience and no
one curvature, and `aggregate_euler_NEGATIVE` below shows the
households' own margin equations do not add up to one. In the tail
that missing side is the sole saver's (`tail_side`), which is why
the tail bridge needs the staying out and this gap does not. -/
theorem global_gap [W.Plain] (G : Givens W lbar k m0 M cT e)
    (h : Pair W c z a z' a' m0 M cT) :
    Gap (S := Unit) (fall W lbar m0 M cT e) (1 - W.P.δ)
      (fun n => kN (W.full c) plain z (at' n.1))
      (fun n => z (at' n.1) 0)
      (fun n => ∑ m, eatN W c z a m (at' n.1))
      (fun n => W.r c z (at' n.1) - (1 - W.P.δ))
      (fun n => kN (W.full c) plain z' (at' n.1))
      (fun n => z' (at' n.1) 0)
      (fun n => ∑ m, eatN W c z' a' m (at' n.1))
      (fun n => W.r c z' (at' n.1) - (1 - W.P.δ)) := by
  have hsum : ∀ (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ),
      Out W c z a m0 M cT → ∀ n : IHist Unit,
      (∑ m, eatN W c z a m n) + z n 0
        = W.r c z n * kN (W.full c) plain z n
          + wgN (W.full c) plain z n := by
    intro z a ho n
    have he : ∀ m, eatN W c z a m n
        = W.r c z n * ain (W.house c) m (a m) n
          + W.ℓ m * wgN (W.full c) plain z n - a m n := by
      intro m
      show W.r c z n * ain (W.house c) m (a m) n + W.y c z m n
          - a m n = _
      rw [VInf.Plain.y]
    rw [sum_congr rfl fun m _ => he m, sum_sub_distrib,
      sum_add_distrib, ← mul_sum, ← sum_mul, G.base.ℓ_sum, one_mul,
      CoreReads.ain_sum G.base ho.votes.clear n, ← ho.votes.clear n]
    ring
  obtain ⟨-, -, hf⟩ := G.top_ret
  refine ⟨fun n hA => ?_, fun n hA => ?_⟩
  · obtain ⟨k1, k2⟩ := h.more_made G hA
    have e1 := hsum z a h.one (at' n.1)
    have e2 := hsum z' a' h.two (at' n.1)
    show z (at' n.1) 0 + (∑ m, eatN W c z a m (at' n.1))
        + (1 - W.P.δ)
          * (kN (W.full c) plain z' (at' n.1)
            - kN (W.full c) plain z (at' n.1))
      ≤ z' (at' n.1) 0 + (∑ m, eatN W c z' a' m (at' n.1))
    linarith
  · have k1 := h.ret_falls G hA
    have hd0 : 0 < 1 - W.P.δ := by linarith [G.base.δ_lt_one]
    have k2 := mul_nonneg (mul_nonneg hf.le (sub_nonneg.2 hA)) hd0.le
    constructor
    · show (1 + fall W lbar m0 M cT e
            * (kN (W.full c) plain z' (at' n.1)
              - kN (W.full c) plain z (at' n.1)))
          * (W.r c z' (at' n.1) - (1 - W.P.δ))
        ≤ W.r c z (at' n.1) - (1 - W.P.δ)
      linarith
    · show (1 + fall W lbar m0 M cT e
            * (kN (W.full c) plain z' (at' n.1)
              - kN (W.full c) plain z (at' n.1)))
          * ((W.r c z' (at' n.1) - (1 - W.P.δ)) + (1 - W.P.δ))
        ≤ (W.r c z (at' n.1) - (1 - W.P.δ)) + (1 - W.P.δ)
      simp only [sub_add_cancel]
      exact k1

/-- **One outcome from the first date, at the price of one
aggregate side (PARTIAL).** Two outcomes in one band, same split,
same path of compute, no shape asked of the less patient. If what
everybody eats added up, in each outcome, is one side of
`CoreOneWhenUnlike.one_path` with one patience, one curvature, one
floor and one top, price one and financing never shut, then capital
coming in, capital carried out and aggregate eating agree at every
date. The gap is not assumed: it is `global_gap`, read both ways.
The common root is not assumed either: capital coming into the
first date is the start's capital in both outcomes
(`CoreReads.kN_root`), which is the one start `one_path` needs, and
it is free here where the tail had to assume capital agreement at
the date the staying out starts. The backward step is the one
inside `one_path`: `worth_le` compares the worth of one more claim
backwards from the eating order, and `next_le` turns a crossed
carrying-out into a crossed worth at the next date against that
comparison, so ordered capital coming in stays ordered carried
out, and from a common root both orders give equality date by
date. Exactly one hypothesis is doing the work that the economy
has not paid for: the aggregate `Side`, above all its margin
equation with one patience and one curvature for eating that is
all households' eating added up, over the general household
set. By
`aggregate_euler_NEGATIVE` that equation does not follow from the
households' own margin equations, so this is PARTIAL, not
uniqueness. The other fields of that side are not the obstacle in
the same way: claims coming in next date are capital carried out
here by `CoreForgetsStart.kN_ich`, the price is one and the shut
fields are empty with financing open, and the return beside wear
is positive by `Givens.pay_pos`; a uniform floor and top for
aggregate eating and the aggregate margin equation are what is
missing. Agreement of each household's own claims and eating is
also not claimed: aggregate agreement does not split itself. -/
theorem global_one_outcome_of_side [W.Plain]
    (G : Givens W lbar k m0 M cT e)
    (h : Pair W c z a z' a' m0 M cT)
    {σ β fl top : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hfl : 0 < fl)
    (hside : Side (S := Unit) σ β fl top (1 - W.P.δ) 0
      (fun _ => 0) (fun _ => False) (fun _ => 1)
      (fun n => kN (W.full c) plain z (at' n.1))
      (fun n => z (at' n.1) 0)
      (fun n => ∑ m, eatN W c z a m (at' n.1))
      (fun _ => 1)
      (fun n => W.r c z (at' n.1) - (1 - W.P.δ)))
    (hside' : Side (S := Unit) σ β fl top (1 - W.P.δ) 0
      (fun _ => 0) (fun _ => False) (fun _ => 1)
      (fun n => kN (W.full c) plain z' (at' n.1))
      (fun n => z' (at' n.1) 0)
      (fun n => ∑ m, eatN W c z' a' m (at' n.1))
      (fun _ => 1)
      (fun n => W.r c z' (at' n.1) - (1 - W.P.δ))) :
    ∀ t, kN (W.full c) plain z (at' t)
        = kN (W.full c) plain z' (at' t)
      ∧ z (at' t) 0 = z' (at' t) 0
      ∧ (∑ m, eatN W c z a m (at' t))
        = ∑ m, eatN W c z' a' m (at' t) := by
  obtain ⟨-, -, hf⟩ := G.top_ret
  have key := one_path (row := fun _ => 0) (shut := fun _ => False)
    (p := fun _ => 1)
    hσ hβ (by linarith [G.base.δ_lt_one])
    (by linarith [G.base.δ_pos]) hf hfl (fun _ => le_rfl)
    (fun _ _ hs => hs.elim) (fun _ => one_pos)
    hside hside' (global_gap G h) (global_gap G h.swap)
    (fun n hn => by
      have hn0 : n.1 = 0 := by
        by_contra hne
        have hpar : ipar n = some (at' (n.1 - 1)) := by
          conv_lhs => rw [CompleteLoopLongShare.at_eq n,
            show n.1 = (n.1 - 1) + 1 by omega,
            ← CompleteLoopLongShare.at_succ]
          exact ipar_ich _ _
        rw [hn] at hpar
        cases hpar
      show kN (W.full c) plain z (at' n.1)
        = kN (W.full c) plain z' (at' n.1)
      rw [hn0, CoreReads.kN_root (n := at' 0) rfl,
        CoreReads.kN_root (n := at' 0) rfl])
  intro t
  exact key (at' t)

/-- **Two margin equations do not add up to one (NEGATIVE, for the
aggregate side).** One curvature `2`, one return `9 / 8`. The more
patient, patience `8 / 9`, eats `3` at every date and meets its
margin equation. The less patient, patience `2 / 9`, eats `4`,
then `2`, then `1`, halving, and meets its margin equation at
every date. What they eat added up is `7`, then `5`, then `4`, and
there is no patience and no positive curvature at which that added
up eating meets one margin equation at that return at every date:
the first two dates would force `(25 : ℝ) ^ (-σ) = 28 ^ (-σ)` for
that curvature, against the return being the same at both. So the
aggregate `Side` in `global_one_outcome_of_side` is not a
consequence of the households' own margin equations, however the
patience and curvature are chosen; a global bridge must use more
than those equations, as the tail bridge uses sole holding to give
the side to one household. These are paths meeting the equations,
not an outcome of the core, and no two outcomes are claimed from
them. -/
theorem aggregate_euler_NEGATIVE :
    ∃ β₁ β₂ σ r : ℝ, ∃ c₁ c₂ : ℕ → ℝ,
      0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ β₂ < β₁ ∧ 1 < σ
      ∧ 0 < r
      ∧ (∀ t, 0 < c₁ t) ∧ (∀ t, 0 < c₂ t)
      ∧ (∀ t, c₁ t ^ (-σ) = β₁ * r * c₁ (t + 1) ^ (-σ))
      ∧ (∀ t, c₂ t ^ (-σ) = β₂ * r * c₂ (t + 1) ^ (-σ))
      ∧ ¬ ∃ β σ' : ℝ, 0 < β ∧ 0 < σ'
          ∧ ∀ t, (c₁ t + c₂ t) ^ (-σ')
            = β * r * (c₁ (t + 1) + c₂ (t + 1)) ^ (-σ') := by
  have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) :=
    fun x hx => by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
  refine ⟨8 / 9, 2 / 9, 2, 9 / 8, fun _ => 3,
    fun t => 4 * (1 / 2) ^ t,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun t => by norm_num,
    fun t => mul_pos (by norm_num) (pow_pos (by norm_num) t),
    fun t => by rw [he 3 (by norm_num)]; norm_num,
    fun t => ?_, ?_⟩
  · have hpos : (0 : ℝ) < 4 * (1 / 2) ^ t :=
      mul_pos (by norm_num) (pow_pos (by norm_num) t)
    have hpos' : (0 : ℝ) < 4 * (1 / 2) ^ (t + 1) :=
      mul_pos (by norm_num) (pow_pos (by norm_num) _)
    rw [he _ hpos, he _ hpos', pow_succ]
    field_simp
    ring
  · rintro ⟨β, σ', hβ, hσ', hag⟩
    have h0 := hag 0
    have h1 := hag 1
    norm_num at h0 h1
    -- h0 : 7 ^ (-σ') = β * (9/8) * 5 ^ (-σ')
    -- h1 : 5 ^ (-σ') = β * (9/8) * 4 ^ (-σ')
    have key : (25 : ℝ) ^ (-σ') = 28 ^ (-σ') := by
      have e1 : ((5 : ℝ) ^ (-σ')) ^ 2
          = (7 : ℝ) ^ (-σ') * (4 : ℝ) ^ (-σ') := by
        rw [h0, h1]
        field_simp
      have e2 : ((5 : ℝ) ^ (-σ')) ^ 2 = (25 : ℝ) ^ (-σ') := by
        rw [← Real.rpow_natCast ((5 : ℝ) ^ (-σ')) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
        rw [show (-σ') * ((2 : ℕ) : ℝ) = (-σ') * 2 by norm_num,
          mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
          show (5 : ℝ) ^ (2 : ℝ) = 25 by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]; norm_num]
      have e3 : (7 : ℝ) ^ (-σ') * (4 : ℝ) ^ (-σ')
          = (28 : ℝ) ^ (-σ') := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      rw [← e2, e1, e3]
    have hlt : (28 : ℝ) ^ (-σ') < 25 ^ (-σ') :=
      Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num)
        (by linarith)
    rw [key] at hlt
    exact lt_irrefl _ hlt

/-- **The aggregate margin inequality holds in each direction, at
opposite patiences, and at no patience in both (direction test,
PROVED on the paths of `aggregate_euler_NEGATIVE`).** Same paths:
curvature `2`, return `9 / 8`, the more patient, patience `8 / 9`,
eats `3` at every date, the less patient, patience `2 / 9`, eats
`4`, then `2`, then `1`, halving, each meeting its own margin
equation. What they eat added up is `7`, then `5`, then `4`,
tending to `3`. Read as one side at the common curvature, the
aggregate eating meets `euler_ge`, next dates' worth at most this
date's, at the less patient's patience `2 / 9`, and meets
`euler_le`, this date's worth at most the next dates', at the more
patient's patience `8 / 9`. Neither direction is an accident of
those two numbers: `euler_ge` at every date forces the patience to
be at most `200 / 441`, the threshold the first date sets, and
`euler_le` at every date forces it to be at least `8 / 9`, the
threshold the tail sets as aggregate eating tends to `3`. The two
ranges do not meet, which is the direction form of
`aggregate_euler_NEGATIVE`: no one patience makes aggregate eating
one side, because the two weakenings of its margin equation live
at opposite ends. What this does not give is an aggregate
`SideGe` in an outcome: at the less patient's patience the
inequality is not refuted by these paths, and whether it holds
for aggregate eating in an outcome, where the return moves with
capital and the curvatures may differ, is OPEN. These are paths
meeting the equations, not an outcome of the core, and no two
outcomes are claimed from them. PAID: nothing; the paths are
assumed. CANCELS: nothing. NOWHERE: the return, the pay and the
link from capital to either, as in `aggregate_euler_NEGATIVE`. -/
theorem aggregate_euler_direction :
    ∃ β₁ β₂ σ r : ℝ, ∃ c₁ c₂ : ℕ → ℝ,
      0 < β₂ ∧ β₂ < β₁ ∧ β₁ < 1 ∧ 1 < σ ∧ 0 < r
      ∧ (∀ t, 0 < c₁ t) ∧ (∀ t, 0 < c₂ t)
      ∧ (∀ t, c₁ t ^ (-σ) = β₁ * r * c₁ (t + 1) ^ (-σ))
      ∧ (∀ t, c₂ t ^ (-σ) = β₂ * r * c₂ (t + 1) ^ (-σ))
      ∧ (∀ t, β₂ * r * (c₁ (t + 1) + c₂ (t + 1)) ^ (-σ)
          ≤ (c₁ t + c₂ t) ^ (-σ))
      ∧ (∀ t, (c₁ t + c₂ t) ^ (-σ)
          ≤ β₁ * r * (c₁ (t + 1) + c₂ (t + 1)) ^ (-σ))
      ∧ (∀ β : ℝ, (∀ t, β * r * (c₁ (t + 1) + c₂ (t + 1)) ^ (-σ)
            ≤ (c₁ t + c₂ t) ^ (-σ)) → β ≤ 200 / 441)
      ∧ (∀ β : ℝ, (∀ t, (c₁ t + c₂ t) ^ (-σ)
            ≤ β * r * (c₁ (t + 1) + c₂ (t + 1)) ^ (-σ))
          → 8 / 9 ≤ β) := by
  have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) :=
    fun x hx => by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
  refine ⟨8 / 9, 2 / 9, 2, 9 / 8, fun _ => 3,
    fun t => 4 * (1 / 2) ^ t,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun t => by norm_num,
    fun t => mul_pos (by norm_num) (pow_pos (by norm_num) t),
    fun t => by rw [he 3 (by norm_num)]; norm_num,
    fun t => ?_, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · have hpos : (0 : ℝ) < 4 * (1 / 2) ^ t :=
      mul_pos (by norm_num) (pow_pos (by norm_num) t)
    have hpos' : (0 : ℝ) < 4 * (1 / 2) ^ (t + 1) :=
      mul_pos (by norm_num) (pow_pos (by norm_num) _)
    rw [he _ hpos, he _ hpos', pow_succ]
    field_simp
    ring
  · -- euler_ge at the less patient's patience
    have hx : (0 : ℝ) < (1 / 2) ^ t := pow_pos (by norm_num) t
    have hsucc : (1 / 2 : ℝ) ^ (t + 1) = (1 / 2) ^ t / 2 := by
      rw [pow_succ]; ring
    show (2 / 9 : ℝ) * (9 / 8) * (3 + 4 * (1 / 2 : ℝ) ^ (t + 1))
        ^ (-(2 : ℝ)) ≤ (3 + 4 * (1 / 2 : ℝ) ^ t) ^ (-(2 : ℝ))
    rw [he _ (by positivity), he _ (by positivity), hsucc]
    have hle : (3 + 4 * (1 / 2 : ℝ) ^ t) * (3 + 4 * (1 / 2 : ℝ) ^ t)
        ≤ 4 * ((3 + 4 * ((1 / 2 : ℝ) ^ t / 2))
          * (3 + 4 * ((1 / 2 : ℝ) ^ t / 2))) := by
      nlinarith [hx]
    have hone := one_div_le_one_div_of_le
      (show (0 : ℝ) < (3 + 4 * (1 / 2 : ℝ) ^ t)
        * (3 + 4 * (1 / 2 : ℝ) ^ t) by positivity) hle
    have hne : (3 + 4 * ((1 / 2 : ℝ) ^ t / 2))
        * (3 + 4 * ((1 / 2 : ℝ) ^ t / 2)) ≠ 0 := by positivity
    convert hone using 1
    field_simp
    ring
  · -- euler_le at the more patient's patience
    have hx : (0 : ℝ) < (1 / 2) ^ t := pow_pos (by norm_num) t
    have hsucc : (1 / 2 : ℝ) ^ (t + 1) = (1 / 2) ^ t / 2 := by
      rw [pow_succ]; ring
    show (3 + 4 * (1 / 2 : ℝ) ^ t) ^ (-(2 : ℝ))
        ≤ (8 / 9 : ℝ) * (9 / 8) * (3 + 4 * (1 / 2 : ℝ) ^ (t + 1))
          ^ (-(2 : ℝ))
    rw [he _ (by positivity), he _ (by positivity), hsucc]
    have hle : (3 + 4 * ((1 / 2 : ℝ) ^ t / 2))
          * (3 + 4 * ((1 / 2 : ℝ) ^ t / 2))
        ≤ (3 + 4 * (1 / 2 : ℝ) ^ t) * (3 + 4 * (1 / 2 : ℝ) ^ t) := by
      nlinarith [hx]
    have hone := one_div_le_one_div_of_le
      (show (0 : ℝ) < (3 + 4 * ((1 / 2 : ℝ) ^ t / 2))
        * (3 + 4 * ((1 / 2 : ℝ) ^ t / 2)) by positivity) hle
    convert hone using 1
    field_simp
  · -- the first date caps any patience meeting euler_ge throughout
    intro β hβ
    have h0 := hβ 0
    have e7 := he 7 (by norm_num)
    have e5 := he 5 (by norm_num)
    norm_num [e7, e5] at h0
    linarith
  · -- the tail floors any patience meeting euler_le throughout
    intro β hβ
    have hsq : ∀ t, (3 + 4 * (1 / 2 : ℝ) ^ (t + 1)) ^ 2
        ≤ β * (9 / 8) * (3 + 4 * (1 / 2 : ℝ) ^ t) ^ 2 := by
      intro t
      have ht := hβ t
      rw [he _ (by positivity), he _ (by positivity)] at ht
      have hCC : (0 : ℝ) < (3 + 4 * (1 / 2 : ℝ) ^ t)
          * (3 + 4 * (1 / 2 : ℝ) ^ t) := by positivity
      have hC'C' : (0 : ℝ) < (3 + 4 * (1 / 2 : ℝ) ^ (t + 1))
          * (3 + 4 * (1 / 2 : ℝ) ^ (t + 1)) := by positivity
      rw [div_le_iff₀ hCC] at ht
      have hmul := mul_le_mul_of_nonneg_right ht hC'C'.le
      have heq : β * (9 / 8)
            * (1 / ((3 + 4 * (1 / 2 : ℝ) ^ (t + 1))
              * (3 + 4 * (1 / 2 : ℝ) ^ (t + 1))))
            * ((3 + 4 * (1 / 2 : ℝ) ^ t) * (3 + 4 * (1 / 2 : ℝ) ^ t))
            * ((3 + 4 * (1 / 2 : ℝ) ^ (t + 1))
              * (3 + 4 * (1 / 2 : ℝ) ^ (t + 1)))
          = β * (9 / 8)
            * ((3 + 4 * (1 / 2 : ℝ) ^ t) * (3 + 4 * (1 / 2 : ℝ) ^ t)) := by
        field_simp
      rw [heq] at hmul
      nlinarith [hmul]
    have hlimC : Tendsto (fun t => 3 + 4 * (1 / 2 : ℝ) ^ t)
        atTop (𝓝 3) := by
      have h0 : Tendsto (fun t => (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num)
      have h1 := (tendsto_const_nhds (x := (3 : ℝ))).add
        (h0.const_mul 4)
      simpa using h1
    have hlim' : Tendsto
        (fun t => (3 + 4 * (1 / 2 : ℝ) ^ (t + 1)) ^ 2)
        atTop (𝓝 (3 ^ 2)) :=
      (hlimC.comp (tendsto_add_atTop_nat 1)).pow 2
    have hlimR : Tendsto
        (fun t => β * (9 / 8) * (3 + 4 * (1 / 2 : ℝ) ^ t) ^ 2)
        atTop (𝓝 (β * (9 / 8) * 3 ^ 2)) :=
      tendsto_const_nhds.mul (hlimC.pow 2)
    have hle := le_of_tendsto_of_tendsto' hlim' hlimR hsq
    norm_num at hle
    linarith

/-- **Band capital, clearing, both budgets and both margins do not
make aggregate eating one side at the common curvature (NEGATIVE,
for that aggregate side).** The paths of
`band_capital_comeback_NEGATIVE`, at their common curvature `2`:
the more patient, patience `8 / 9`, eats `3` at even dates and `4`
at odd dates and holds `3` always; the less patient, patience
`25 / 32`, eats `4` then `5`, holds `1 / 3` at even dates and
nothing at odd dates; capital the sum, in the band from `3` to
`10 / 3`, clearing at every date, both budgets at every date after
the first, both margin conditions, pay and return positive and
bounded, and the comeback bound met again and again. What they eat
added up is `7` at even dates and `9` at odd dates. One aggregate
margin equation at curvature `2` would force the patience at the
first date, where the return into the next date is `2`, to be
`81 / 98`, and at the second date, where that return is
`81 / 128`, to be `6272 / 6561`. Those are different numbers, so
no patience makes aggregate eating meet one margin equation at
the common curvature, even with capital in the band and every
account above filled in. The curvature is fixed at the households'
common curvature here: at some other curvature the two dates
could be reconciled, and that is not ruled out by this example,
as `aggregate_euler_NEGATIVE` rules it out on its paths at every
curvature but without the band accounts. So the aggregate `Side`
in `global_one_outcome_of_side` is not a consequence of band
capital, clearing, both budgets and both margins at the common
curvature; a global bridge must use the cross-date link from
capital to the return and the pay through production, the same
missing step as in `band_capital_comeback_NEGATIVE`, where the
return moves the wrong way against capital. These are paths
meeting the stated equations, not an outcome of the core, and no
two outcomes are claimed from them. PAID: the accounts stated,
each by its own line. CANCELS: nothing. NOWHERE: production, the
vote, and the link from capital to the return and the pay. -/
theorem band_aggregate_euler_NEGATIVE :
    ∃ ci cj ai aj K r yi yj : ℕ → ℝ, ∃ βi βj : ℝ,
      0 < βj ∧ βj < βi ∧ βi < 1 ∧
      (∀ t, 0 < r t ∧ r t ≤ 2) ∧
      (∀ t, 0 < yi t ∧ yi t ≤ 525 / 128) ∧ (∀ t, yj t = 13 / 3) ∧
      (∀ t, 3 ≤ ci t ∧ ci t ≤ 4) ∧ (∀ t, 4 ≤ cj t ∧ cj t ≤ 5) ∧
      (∀ t, ai t = 3) ∧ (∀ t, 0 ≤ aj t) ∧
      (∀ t, K t = ai t + aj t) ∧ (∀ t, 3 ≤ K t ∧ K t ≤ 10 / 3) ∧
      (∀ t, ci t ^ (-(2 : ℝ))
        = βi * r (t + 1) * ci (t + 1) ^ (-(2 : ℝ))) ∧
      (∀ t, βj * r (t + 1) * cj (t + 1) ^ (-(2 : ℝ))
        ≤ cj t ^ (-(2 : ℝ))) ∧
      (∀ t, 0 < aj t → cj t ^ (-(2 : ℝ))
        = βj * r (t + 1) * cj (t + 1) ^ (-(2 : ℝ))) ∧
      (∀ t, ci (t + 1) = yi (t + 1) + r (t + 1) * ai t - ai (t + 1)) ∧
      (∀ t, cj (t + 1) = yj (t + 1) + r (t + 1) * aj t - aj (t + 1)) ∧
      (∀ t, Even t → K t = 10 / 3 ∧ r (t + 1) = 2) ∧
      (∀ t, ¬ Even t → K t = 3 ∧ r (t + 1) = 81 / 128) ∧
      (∀ T, ∃ t, T ≤ t ∧ aj t = 0 ∧ 0 < aj (t + 1)
        ∧ cj (t + 1) < yj (t + 1)
        ∧ βj * r (t + 1) ≤ (cj (t + 1) / cj t) ^ (2 : ℝ)) ∧
      (∀ β : ℝ, (ci 0 + cj 0) ^ (-(2 : ℝ))
          = β * r 1 * (ci 1 + cj 1) ^ (-(2 : ℝ)) → β = 81 / 98) ∧
      (∀ β : ℝ, (ci 1 + cj 1) ^ (-(2 : ℝ))
          = β * r 2 * (ci 2 + cj 2) ^ (-(2 : ℝ))
        → β = 6272 / 6561) ∧
      ¬ ∃ β : ℝ, ∀ t, (ci t + cj t) ^ (-(2 : ℝ))
          = β * r (t + 1) * (ci (t + 1) + cj (t + 1)) ^ (-(2 : ℝ)) := by
  have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) :=
    fun x hx => by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
  have hodd : ∀ t : ℕ, Even t → ¬ Even (t + 1) := by
    intro t ht
    rw [Nat.even_add_one]
    exact not_not_intro ht
  have heven : ∀ t : ℕ, ¬ Even t → Even (t + 1) := by
    intro t ht
    rw [Nat.even_add_one]
    exact ht
  refine ⟨fun t => if Even t then 3 else 4,
    fun t => if Even t then 4 else 5,
    fun _ => 3,
    fun t => if Even t then 1 / 3 else 0,
    fun t => if Even t then 10 / 3 else 3,
    fun t => if Even t then 81 / 128 else 2,
    fun t => if Even t then 525 / 128 else 1,
    fun _ => 13 / 3,
    8 / 9, 25 / 32,
    by norm_num, by norm_num, by norm_num,
    fun t => by by_cases ht : Even t <;> norm_num [ht],
    fun t => by by_cases ht : Even t <;> norm_num [ht],
    fun _ => rfl,
    fun t => by by_cases ht : Even t <;> simp [ht] <;> norm_num,
    fun t => by by_cases ht : Even t <;> simp [ht] <;> norm_num,
    fun _ => rfl,
    fun t => by by_cases ht : Even t <;> simp [ht],
    fun t => by by_cases ht : Even t <;> norm_num [ht],
    fun t => by by_cases ht : Even t <;> simp [ht] <;> norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : Even t
    · simp only [ht, hodd t ht, ite_true, ite_false]
      rw [he 3 (by norm_num), he 4 (by norm_num)]
      norm_num
    · simp only [ht, heven t ht, ite_true, ite_false]
      rw [he 4 (by norm_num), he 3 (by norm_num)]
      norm_num
  · intro t
    by_cases ht : Even t
    · simp only [ht, hodd t ht, ite_true, ite_false]
      rw [he 4 (by norm_num), he 5 (by norm_num)]
      norm_num
    · simp only [ht, heven t ht, ite_true, ite_false]
      rw [he 5 (by norm_num), he 4 (by norm_num)]
      norm_num
  · intro t ht0
    by_cases ht : Even t
    · simp only [ht, hodd t ht, ite_true, ite_false]
      rw [he 4 (by norm_num), he 5 (by norm_num)]
      norm_num
    · simp only [ht, ite_false] at ht0
      exact absurd ht0 (lt_irrefl 0)
  · intro t
    by_cases ht : Even t
    · simp only [ite_eq_right (hodd t ht)]
      norm_num
    · simp only [ite_eq_left (heven t ht)]
      norm_num
  · intro t
    by_cases ht : Even t
    · simp only [ht, hodd t ht, ite_true, ite_false]
      norm_num
    · simp only [ht, heven t ht, ite_true, ite_false]
      norm_num
  · intro t ht
    simp only [ht, hodd t ht, ite_true, ite_false]
    exact ⟨trivial, trivial⟩
  · intro t ht
    simp only [ht, heven t ht, ite_true, ite_false]
    exact ⟨trivial, trivial⟩
  · intro T
    refine ⟨2 * T + 1, by omega, ?_, ?_, ?_, ?_⟩
    · have ht : ¬ Even (2 * T + 1) := by
        rintro ⟨k, hk⟩
        omega
      simp [ht]
    · have ht : Even (2 * T + 1 + 1) := ⟨T + 1, by ring⟩
      simp [ht]
    · have ht : Even (2 * T + 1 + 1) := ⟨T + 1, by ring⟩
      simp only [ht, ite_true]
      norm_num
    · have ht : ¬ Even (2 * T + 1) := by
        rintro ⟨k, hk⟩
        omega
      have ht1 : Even (2 * T + 1 + 1) := ⟨T + 1, by ring⟩
      simp only [ht, ht1, ite_true, ite_false]
      have hpow : ((4 : ℝ) / 5) ^ (2 : ℝ) = 16 / 25 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        norm_num
      rw [hpow]
      norm_num
  · intro β hβ
    have e7 := he 7 (by norm_num)
    have e9 := he 9 (by norm_num)
    norm_num [e7, e9] at hβ
    linarith
  · intro β hβ
    have e7 := he 7 (by norm_num)
    have e9 := he 9 (by norm_num)
    norm_num [e7, e9] at hβ
    linarith
  · rintro ⟨β, hβ⟩
    have h0 := hβ 0
    have h1 := hβ 1
    have e7 := he 7 (by norm_num)
    have e9 := he 9 (by norm_num)
    norm_num [e7, e9] at h0 h1
    linarith

/-- **One side saved at least rightly at the margin.** The fields of
`Side`, with the margin equation weakened to the inequality every
household satisfies, `euler_ge`: what the next dates are worth at
the margin is at most what this date is worth. This is a hypothesis
shape, not an outcome: nothing here is paid for by an economy.
PAID: nothing. CANCELS: nothing. NOWHERE: every field, until a
caller derives it from an outcome, as `tail_side` derives `Side`
for a sole saver. -/
structure SideGe {S : Type*} [Fintype S] (σ β fl top d : ℝ) (k : ℕ)
    (row : IHist S → ℕ) (shut : IHist S → Prop)
    (p A B C q r : IHist S → ℝ) : Prop where
  next : ∀ n s, A (ich n s) = B n
  eat : ∀ n, fl ≤ C n ∧ C n ≤ top
  price : ∀ n, 1 ≤ q n
  pay : ∀ n, 0 < r n
  euler_ge : ∀ n, β * ∑ s, p (ich n s)
      * (C (ich n s) ^ (-σ) * (r (ich n s) + d * q (ich n s)))
    ≤ p n * (C n ^ (-σ) * q n)
  full : ∀ n, q n ≠ 1 → shut n ∧ B n = d * A n
  keep : ∀ n, shut n → B n ≤ d * A n

/-- **One side saved at most rightly at the margin.** The fields of
`Side`, with the margin equation weakened the other way,
`euler_le`. No household gives this on its own: a holder gives the
equation, which gives both weakenings, and a non-holder gives only
`SideGe`. So this shape is exactly the price the larger side has
to pay in `eat_le_ge_le` below, and
`euler_ge_only_NEGATIVE` shows that price cannot be dropped.
PAID: nothing. CANCELS: nothing. NOWHERE: every field, until a
caller derives it, for a holder from the margin equation. -/
structure SideLe {S : Type*} [Fintype S] (σ β fl top d : ℝ) (k : ℕ)
    (row : IHist S → ℕ) (shut : IHist S → Prop)
    (p A B C q r : IHist S → ℝ) : Prop where
  next : ∀ n s, A (ich n s) = B n
  eat : ∀ n, fl ≤ C n ∧ C n ≤ top
  price : ∀ n, 1 ≤ q n
  pay : ∀ n, 0 < r n
  euler_le : ∀ n, p n * (C n ^ (-σ) * q n)
    ≤ β * ∑ s, p (ich n s)
      * (C (ich n s) ^ (-σ) * (r (ich n s) + d * q (ich n s)))
  full : ∀ n, q n ≠ 1 → shut n ∧ B n = d * A n
  keep : ∀ n, shut n → B n ≤ d * A n

/-- **A side is a `SideGe` (PROVED).** The equation gives the
inequality. Composition, not a new margin claim. -/
theorem sideGe_of_side {S : Type*} [Fintype S] {σ β fl top d : ℝ} {kk : ℕ}
    {row : IHist S → ℕ} {shut : IHist S → Prop}
    {p A B C q r : IHist S → ℝ}
    (h : Side σ β fl top d kk row shut p A B C q r) :
    SideGe σ β fl top d kk row shut p A B C q r :=
  ⟨h.next, h.eat, h.price, h.pay, fun n => (h.euler n).ge,
    h.full, h.keep⟩

/-- **A side is a `SideLe` (PROVED).** The equation gives the
inequality the other way too. Composition, not a new margin
claim: a non-holder does not give this, only a holder, through
the equation, does. -/
theorem sideLe_of_side {S : Type*} [Fintype S] {σ β fl top d : ℝ} {kk : ℕ}
    {row : IHist S → ℕ} {shut : IHist S → Prop}
    {p A B C q r : IHist S → ℝ}
    (h : Side σ β fl top d kk row shut p A B C q r) :
    SideLe σ β fl top d kk row shut p A B C q r :=
  ⟨h.next, h.eat, h.price, h.pay, fun n => (h.euler n).le,
    h.full, h.keep⟩

/-- **Whoever holds more eats more, with the margin equation
weakened asymmetrically (PROVED).** `CoreOneWhenUnlike.eat_le`
with the smaller side's equation weakened to `euler_ge`, the
inequality every household satisfies, and the larger side's
weakened only to `euler_le`, which a holder gives through its
equation. That direction is the sound one: in the one step of
`CoreForgetsStart.order_abs`, some next node keeps the worth
ratio, because the larger side's worth at this date is at most
its next dates' worth (`euler_le`) and the smaller side's next
dates' worth is at most its worth here (`euler_ge`); the rest of
that argument, the gap in claims carried on, the return falling
by `1 + κg * gap`, the floor and the top, is unchanged, and is
read here on the `SideGe`/`SideLe`/`Gap` fields exactly as
`eat_le` reads them on `Side`/`Gap`. Weakening the larger side
to `euler_ge` instead is false: `euler_ge_only_NEGATIVE`, where
the smaller side even meets the equation. So ordering propagates
from a non-holder on the smaller side to a holder on the larger
side, and not the other way round. This theorem is the
eating order only. The worth order under the same (Ge, Le)
weakening is upgraded below, in `worth_le_ge_le`, reusing
this theorem by name. The carried-out order is not: it is
false in this quadrant (`next_le_ge_le_NEGATIVE`, and with
either missing direction alone added back), and true in
the pure opposite (Le, Ge) quadrant (`next_le_le_ge`).
`one_path` is not upgraded by either quadrant alone, since
it needs both orders in both directions. PAID: the `Gap`
fields and both margin inequalities are hypotheses of this
abstract statement, paid by nobody here; a caller in an
outcome must pay them as `tail_gap` and `tail_side` pay
theirs in the sole-saver tail. Outside that tail one
household's `Gap` is unpaid, and aggregate `SideGe` and
`SideLe` at a common curvature and patience have no
receiver in an outcome at all. CANCELS: the patience and
the weights `p` in the one step. NOWHERE: `SideGe`,
`SideLe` and `Gap` themselves, and the aggregate receiver;
no outcome, and no two outcomes, are claimed. -/
theorem eat_le_ge_le {S : Type*} [Fintype S] [Nonempty S]
    {σ β fl top d κg : ℝ} {kk : ℕ}
    {row : IHist S → ℕ} {shut : IHist S → Prop}
    {p A B C q r A' B' C' q' r' : IHist S → ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hd : 0 < d) (hd1 : d ≤ 1)
    (hκ : 0 < κg) (hfl : 0 < fl) (hrow : ∀ n, row n ≤ kk)
    (hrs : ∀ n s, shut (ich n s) → row (ich n s) = row n + 1)
    (hp : ∀ n, 0 < p n)
    (h : SideGe σ β fl top d kk row shut p A B C q r)
    (h' : SideLe σ β fl top d kk row shut p A' B' C' q' r')
    (g : Gap κg d A B C r A' B' C' r')
    {n : IHist S} (hA : A n ≤ A' n) : C n ≤ C' n := by
  -- the fields of the two sides and the gap, in the shape
  -- `CoreForgetsStart.order_abs` reads them, as in `eat_le`
  have hopen : ∀ m, ¬ shut m → q m = 1 ∧ q' m = 1 :=
    fun m hm => ⟨by by_contra h2; exact hm (h.full m h2).1,
      by by_contra h2; exact hm (h'.full m h2).1⟩
  have hT : ∀ m s, A m ≤ A' m → A (ich m s) + (C m - C' m)
      ≤ A' (ich m s) := fun m s hAm => by
    rw [h.next, h'.next]
    have h1 := g.more m hAm
    have h2 := mul_nonneg hd.le (sub_nonneg.2 hAm)
    linarith
  have hb : ∀ m, q m ≠ 1 → A m ≤ A' m → C m ≤ C' m :=
    fun m h1 hAm => by
      obtain ⟨h2, h3⟩ := h.full m h1
      have h4 := g.more m hAm
      have h5 := h'.keep m h2
      have h6 : d * A m ≤ d * A' m :=
        mul_le_mul_of_nonneg_left hAm hd.le
      linarith
  have hb' : ∀ m s, q' m ≠ 1 → A m ≤ A' m →
      A (ich m s) + d * (A' m - A m) ≤ A' (ich m s) :=
    fun m s h1 hAm => by
      obtain ⟨h2, h3⟩ := h'.full m h1
      rw [h.next, h'.next, h3]
      have h4 := h.keep m h2
      have h6 : d * A m ≤ d * A' m :=
        mul_le_mul_of_nonneg_left hAm hd.le
      linarith
  have hg1 : ∀ m, A m ≤ A' m →
      (1 + κg * (A' m - A m)) * r' m ≤ r m :=
    fun m hAm => (g.less m hAm).1
  have hg2 : ∀ m, A m ≤ A' m →
      (1 + κg * (A' m - A m)) * (r' m + d) ≤ r m + d :=
    fun m hAm => (g.less m hAm).2
  by_contra hlt
  push Not at hlt
  have hCp : ∀ m, 0 < C' m := fun m => hfl.trans_le (h'.eat m).1
  have hC : ∀ m, 0 < C m := fun m => hfl.trans_le (h.eat m).1
  have u1 : ∀ m, 0 < C m ^ (-σ) :=
    fun m => Real.rpow_pos_of_pos (hC m) _
  have u2 : ∀ m, 0 < C' m ^ (-σ) :=
    fun m => Real.rpow_pos_of_pos (hCp m) _
  set h0 := C n / C' n with hh0
  have hh1 : 1 < h0 := (one_lt_div (hCp n)).2 hlt
  set Q0 := h0 ^ σ with hQ0
  have hQ1 : 1 < Q0 := Real.one_lt_rpow hh1 hσ
  have ahead : ∀ {m : IHist S} {Q : ℝ}, Q0 ≤ Q →
      Q * C m ^ (-σ) ≤ C' m ^ (-σ) → h0 * C' m ≤ C m :=
    fun {m Q} h1 h2 => by
      by_contra hno
      push Not at hno
      have h3 := Real.rpow_lt_rpow_of_neg (hC m) hno
        (by linarith : -σ < 0)
      rw [Real.mul_rpow (by linarith) (hCp m).le] at h3
      have h4 : Q0 * h0 ^ (-σ) = 1 := by
        rw [hQ0, ← Real.rpow_add (by linarith), add_neg_cancel,
          Real.rpow_zero]
      have h5 := mul_lt_mul_of_pos_left h3 (by linarith : 0 < Q0)
      rw [← mul_assoc, h4, one_mul] at h5
      have h6 := mul_le_mul_of_nonneg_right h1 (u1 m).le
      linarith
  set γ := (h0 - 1) * fl with hγ
  have hγ0 : 0 < γ := mul_pos (by linarith) hfl
  have far : ∀ {m : IHist S}, h0 * C' m ≤ C m → A m ≤ A' m →
      ∀ s, A (ich m s) + γ ≤ A' (ich m s) := fun {m} h1 h2 s => by
    have h3 := hT m s h2
    have h4 := mul_le_mul_of_nonneg_left (h'.eat m).1
      (by linarith : 0 ≤ h0 - 1)
    linarith
  let Good : IHist S → ℝ → Prop := fun m Q => A m ≤ A' m
    ∧ Q * (C m ^ (-σ) * q m) ≤ C' m ^ (-σ) * q' m
    ∧ ∀ s, A (ich m s) + d ^ row m * γ ≤ A' (ich m s)
  have hdpow : ∀ i : ℕ, 0 < d ^ i ∧ d ^ i ≤ 1 :=
    fun i => ⟨pow_pos hd i, pow_le_one₀ hd.le hd1⟩
  set gg := d ^ kk * γ with hgg
  have hg0 : 0 < gg := mul_pos (hdpow kk).1 hγ0
  set G := 1 + κg * gg with hG
  have hG1 : 1 < G := by linarith [mul_pos hκ hg0]
  have start : Good n Q0 := by
    refine ⟨hA, ?_, fun s => ?_⟩
    · have h1 : q n = 1 := by
        by_contra h2; exact absurd (hb n h2 hA) (not_le.2 hlt)
      have h2 : Q0 * C n ^ (-σ) = C' n ^ (-σ) := by
        rw [show C n = h0 * C' n
            from (div_mul_cancel₀ _ (hCp n).ne').symm,
          Real.mul_rpow (by linarith) (hCp n).le, hQ0,
          ← mul_assoc, ← Real.rpow_add (by linarith),
          add_neg_cancel, Real.rpow_zero, one_mul]
      rw [h1, mul_one, h2]
      exact le_mul_of_one_le_right (u2 n).le (h'.price n)
    · have h1 := far (m := n)
        (by rw [hh0, div_mul_cancel₀ _ (hCp n).ne']) hA s
      have h2 := mul_le_mul_of_nonneg_right (hdpow (row n)).2 hγ0.le
      linarith
  have step : ∀ {m : IHist S} {Q : ℝ}, Q0 ≤ Q → Good m Q →
      ∃ s, Good (ich m s) Q
        ∧ (¬ shut (ich m s) → Good (ich m s) (Q * G)) := by
    intro m Q hQ ⟨i1, i2, i3⟩
    have hQp : 0 < Q := by linarith
    -- some next node where the worth of claims is as far apart.
    -- This is the one step where the direction matters: the
    -- larger side's `euler_le` and the smaller side's
    -- `euler_ge` are exactly what the step reads.
    obtain ⟨s, hs⟩ : ∃ s, Q * (C (ich m s) ^ (-σ)
          * (r (ich m s) + d * q (ich m s)))
        ≤ C' (ich m s) ^ (-σ) * (r' (ich m s) + d * q' (ich m s)) := by
      by_contra hno
      push Not at hno
      have h1 := sum_lt_sum_of_nonempty (univ_nonempty (α := S))
        fun s _ => mul_lt_mul_of_pos_left (hno s)
          (mul_pos hβ (hp (ich m s)))
      have e1 : p m * (C' m ^ (-σ) * q' m)
          ≤ ∑ s, β * p (ich m s) * (C' (ich m s) ^ (-σ)
            * (r' (ich m s) + d * q' (ich m s))) := by
        calc p m * (C' m ^ (-σ) * q' m)
            ≤ β * ∑ s, p (ich m s) * (C' (ich m s) ^ (-σ)
              * (r' (ich m s) + d * q' (ich m s))) :=
            h'.euler_le m
          _ = ∑ s, β * p (ich m s) * (C' (ich m s) ^ (-σ)
              * (r' (ich m s) + d * q' (ich m s))) := by
            rw [mul_sum]
            exact sum_congr rfl fun s _ => by ring
      have e2 : (∑ s, β * p (ich m s) * (Q * (C (ich m s) ^ (-σ)
            * (r (ich m s) + d * q (ich m s)))))
          ≤ p m * (Q * (C m ^ (-σ) * q m)) := by
        have hsum : (∑ s, β * p (ich m s) * (Q * (C (ich m s) ^ (-σ)
              * (r (ich m s) + d * q (ich m s)))))
            = Q * (β * ∑ s, p (ich m s) * (C (ich m s) ^ (-σ)
              * (r (ich m s) + d * q (ich m s)))) := by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun s _ => by ring
        calc (∑ s, β * p (ich m s) * (Q * (C (ich m s) ^ (-σ)
              * (r (ich m s) + d * q (ich m s)))))
            = Q * (β * ∑ s, p (ich m s) * (C (ich m s) ^ (-σ)
              * (r (ich m s) + d * q (ich m s)))) := hsum
          _ ≤ Q * (p m * (C m ^ (-σ) * q m)) :=
            mul_le_mul_of_nonneg_left (h.euler_ge m) hQp.le
          _ = p m * (Q * (C m ^ (-σ) * q m)) := by ring
      have hi2 := mul_le_mul_of_nonneg_left i2 (hp m).le
      linarith
    set t := ich m s with ht
    have hgap : gg ≤ A' t - A t := by
      have h1 := i3 s
      have h2 : d ^ kk * γ ≤ d ^ row m * γ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hd.le hd1 (hrow m)) hγ0.le
      linarith
    have hAt : A t ≤ A' t := by linarith
    have hfac : G ≤ 1 + κg * (A' t - A t) := by
      have h1 := mul_le_mul_of_nonneg_left hgap hκ.le
      linarith
    have hx : Q * (C t ^ (-σ) * q t) ≤ C' t ^ (-σ) * q' t := by
      by_contra hno
      push Not at hno
      have h1 : Q * (C t ^ (-σ) * r t) < C' t ^ (-σ) * r' t := by
        have h2 := mul_lt_mul_of_pos_left hno hd
        linarith
      have h2 : r' t ≤ r t := by
        have h3 := hg1 t hAt
        have h4 := mul_nonneg
          (mul_nonneg hκ.le (sub_nonneg.2 hAt)) (h'.pay t).le
        linarith
      have h3 : Q * C t ^ (-σ) < C' t ^ (-σ) := by
        have h4 := mul_le_mul_of_nonneg_left h2
          (mul_pos hQp (u1 t)).le
        exact lt_of_mul_lt_mul_right (by linarith) (h'.pay t).le
      have h5 := ahead hQ h3.le
      have h6 : C' t < C t := by
        have h7 := mul_lt_mul_of_pos_right hh1 (hCp t)
        linarith
      have h7 : q t = 1 := by
        by_contra h8; exact absurd (hb t h8 hAt) (not_le.2 h6)
      rw [h7, mul_one] at hno
      have h8 := le_mul_of_one_le_right (u2 t).le (h'.price t)
      linarith
    have hsep : ∀ s', A (ich t s') + d ^ row t * γ
        ≤ A' (ich t s') := fun s' => by
      by_cases h1 : q' t = 1
      · rw [h1, mul_one] at hx
        have h2 : Q * C t ^ (-σ) ≤ C' t ^ (-σ) :=
          (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_right (u1 t).le (h.price t))
            hQp.le).trans hx
        have h3 := far (ahead hQ h2) hAt s'
        have h4 := mul_le_mul_of_nonneg_right
          (hdpow (row t)).2 hγ0.le
        linarith
      · have h2 : shut t := by
          by_contra h3; exact h1 (hopen t h3).2
        have h3 := hb' t s' h1 hAt
        have h4 := mul_le_mul_of_nonneg_left
          (show d ^ row m * γ ≤ A' t - A t by linarith [i3 s]) hd.le
        have h5 : d ^ row t * γ = d * (d ^ row m * γ) := by
          rw [ht, hrs m s h2, pow_succ]; ring
        linarith
    refine ⟨s, ⟨hAt, hx, hsep⟩, fun hop => ⟨hAt, ?_, hsep⟩⟩
    obtain ⟨o1, o2⟩ := hopen t hop
    rw [o1, o2] at hs ⊢
    simp only [mul_one] at hs ⊢
    have h1 := hg2 t hAt
    have h2 : G * (r' t + d) ≤ r t + d :=
      (mul_le_mul_of_nonneg_right hfac
        (by linarith [h'.pay t])).trans h1
    have h3 := mul_le_mul_of_nonneg_left h2
      (mul_pos hQp (u1 t)).le
    refine le_of_mul_le_mul_right ?_
      (show 0 < r' t + d by linarith [h'.pay t])
    linarith
  have reach : ∀ (i : ℕ) {m : IHist S} {Q : ℝ}, Q0 ≤ Q →
      kk ≤ row m + i → Good m Q →
      ∃ m', ¬ shut m' ∧ Good m' (Q * G) := by
    intro i
    induction i with
    | zero =>
      intro m Q hQ hi hm
      obtain ⟨s, h1, h2⟩ := step hQ hm
      by_cases h3 : shut (ich m s)
      · have h4 := hrs m s h3
        have h5 := hrow (ich m s)
        omega
      · exact ⟨_, h3, h2 h3⟩
    | succ i ih =>
      intro m Q hQ hi hm
      obtain ⟨s, h1, h2⟩ := step hQ hm
      by_cases h3 : shut (ich m s)
      · exact ih hQ (by have h4 := hrs m s h3; omega) h1
      · exact ⟨_, h3, h2 h3⟩
  have key : ∀ t : ℕ, ∃ m, ¬ shut m ∧ Good m (Q0 * G ^ (t + 1)) := by
    intro t
    induction t with
    | zero =>
      obtain ⟨m, h1, h2⟩ := reach kk le_rfl (by omega) start
      exact ⟨m, h1, by rwa [zero_add, pow_one]⟩
    | succ t ih =>
      obtain ⟨m, h1, h2⟩ := ih
      obtain ⟨m', h3, h4⟩ := reach kk
        (le_mul_of_one_le_right (by linarith)
          (one_le_pow₀ hG1.le)) (by omega) h2
      exact ⟨m', h3, by rwa [mul_assoc, ← pow_succ] at h4⟩
  have hlim : Tendsto (fun t : ℕ => Q0 * G ^ (t + 1) * top ^ (-σ))
      atTop atTop :=
    (((tendsto_pow_atTop_atTop_of_one_lt hG1).comp
      (tendsto_add_atTop_nat 1)).const_mul_atTop
      (by linarith : 0 < Q0)).atTop_mul_const
      (Real.rpow_pos_of_pos ((hC n).trans_le (h.eat n).2) _)
  obtain ⟨t, ht⟩ := (hlim.eventually_gt_atTop (fl ^ (-σ))).exists
  obtain ⟨m, h1, -, h2, -⟩ := key t
  obtain ⟨o1, o2⟩ := hopen m h1
  rw [o1, o2, mul_one, mul_one] at h2
  have h3 : top ^ (-σ) ≤ C m ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos (hC m) (h.eat m).2 (by linarith)
  have h4 : C' m ^ (-σ) ≤ fl ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos hfl (h'.eat m).1 (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (by linarith : 0 ≤ Q0)
      (pow_nonneg (by linarith : 0 ≤ G) (t + 1)))
  linarith

/-- **The asymmetric hypotheses are not empty (witness).** One
curvature `1`, patience `1 / 2`, wear leaving `1 / 2`, floor `1`,
top `2`, gap rate `1 / 100`, both sides the same constants:
claims in and out `1`, eating `1`, price `1`, return beside wear
`3 / 2`, meeting the margin equation, so `SideGe` on one side
and `SideLe` on the other, with the `Gap` between them and the
eating order. The two sides are equal, so this witness is
degenerate: it shows the hypotheses are not empty and no
strict order, and neither direction is strict there. Numbers
meeting the hypotheses, not an outcome of the core. PAID:
nothing. CANCELS: nothing. NOWHERE: the constants are
assumed, which is the point of a witness. -/
theorem eat_le_ge_le_witness :
    ∃ A B C q r A' B' C' q' r' : IHist Unit → ℝ,
      SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r
        ∧ SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A B C r A' B' C' r'
        ∧ A (at' 0) ≤ A' (at' 0) ∧ C (at' 0) ≤ C' (at' 0) := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1,
    fun _ => 3 / 2, fun _ => 1, fun _ => 1, fun _ => 1,
    fun _ => 1, fun _ => 3 / 2, ?_, ?_, ?_, by norm_num,
    by norm_num⟩
  · refine ⟨fun _ _ => rfl, fun _ => by norm_num,
      fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_,
      fun _ h1 => by norm_num at h1, fun _ h1 => h1.elim⟩
    norm_num [Real.rpow_neg_one]
  · refine ⟨fun _ _ => rfl, fun _ => by norm_num,
      fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_,
      fun _ h1 => by norm_num at h1, fun _ h1 => h1.elim⟩
    norm_num [Real.rpow_neg_one]
  · exact ⟨fun _ _ => by norm_num,
      fun _ _ => ⟨by norm_num, by norm_num⟩⟩

/-- **The margin inequality on both sides does not propagate the
eating order (NEGATIVE, for that weakening).** At the `Side`/`Gap`
level, with one curvature `1`, patience `1 / 2`, wear leaving
`1 / 2`, floor `1`, top `2` and gap rate `1 / 100`: the smaller
side, claims in and out `1`, eating `2`, return beside wear
`3 / 2`, meets the margin equation itself, so it is a `Side` and
in particular a `SideGe`. The larger side, claims in and out
`10`, eating `1`, return beside wear `1 / 2`, meets `euler_ge`
strictly and does not meet `euler_le`. The `Gap` between them
holds at every node, claims coming in are ordered `1 ≤ 10`, and
eating is not ordered: `2` is not at most `1`. So `eat_le` with
both equations weakened to the inequality every household
satisfies is false, and the failure is on the larger side alone:
that side must pay `euler_le`, as a holder does through its
equation, which is exactly the asymmetry of `eat_le_ge_le`. A
non-holder on the larger side therefore does not propagate the
order, and no ordering claim through a comeback, where the
larger side may not hold, follows from these fields alone.
These are constant paths meeting the stated fields, not an
outcome of the core, and no two outcomes are claimed from them.
PAID: nothing; the `Gap` fields are met by the constants, not
paid by production, a split or a compute path. CANCELS:
nothing. NOWHERE: the returns, the eating and the claims are
assumed constants; that absence is what the example isolates. -/
theorem euler_ge_only_NEGATIVE :
    ∃ A B C q r A' B' C' q' r' : IHist Unit → ℝ,
      Side (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r
        ∧ SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A B C r A' B' C' r'
        ∧ A (at' 0) ≤ A' (at' 0) ∧ ¬ C (at' 0) ≤ C' (at' 0)
        ∧ ¬ SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1)
          A' B' C' q' r' := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 2, fun _ => 1,
    fun _ => 3 / 2, fun _ => 10, fun _ => 10, fun _ => 1,
    fun _ => 1, fun _ => 1 / 2, ?_, ?_, ?_, by norm_num,
    by norm_num, ?_⟩
  · refine ⟨fun _ _ => rfl, fun _ => by norm_num,
      fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_,
      fun _ h1 => by norm_num at h1, fun _ h1 => h1.elim⟩
    norm_num [Real.rpow_neg_one]
  · refine ⟨fun _ _ => rfl, fun _ => by norm_num,
      fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_,
      fun _ h1 => by norm_num at h1, fun _ h1 => h1.elim⟩
    norm_num [Real.rpow_neg_one]
  · exact ⟨fun _ _ => by norm_num,
      fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  · intro hle
    have h1 := hle.euler_le (at' 0)
    norm_num [Real.rpow_neg_one] at h1

/-- **Stays out in both: agree exactly, or a positive gap that
is summable (PROVED).** The composition of
`tail_agree_or_gap_positive_close` with `tail_gap_summable`, at
the same hypotheses: exactly two households of unlike patience,
curvatures above one, not asked equal, the more
patient doing some of the work, two outcomes in one band with
the same split and the same path of compute, the less patient
out from date `T` on in both. Either capital, both households'
claims and, after the meeting date, what each eats agree exactly
from some date on, or the capital gap is nonzero at every date
from `T` on, the shifted gaps are summable, the gap tends to
zero along every late date, and it is arbitrarily small at dates
that never stop coming. The second shape is the whole of what
is left of the capital agreement, now at its sharpest proved
form; by `summable_gap_not_exact_NEGATIVE` summability alone
does not close it, and whether it occurs is OPEN. No two
outcomes are claimed: this classifies a pair, it does not give
one. PAID: every quantity is the two outcomes' own, paid as in
`tail_gap_summable` by `Pair.ret_falls`, `tail_ordered` and sole
holding against the band. CANCELS: the patience in the eating
ratio step, there. NOWHERE: nothing new beyond the levy part,
netted inside return and pay as in `ret_ge_band`; the staying out in both
outcomes is a hypothesis, not derived here. -/
theorem tail_agree_or_gap_positive_summable [W.Plain]
    (G : Givens W lbar k m0 M cT e) (hk : ∀ n, W.kap n = 1)
    {i j : I} (h2 : ∀ m, m = i ∨ m = j)
    (hβ : W.P.β j < W.P.β i) (hℓi : 0 < W.ℓ i)
    (h : Pair W c z a z' a' m0 M cT) {T : ℕ}
    (hout : ∀ t, T ≤ t → a j (at' t) = 0)
    (hout' : ∀ t, T ≤ t → a' j (at' t) = 0) :
    (∃ S, T ≤ S
      ∧ (∀ t, S ≤ t → z (at' t) 0 = z' (at' t) 0)
      ∧ (∀ t, S ≤ t → a i (at' t) = a' i (at' t))
      ∧ (∀ t, S ≤ t → a j (at' t) = a' j (at' t))
      ∧ ∀ t, S < t →
        eatN W c z a i (at' t) = eatN W c z' a' i (at' t)
        ∧ eatN W c z a j (at' t) = eatN W c z' a' j (at' t))
    ∨ ((∀ t, T ≤ t → z (at' t) 0 ≠ z' (at' t) 0)
      ∧ Summable (fun t => |z (at' (T + t)) 0 - z' (at' (T + t)) 0|)
      ∧ Tendsto (fun t => |z (at' (T + t)) 0 - z' (at' (T + t)) 0|)
          atTop (𝓝 0)
      ∧ ∀ ε > 0, ∀ T₀, ∃ t, T₀ ≤ t
        ∧ |z (at' t) 0 - z' (at' t) 0| < ε) := by
  rcases tail_agree_or_gap_positive_close G hk h2 hβ hℓi h
      hout hout' with hagree | ⟨hne, hclose⟩
  · exact Or.inl hagree
  · obtain ⟨hsum, htend⟩ :=
      tail_gap_summable G hk h2 hβ hℓi h hout hout'
    exact Or.inr ⟨hne, hsum, htend, hclose⟩

/-- **Coming back again and again, at the capital actually
carried in (PROVED).** The composition of
`come_back_often_return_bound` with
`come_back_capital_necessary`: if the less patient, doing some
of the work, holds claims at dates that never stop coming, then
after every date there is a comeback date at which it holds
nothing, holds claims at the next date, eats below its pay
there, its patience times the return into that date is at most
its eating ratio there to its curvature, and at that same date
the own-capital floor binds: patience times the band return
floor is at most patience times the own floor, output at the
comeback date over the capital carried out of the out date,
which is below (highest pay over lowest pay) to its curvature
and below its own pay ratio into the comeback date to its
curvature, and the claims it carries out of the comeback date
are below its pay there. So a comeback again and again needs
output over capital carried in held down, against the pay
ratio, again and again, at the outcome's own comeback dates,
and each jump is paid out of that date's pay alone. Necessary,
not sufficient: whether capital in the band, tied to output and
pay across dates, can keep meeting it, and whether a comeback
outcome in the middle window exists, are OPEN, for the
cross-date reason in `band_capital_comeback_NEGATIVE`. No
outcome is constructed here. PAID: the own floor as in
`ret_ge_own_capital`, undepreciated capital plus capital's kept
share of output net of its part of the levy, a lower bound net
of the levy;
the pay bounds by the wage in the band; the jump by that date's
pay, no claims coming in. CANCELS: nothing. NOWHERE: the levy
part, which counts as used up with no receiver followed; the
comeback shape itself is a hypothesis, not derived. -/
theorem come_back_often_own_capital [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    (hk : ∀ n, W.kap n = 1) {i j : I} (hβ : W.P.β j < W.P.β i)
    (hℓj : 0 < W.ℓ j)
    (hback : ∀ T, ∃ t, T ≤ t ∧ 0 < a j (at' t)) (T : ℕ) :
    ∃ t, T ≤ t ∧ a j (at' t) = 0 ∧ 0 < a j (at' (t + 1))
      ∧ eatN W c z a j (at' (t + 1)) < W.y c z j (at' (t + 1))
      ∧ W.P.β j * W.r c z (at' (t + 1))
        ≤ (eatN W c z a j (at' (t + 1)) / eatN W c z a j (at' t))
          ^ W.σ j
      ∧ W.P.β j * ((1 - W.P.δ)
          + (W.prod.α - W.thi * lbar) * W.prod.Y cT m0 / M)
        ≤ W.P.β j * ((1 - W.P.δ)
          + (W.prod.α - W.thi * lbar)
              * yN (W.full c) plain z (at' (t + 1)) / z (at' t) 0)
      ∧ W.P.β j * ((1 - W.P.δ)
          + (W.prod.α - W.thi * lbar)
              * yN (W.full c) plain z (at' (t + 1)) / z (at' t) 0)
        < (W.prod.ω * W.prod.top M
          / ((W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y cT m0))
          ^ W.σ j
      ∧ W.P.β j * ((1 - W.P.δ)
          + (W.prod.α - W.thi * lbar)
              * yN (W.full c) plain z (at' (t + 1)) / z (at' t) 0)
        < (W.y c z j (at' (t + 1)) / W.y c z j (at' t)) ^ W.σ j
      ∧ a j (at' (t + 1)) < W.y c z j (at' (t + 1)) := by
  obtain ⟨t, htT, ht0, ht1, heats, hbound⟩ :=
    come_back_often_return_bound G h hk hβ hℓj hback T
  obtain ⟨hband, hown_band, hown_pay, hjump⟩ :=
    come_back_capital_necessary G h hk hℓj ht0 ht1
  exact ⟨t, htT, ht0, ht1, heats, hbound, hband, hown_band,
    hown_pay, hjump⟩

/-- **Whoever holds more values one more claim less, with the
margin equation weakened asymmetrically (PROVED).**
`CoreOneWhenUnlike.worth_le` with the smaller side's equation
weakened to `euler_ge`, the inequality every household
satisfies, and the larger side's weakened only to `euler_le`,
which a holder gives through its equation: the same asymmetry
as `eat_le_ge_le`, which this reuses by name for the eating
order. The backward step reads the two inequalities in exactly
that direction: the larger side's worth here is at most its
next dates' worth (`SideLe.euler_le`), term by term at most
the smaller side's next dates' worth (the eating order, the
return falling by the `Gap`, and the worth order at the next
dates), and that is at most the smaller side's worth here
(`SideGe.euler_ge`). So the worth comparison, like the eating
order, propagates from a non-holder on the smaller side to a
holder on the larger side. What does not follow is the order
of claims carried out: `next_le_ge_le_NEGATIVE` below, where
the eating order and this worth order both hold at the first
date and the carried-out order still fails. PAID: the `Gap`
fields and both margin inequalities are hypotheses of this
abstract statement, paid by nobody here; a caller in an
outcome must pay them as `tail_gap` and `tail_side` pay
theirs, the larger side's `euler_le` only through holding.
CANCELS: the patience and the weights `p` in the backward
step. NOWHERE: `SideGe`, `SideLe` and `Gap` themselves; no
outcome, and no two outcomes, are claimed. -/
theorem worth_le_ge_le {S : Type*} [Fintype S] [Nonempty S]
    {σ β fl top d κg : ℝ} {kk : ℕ}
    {row : IHist S → ℕ} {shut : IHist S → Prop}
    {p A B C q r A' B' C' q' r' : IHist S → ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hd : 0 < d) (hd1 : d ≤ 1)
    (hκ : 0 < κg) (hfl : 0 < fl) (hrow : ∀ n, row n ≤ kk)
    (hrs : ∀ n s, shut (ich n s) → row (ich n s) = row n + 1)
    (hp : ∀ n, 0 < p n)
    (h : SideGe σ β fl top d kk row shut p A B C q r)
    (h' : SideLe σ β fl top d kk row shut p A' B' C' q' r')
    (g : Gap κg d A B C r A' B' C' r') :
    ∀ (i : ℕ) (n : IHist S), kk ≤ row n + i → A n ≤ A' n →
      C' n ^ (-σ) * q' n ≤ C n ^ (-σ) * q n := by
  have hC : ∀ n, 0 < C n := fun n => hfl.trans_le (h.eat n).1
  have u : ∀ n, 0 < C n ^ (-σ) := fun n => Real.rpow_pos_of_pos (hC n) _
  have hu : ∀ {n}, A n ≤ A' n → C' n ^ (-σ) ≤ C n ^ (-σ) := fun hA =>
    Real.rpow_le_rpow_of_nonpos (hC _)
      (eat_le_ge_le hσ hβ hd hd1 hκ hfl hrow hrs hp h h' g hA)
      (by linarith)
  have easy : ∀ n, q' n = 1 → A n ≤ A' n →
      C' n ^ (-σ) * q' n ≤ C n ^ (-σ) * q n := fun n h1 hA => by
    rw [h1, mul_one]
    exact (hu hA).trans (le_mul_of_one_le_right (u n).le (h.price n))
  have back : ∀ n, q' n ≠ 1 → A n ≤ A' n →
      (∀ s, q' (ich n s) ≠ 1 → A (ich n s) ≤ A' (ich n s) →
        C' (ich n s) ^ (-σ) * q' (ich n s)
          ≤ C (ich n s) ^ (-σ) * q (ich n s)) →
      C' n ^ (-σ) * q' n ≤ C n ^ (-σ) * q n := by
    intro n h1 hA hs
    obtain ⟨h2, h3⟩ := h'.full n h1
    refine le_of_mul_le_mul_left ?_ (hp n)
    calc p n * (C' n ^ (-σ) * q' n)
        ≤ β * ∑ s, p (ich n s) * (C' (ich n s) ^ (-σ)
            * (r' (ich n s) + d * q' (ich n s))) := h'.euler_le n
      _ ≤ β * ∑ s, p (ich n s) * (C (ich n s) ^ (-σ)
            * (r (ich n s) + d * q (ich n s))) := by
          refine mul_le_mul_of_nonneg_left
            (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_
              (hp _).le) hβ.le
          have h4 : A (ich n s) ≤ A' (ich n s) := by
            rw [h.next, h'.next, h3]
            exact (h.keep n h2).trans
              (mul_le_mul_of_nonneg_left hA hd.le)
          have h5 : C' (ich n s) ^ (-σ) * q' (ich n s)
              ≤ C (ich n s) ^ (-σ) * q (ich n s) := by
            by_cases h6 : q' (ich n s) = 1
            · exact easy _ h6 h4
            · exact hs s h6 h4
          have h6 : r' (ich n s) ≤ r (ich n s) := by
            have h7 := (g.less _ h4).1
            have h8 := mul_nonneg
              (mul_nonneg hκ.le (sub_nonneg.2 h4)) (h'.pay (ich n s)).le
            linarith
          have h7 := mul_le_mul (hu h4) h6 (h'.pay (ich n s)).le
            (u (ich n s)).le
          have h8 := mul_le_mul_of_nonneg_left h5 hd.le
          linarith
      _ ≤ p n * (C n ^ (-σ) * q n) := h.euler_ge n
  intro i
  induction i with
  | zero =>
    intro n hi hA
    by_cases h1 : q' n = 1
    · exact easy n h1 hA
    · exact back n h1 hA fun s h2 _ => by
        have h3 := hrs n s (h'.full _ h2).1
        have h4 := hrow (ich n s)
        omega
  | succ i ih =>
    intro n hi hA
    by_cases h1 : q' n = 1
    · exact easy n h1 hA
    · exact back n h1 hA fun s h2 h3 =>
        ih _ (by rw [hrs n s (h'.full _ h2).1]; omega) h3

/-- **The worth comparison's hypotheses are not empty
(witness).** The constants of `eat_le_ge_le_witness`, read
through `worth_le_ge_le` by name: `SideGe` on the smaller
side, `SideLe` on the larger, the `Gap` between them, claims
coming in ordered, and the worth order at the first date.
The two sides are equal, so this witness is degenerate in
the same way: hypotheses not empty, no strict order.
Numbers meeting the hypotheses, not an outcome of the core.
PAID: nothing. CANCELS: nothing. NOWHERE: the constants are
assumed, which is the point of a witness. -/
theorem worth_le_ge_le_witness :
    ∃ A B C q r A' B' C' q' r' : IHist Unit → ℝ,
      SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r
        ∧ SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A B C r A' B' C' r'
        ∧ A (at' 0) ≤ A' (at' 0)
        ∧ C' (at' 0) ^ (-(1 : ℝ)) * q' (at' 0)
          ≤ C (at' 0) ^ (-(1 : ℝ)) * q (at' 0) := by
  obtain ⟨A, B, C, q, r, A', B', C', q', r', hge, hle, g,
    hA, -⟩ := eat_le_ge_le_witness
  exact ⟨A, B, C, q, r, A', B', C', q', r', hge, hle, g, hA,
    worth_le_ge_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (fun _ => le_rfl) (fun _ _ hs => hs.elim)
      (fun _ => by norm_num) hge hle g 0 (at' 0) (by simp) hA⟩


/-- **The worth comparison with `euler_ge` on both sides is
false (NEGATIVE, for that weakening).** The constants of
`euler_ge_only_NEGATIVE`: the smaller side meets the margin
equation itself, so it is a `SideGe` by `sideGe_of_side`; the
larger side meets `euler_ge` and not `euler_le`; the `Gap`
holds and claims coming in are ordered `1 ≤ 10`. Eating is
`2` against `1`, so the worth order fails at the first date:
`1` is not at most `1 / 2`. Dropping the larger side's
`euler_le`, the one named hypothesis `worth_le_ge_le` asks
of it, breaks the worth comparison just as it breaks the
eating order. Constant paths meeting the stated fields, not
an outcome of the core, and no two outcomes are claimed.
PAID: nothing; the `Gap` fields are met by the constants,
not paid by production, a split or a compute path. CANCELS:
nothing. NOWHERE: the returns, the eating and the claims
are assumed constants; that absence is what the example
isolates. -/
theorem worth_le_ge_le_NEGATIVE_ge_only :
    ∃ A B C q r A' B' C' q' r' : IHist Unit → ℝ,
      SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r
        ∧ SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A B C r A' B' C' r'
        ∧ A (at' 0) ≤ A' (at' 0)
        ∧ ¬ C' (at' 0) ^ (-(1 : ℝ)) * q' (at' 0)
          ≤ C (at' 0) ^ (-(1 : ℝ)) * q (at' 0)
        ∧ ¬ SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r' := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 2, fun _ => 1,
    fun _ => 3 / 2, fun _ => 10, fun _ => 10, fun _ => 1,
    fun _ => 1, fun _ => 1 / 2, ?_, ?_, ?_, by norm_num,
    by norm_num [Real.rpow_neg_one], ?_⟩
  · exact sideGe_of_side
      ⟨fun _ _ => rfl, fun _ => by norm_num,
        fun _ => by norm_num, fun _ => by norm_num, fun _ => by
          norm_num [Real.rpow_neg_one],
        fun _ h1 => by norm_num at h1, fun _ h1 => h1.elim⟩
  · refine ⟨fun _ _ => rfl, fun _ => by norm_num,
      fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_,
      fun _ h1 => by norm_num at h1, fun _ h1 => h1.elim⟩
    norm_num [Real.rpow_neg_one]
  · exact ⟨fun _ _ => by norm_num,
      fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  · intro hle
    have h1 := hle.euler_le (at' 0)
    norm_num [Real.rpow_neg_one] at h1

/-- **Both margin inequalities are the margin equation
(PROVED).** A side that is a `SideGe` and a `SideLe` is a
`Side`, by `le_antisymm` on the two inequalities; every
other field is shared. Composition, not a new margin claim:
in an outcome only a holder pays both directions, through
its equation, and a non-holder pays `SideGe` alone. PAID:
nothing here; both inequalities are hypotheses a caller
must pay. CANCELS: nothing. NOWHERE: the fields themselves,
until a caller derives them. -/
theorem side_of_ge_le {S : Type*} [Fintype S] {σ β fl top d : ℝ} {kk : ℕ}
    {row : IHist S → ℕ} {shut : IHist S → Prop}
    {p A B C q r : IHist S → ℝ}
    (hge : SideGe σ β fl top d kk row shut p A B C q r)
    (hle : SideLe σ β fl top d kk row shut p A B C q r) :
    Side σ β fl top d kk row shut p A B C q r :=
  ⟨hge.next, hge.eat, hge.price, hge.pay,
    fun n => le_antisymm (hle.euler_le n) (hge.euler_ge n),
    hge.full, hge.keep⟩

/-- **Whoever holds more carries more out, at the price of
both margin directions on both sides (PROVED, PARTIAL as an
outcome claim).** `CoreOneWhenUnlike.next_le` read through
`side_of_ge_le` by name: if each side meets both `euler_ge`
and `euler_le`, and the `Gap` holds in both orders, then
claims coming in ordered gives claims carried out ordered.
That price is sufficient, not exact. Against the (Ge, Le)
asymmetry of `eat_le_ge_le` and `worth_le_ge_le` the
carried-out order is false (`next_le_ge_le_NEGATIVE`), and
adding back either missing direction alone still does not
give it (`next_le_NEGATIVE_smaller_side`,
`next_le_NEGATIVE_larger_side`); but the pure opposite
(Le, Ge) quadrant gives it with two directions alone
(`next_le_le_ge` below), so exactly the smaller side's
`euler_le` and the larger side's `euler_ge` are the price,
each indispensable even with the other three present.
The failing steps of the original `next_le` proof in the
(Ge, Le) quadrant are two, both spending that missing
pair: first the eating and worth comparison at the next
dates, where a crossed carrying-out has made the primed
side the smaller one and the comparison needed there is
the swapped one, and then the final conversion, turning
crossed next-date worth into crossed worth at this date.
Naming only the last step is incomplete. In an outcome a
non-holder pays only `euler_ge`, so through a comeback,
where either side may not hold, this ordering is not
available from these fields; that is why the outcome
claim is PARTIAL. PAID: the `Gap` fields in both orders
and all four margin inequalities are hypotheses, paid by
nobody here; a caller must pay both directions through
holding, as `tail_side` does in the tail, and one
household's `Gap` outside that tail, and any aggregate
side at a common curvature and patience, are unpaid.
CANCELS: the patience and the weights `p` inside
`next_le`. NOWHERE: `SideGe`, `SideLe` and `Gap`
themselves, and the aggregate receiver; no outcome, and
no two outcomes, are claimed. -/
theorem carried_out_le_of_ge_le_both {S : Type*} [Fintype S]
    [Nonempty S] {σ β fl top d κg : ℝ} {kk : ℕ}
    {row : IHist S → ℕ} {shut : IHist S → Prop}
    {p A B C q r A' B' C' q' r' : IHist S → ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hd : 0 < d) (hd1 : d ≤ 1)
    (hκ : 0 < κg) (hfl : 0 < fl) (hrow : ∀ n, row n ≤ kk)
    (hrs : ∀ n s, shut (ich n s) → row (ich n s) = row n + 1)
    (hp : ∀ n, 0 < p n)
    (hge : SideGe σ β fl top d kk row shut p A B C q r)
    (hle : SideLe σ β fl top d kk row shut p A B C q r)
    (hge' : SideGe σ β fl top d kk row shut p A' B' C' q' r')
    (hle' : SideLe σ β fl top d kk row shut p A' B' C' q' r')
    (g : Gap κg d A B C r A' B' C' r')
    (g' : Gap κg d A' B' C' r' A B C r)
    {n : IHist S} (hA : A n ≤ A' n) : B n ≤ B' n :=
  next_le hσ hβ hd hd1 hκ hfl hrow hrs hp
    (side_of_ge_le hge hle) (side_of_ge_le hge' hle') g g' hA


/-- **The carried-out comparison's hypotheses are not
empty (witness).** Both sides the same constants as
`eat_le_ge_le_witness`: claims in and out `1`, eating `1`,
price `1`, return beside wear `3 / 2`, meeting the margin
equation, so both inequalities on both sides, the `Gap` in
both orders, and claims coming in and carried out ordered.
The two sides are equal, so this witness is degenerate:
hypotheses not empty, no strict order. Numbers meeting the
hypotheses, not an outcome of the core. PAID: nothing.
CANCELS: nothing. NOWHERE: the constants are assumed,
which is the point of a witness. -/
theorem carried_out_le_of_ge_le_both_witness :
    ∃ A B C q r A' B' C' q' r' : IHist Unit → ℝ,
      SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r
        ∧ SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r
        ∧ SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r'
        ∧ SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A B C r A' B' C' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A' B' C' r' A B C r
        ∧ A (at' 0) ≤ A' (at' 0) ∧ B (at' 0) ≤ B' (at' 0) := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1,
    fun _ => 3 / 2, fun _ => 1, fun _ => 1, fun _ => 1,
    fun _ => 1, fun _ => 3 / 2, ?_, ?_, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num⟩
  · refine ⟨fun _ _ => rfl, fun _ => by norm_num,
      fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_,
      fun _ h1 => by norm_num at h1, fun _ h1 => h1.elim⟩
    norm_num [Real.rpow_neg_one]
  · refine ⟨fun _ _ => rfl, fun _ => by norm_num,
      fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_,
      fun _ h1 => by norm_num at h1, fun _ h1 => h1.elim⟩
    norm_num [Real.rpow_neg_one]
  · refine ⟨fun _ _ => rfl, fun _ => by norm_num,
      fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_,
      fun _ h1 => by norm_num at h1, fun _ h1 => h1.elim⟩
    norm_num [Real.rpow_neg_one]
  · refine ⟨fun _ _ => rfl, fun _ => by norm_num,
      fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_,
      fun _ h1 => by norm_num at h1, fun _ h1 => h1.elim⟩
    norm_num [Real.rpow_neg_one]
  · exact ⟨fun _ _ => by norm_num,
      fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨fun _ _ => by norm_num,
      fun _ _ => ⟨by norm_num, by norm_num⟩⟩

/-- **Whoever holds more carries more out, in the pure
opposite quadrant (PROVED, PARTIAL as an outcome claim).**
`CoreOneWhenUnlike.next_le` with the smaller side weakened
only to `euler_le` and the larger side only to `euler_ge`,
the (Le, Ge) quadrant opposite to `eat_le_ge_le` and
`worth_le_ge_le`, and the `Gap` in both orders: claims
coming in ordered gives claims carried out ordered. The
proof is the original proof read where its steps actually
spend directions. Suppose the carrying-out crossed. At
the next dates the primed side is then the smaller one,
so the eating and worth comparisons needed there are
`eat_le_ge_le` and `worth_le_ge_le` read swapped, primed
`SideGe` against unprimed `SideLe` with the reverse
`Gap`, both reused by name; with the return strictly
higher on the primed side there, by the reverse `Gap`'s
`less` field, next-date worth is strictly crossed. The
smaller side's `euler_le` and the larger side's
`euler_ge` at this date turn that into worth strictly
crossed here. That last comparison is not the worth
order of `worth_le_ge_le` in the original order, which
this quadrant does not give; it is contradicted instead
by the `Gap`'s `more` field here, which with a crossed
carrying-out forces the smaller side to eat strictly
less, together with the price case: if `q' = 1` the
larger side's worth here is below the smaller side's,
and if `q' ≠ 1` then `full` on the larger side and
`keep` on the smaller bound the carrying-out directly
and the crossing was already impossible. Together with
`next_le_NEGATIVE_smaller_side` and
`next_le_NEGATIVE_larger_side`, which refute dropping
either of these two directions even with the other three
present, this makes the smaller side's `euler_le` and
the larger side's `euler_ge` exactly the price of the
carried-out order at the `SideGe`/`SideLe`/`Gap` level;
both directions on both sides
(`carried_out_le_of_ge_le_both`) is sufficient, not
necessary, and the (Ge, Le) quadrant is false for this
order (`next_le_ge_le_NEGATIVE`). PAID: the `Gap` fields
in both orders and the two margin inequalities are
hypotheses, paid by nobody here. A caller reading one
household in two outcomes pays the common curvature and
patience from that household, the larger side's
`euler_ge` whether it holds or not, and the smaller
side's `euler_le` only through holding there; that
household's `Gap` is still unpaid outside the sole-saver
tail, where `tail_gap` pays it, because outside the tail
its claims are not the capital the return falls with.
CANCELS: the patience and the weights `p` in the one
steps, inside the reused comparisons. NOWHERE: `SideLe`,
`SideGe` and `Gap` themselves, and any aggregate receiver
at a common curvature and patience, which no household
or aggregate in an outcome pays; no outcome, and no two
outcomes, are claimed, which is why the outcome claim
through a comeback is PARTIAL. The strict pure witness
is `next_le_le_ge_witness`; the NEGATIVE for the opposite
quadrant is `next_le_ge_le_NEGATIVE`. -/
theorem next_le_le_ge {S : Type*} [Fintype S] [Nonempty S]
    {σ β fl top d κg : ℝ} {kk : ℕ}
    {row : IHist S → ℕ} {shut : IHist S → Prop}
    {p A B C q r A' B' C' q' r' : IHist S → ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hd : 0 < d) (hd1 : d ≤ 1)
    (hκ : 0 < κg) (hfl : 0 < fl) (hrow : ∀ n, row n ≤ kk)
    (hrs : ∀ n s, shut (ich n s) → row (ich n s) = row n + 1)
    (hp : ∀ n, 0 < p n)
    (hle : SideLe σ β fl top d kk row shut p A B C q r)
    (hge' : SideGe σ β fl top d kk row shut p A' B' C' q' r')
    (g : Gap κg d A B C r A' B' C' r')
    (g' : Gap κg d A' B' C' r' A B C r)
    {n : IHist S} (hA : A n ≤ A' n) : B n ≤ B' n := by
  by_contra hlt
  push Not at hlt
  -- at the next dates the primed side is the smaller one, so
  -- the (Ge, Le) comparisons read swapped there
  have hterm : ∀ s, C (ich n s) ^ (-σ)
        * (r (ich n s) + d * q (ich n s))
      < C' (ich n s) ^ (-σ)
        * (r' (ich n s) + d * q' (ich n s)) := fun s => by
    have k1 : A' (ich n s) < A (ich n s) := by
      rw [hle.next, hge'.next]; exact hlt
    have k2 : C' (ich n s) ≤ C (ich n s) :=
      eat_le_ge_le hσ hβ hd hd1 hκ hfl hrow hrs hp
        hge' hle g' k1.le
    have k3 : C (ich n s) ^ (-σ) * q (ich n s)
        ≤ C' (ich n s) ^ (-σ) * q' (ich n s) :=
      worth_le_ge_le hσ hβ hd hd1 hκ hfl hrow hrs hp
        hge' hle g' kk _ (Nat.le_add_left _ _) k1.le
    have hC : 0 < C (ich n s) :=
      hfl.trans_le (hle.eat _).1
    have hC' : 0 < C' (ich n s) :=
      hfl.trans_le (hge'.eat _).1
    have k4 : r (ich n s) < r' (ich n s) := by
      have k5 := (g'.less _ k1.le).1
      have k6 := mul_pos (mul_pos hκ (sub_pos.2 k1))
        (hle.pay (ich n s))
      linarith
    have k5 : C (ich n s) ^ (-σ) * r (ich n s)
        < C' (ich n s) ^ (-σ) * r' (ich n s) :=
      (mul_lt_mul_of_pos_left k4
        (Real.rpow_pos_of_pos hC _)).trans_le
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hC' k2 (by linarith))
          (hge'.pay (ich n s)).le)
    have k6 := mul_le_mul_of_nonneg_left k3 hd.le
    linarith
  have hsum : β * ∑ s, p (ich n s) * (C (ich n s) ^ (-σ)
        * (r (ich n s) + d * q (ich n s)))
      < β * ∑ s, p (ich n s) * (C' (ich n s) ^ (-σ)
        * (r' (ich n s) + d * q' (ich n s))) :=
    mul_lt_mul_of_pos_left
      (sum_lt_sum_of_nonempty (univ_nonempty (α := S))
        fun s _ => mul_lt_mul_of_pos_left (hterm s)
          (hp (ich n s))) hβ
  -- the two directions of this quadrant turn the crossed
  -- next-date worth into crossed worth here
  have hworth : C n ^ (-σ) * q n < C' n ^ (-σ) * q' n :=
    lt_of_mul_lt_mul_left
      ((hle.euler_le n).trans_lt
        (hsum.trans_le (hge'.euler_ge n))) (hp n).le
  by_cases hq' : q' n = 1
  · -- the `Gap`'s `more` field forces the smaller side to
    -- eat strictly less, so at price one its worth is more
    have hmore := g.more n hA
    have hdA : 0 ≤ d * (A' n - A n) :=
      mul_nonneg hd.le (sub_nonneg.2 hA)
    have hC : C n < C' n := by linarith
    have hCpos : 0 < C n := hfl.trans_le (hle.eat n).1
    have h1 : C' n ^ (-σ) < C n ^ (-σ) :=
      Real.rpow_lt_rpow_of_neg hCpos hC (by linarith)
    have h2 : C n ^ (-σ) ≤ C n ^ (-σ) * q n :=
      le_mul_of_one_le_right
        (Real.rpow_pos_of_pos hCpos _).le (hle.price n)
    rw [hq', mul_one] at hworth
    linarith
  · -- at a price above one the larger side is shut and
    -- carries out wear's share, and `keep` bounds the
    -- smaller side's carrying-out by the same share
    obtain ⟨hshut, hB'⟩ := hge'.full n hq'
    have hB := hle.keep n hshut
    have hdA : d * A n ≤ d * A' n :=
      mul_le_mul_of_nonneg_left hA hd.le
    linarith

/-- **The pure opposite quadrant's hypotheses are not
empty, strictly (witness).** One curvature `1`, patience
`1 / 2`, wear leaving `1 / 2`, floor `1`, top `2`, gap
rate `1 / 100`, price `1`, financing never shut. The
smaller side is constant: claims in and out `1`, eating
`1`, return beside wear `2`, so `euler_le` holds strictly
and `euler_ge` fails; it is a `SideLe` and not a
`SideGe`. The larger side is constant: claims in and out
`2`, eating `3 / 2`, return beside wear `1`, so
`euler_ge` holds strictly and `euler_le` fails; it is a
`SideGe` and not a `SideLe`. Claims in, claims out and
eating are all strictly ordered, and the forward `Gap`
holds strictly in its `more` field; the reverse `Gap`
holds because its fields are only asked where the larger
side comes in with no more, which never happens at these
constants. Unlike the equal-sides witnesses above, no
side equals the other and neither missing direction
holds, so this is the pure (Le, Ge) quadrant itself, not
the margin equation in disguise. Numbers meeting the
hypotheses, not an outcome of the core. PAID: nothing.
CANCELS: nothing. NOWHERE: the constants are assumed,
which is the point of a witness. -/
theorem next_le_le_ge_witness :
    ∃ A B C q r A' B' C' q' r' : IHist Unit → ℝ,
      SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r
        ∧ SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A B C r A' B' C' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A' B' C' r' A B C r
        ∧ A (at' 0) < A' (at' 0) ∧ B (at' 0) < B' (at' 0)
        ∧ C (at' 0) < C' (at' 0)
        ∧ ¬ SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r
        ∧ ¬ SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r' := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1,
    fun _ => 2, fun _ => 2, fun _ => 2, fun _ => 3 / 2,
    fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, fun _ => by norm_num,
      fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_,
      fun _ h1 => by norm_num at h1, fun _ h1 => h1.elim⟩
    norm_num [Real.rpow_neg_one]
  · refine ⟨fun _ _ => rfl, fun _ => by norm_num,
      fun _ => by norm_num, fun _ => by norm_num, fun _ => ?_,
      fun _ h1 => by norm_num at h1, fun _ h1 => h1.elim⟩
    norm_num [Real.rpow_neg_one]
  · exact ⟨fun _ _ => by norm_num,
      fun _ _ => ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨fun _ hA => by norm_num at hA,
      fun _ hA => by norm_num at hA⟩
  · intro hge
    have h1 := hge.euler_ge (at' 0)
    norm_num [Real.rpow_neg_one] at h1
  · intro hle
    have h1 := hle.euler_le (at' 0)
    norm_num [Real.rpow_neg_one] at h1

/-- **The carried-out counterexample, at given returns
(NEGATIVE family).** One curvature `1`, patience `1 / 2`,
wear leaving `1 / 2`, floor `1`, top `2`, gap rate
`1 / 100`, price `1`, financing never shut. The smaller
side comes in with nothing at the first date and `1` after,
carries out `1` always and eats `1` always. The larger
side comes in with nothing at the first date and
`1 - (1 / 2) ^ t` at date `t` after, carries out
`1 - (1 / 2) ^ (t + 1)` and eats `3 / 2` at the first date
and `1` after. Claims coming in agree at the first date,
eating is ordered there, and the worth order of
`worth_le_ge_le` holds there, `2 / 3` against `1`; claims
carried out are not ordered, `1` against `1 / 2`. At every
later date the larger side comes in with less, by
`(1 / 2) ^ t`, and the reverse `Gap` is met exactly: what
it eats plus what it carries out plus wear's share of the
gap is what the smaller side eats and carries out. The
returns are the only freedom left, and the hypotheses on
them are exactly what the three counterexamples below
spend: the smaller side's return after the first date at
most `3 / 2` pays its `euler_ge`; the larger side's return
at the second date at least `5 / 6` and after at least
`3 / 2` pays its `euler_le`; equal returns at the first
date pay both `Gap` orders there, where claims coming in
agree; and the larger return beating the smaller by the
factor `101 / 100` after the first date pays the reverse
`Gap`'s return fall, the gap `(1 / 2) ^ t` being at most
`1`. Paths meeting the stated fields, not an outcome of
the core, and no two outcomes are claimed from them.
PAID: nothing; every field is met by the stated paths and
the return hypotheses, not by production, a split or a
compute path. CANCELS: nothing. NOWHERE: the returns, the
eating and the claims are assumed paths; that absence is
what the family isolates, namely that the carried-out
order needs margin directions a non-holder does not pay. -/
theorem next_le_counterexample_of_returns
    {r r' : IHist Unit → ℝ}
    (hrpos : ∀ n, 0 < r n) (hr'pos : ∀ n, 0 < r' n)
    (hrle : ∀ n, n.1 ≠ 0 → r n ≤ 3 / 2)
    (hr'1 : ∀ n, n.1 = 1 → 5 / 6 ≤ r' n)
    (hr'ge : ∀ n, 2 ≤ n.1 → 3 / 2 ≤ r' n)
    (hrroot : r' (at' 0) = r (at' 0))
    (hgap' : ∀ n, n.1 ≠ 0 → (101 / 100) * r n ≤ r' n
      ∧ (101 / 100) * (r n + 1 / 2) ≤ r' n + 1 / 2) :
    ∃ A B C q rr A' B' C' q' rr' : IHist Unit → ℝ,
      SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q rr
        ∧ SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' rr'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A B C rr A' B' C' rr'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A' B' C' rr' A B C rr
        ∧ A (at' 0) ≤ A' (at' 0) ∧ ¬ B (at' 0) ≤ B' (at' 0)
        ∧ C (at' 0) ≤ C' (at' 0)
        ∧ C' (at' 0) ^ (-(1 : ℝ)) * q' (at' 0)
          ≤ C (at' 0) ^ (-(1 : ℝ)) * q (at' 0)
        ∧ rr = r ∧ rr' = r' ∧ C = (fun _ => 1)
        ∧ C' = (fun n => if n.1 = 0 then 3 / 2 else 1)
        ∧ q = (fun _ => 1) ∧ q' = (fun _ => 1) := by
  refine ⟨fun n => if n.1 = 0 then 0 else 1, fun _ => 1,
    fun _ => 1, fun _ => 1, r,
    fun n => 1 - (1 / 2) ^ n.1, fun n => 1 - (1 / 2) ^ (n.1 + 1),
    fun n => if n.1 = 0 then 3 / 2 else 1, fun _ => 1, r',
    ?_, ?_, ?_, ?_, by norm_num [at'], by norm_num [at'], by norm_num [at'],
    by norm_num [at', Real.rpow_neg_one], rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨fun n s => ?_, fun n => by norm_num,
      fun n => by norm_num, hrpos, fun n => ?_,
      fun n h1 => by norm_num at h1, fun n h1 => h1.elim⟩
    · show (if (ich n s).1 = 0 then (0 : ℝ) else 1) = 1
      rw [ite_eq_right (show (ich n s).1 ≠ 0 from Nat.succ_ne_zero _)]
    · have h1 : r (ich n ()) ≤ 3 / 2 :=
        hrle _ (Nat.succ_ne_zero _)
      simp [Real.rpow_neg_one]
      linarith
  · refine ⟨fun n s => rfl, fun n => by split_ifs <;> norm_num,
      fun n => by norm_num, hr'pos, fun n => ?_,
      fun n h1 => by norm_num at h1, fun n h1 => h1.elim⟩
    · by_cases hn : n.1 = 0
      · have h1 : 5 / 6 ≤ r' (ich n ()) := hr'1 _ (by
          show n.1 + 1 = 1; omega)
        have hC : ∀ s : Unit,
            (if (ich n s).1 = 0 then (3 / 2 : ℝ) else 1) = 1 :=
          fun s => ite_eq_right (Nat.succ_ne_zero _)
        simp [hn, hC, Real.rpow_neg_one]
        linarith
      · have h1 : 3 / 2 ≤ r' (ich n ()) := hr'ge _ (by
          show 2 ≤ n.1 + 1; omega)
        have hC : ∀ s : Unit,
            (if (ich n s).1 = 0 then (3 / 2 : ℝ) else 1) = 1 :=
          fun s => ite_eq_right (Nat.succ_ne_zero _)
        simp [hn, hC, Real.rpow_neg_one]
        linarith
  · refine ⟨fun n hA => ?_, fun n hA => ?_⟩
    · by_cases hn : n.1 = 0
      · simp [hn]
        norm_num
      · exfalso
        rw [ite_eq_right hn] at hA
        have h1 : (0 : ℝ) < (1 / 2) ^ n.1 :=
          pow_pos (by norm_num) _
        linarith
    · by_cases hn : n.1 = 0
      · have hn' : n = at' 0 := by
          obtain ⟨t, ht⟩ := n
          simp only [] at hn
          subst hn
          rfl
        subst hn'
        rw [hrroot]
        constructor <;> simp [at']
      · exfalso
        rw [ite_eq_right hn] at hA
        have h1 : (0 : ℝ) < (1 / 2) ^ n.1 :=
          pow_pos (by norm_num) _
        linarith
  · refine ⟨fun n _ => ?_, fun n _ => ?_⟩
    · by_cases hn : n.1 = 0
      · simp [hn]
        norm_num
      · have hpow : (1 / 2 : ℝ) ^ (n.1 + 1)
            = (1 / 2) * (1 / 2) ^ n.1 := by
          rw [pow_succ]; ring
        rw [ite_eq_right hn, ite_eq_right hn]
        linarith
    · by_cases hn : n.1 = 0
      · have hn' : n = at' 0 := by
          obtain ⟨t, ht⟩ := n
          simp only [] at hn
          subst hn
          rfl
        subst hn'
        rw [hrroot]
        constructor <;> simp [at']
      · obtain ⟨g1, g2⟩ := hgap' n hn
        have h1 : (0 : ℝ) < (1 / 2) ^ n.1 :=
          pow_pos (by norm_num) _
        have h2 : (1 / 2 : ℝ) ^ n.1 ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        have hr0 := (hrpos n).le
        have h3 := mul_nonneg (sub_nonneg.2 h2) hr0
        have h4 := mul_nonneg (sub_nonneg.2 h2)
          (show (0 : ℝ) ≤ r n + 1 / 2 by linarith)
        rw [ite_eq_right hn]
        constructor <;> nlinarith

/-- **The carried-out order under the asymmetry is false
(NEGATIVE, for `next_le` weakened that way).** The paths
of `next_le_counterexample_of_returns` with the smaller
side's return `1` at the first date and `1 / 2` after, the
larger side's `1` then `3 / 2`: the smaller side is a
`SideGe` and not a `SideLe` (its worth here is `1`, its
next dates' worth `1 / 2`), the larger side is a `SideLe`
and not a `SideGe` (its next dates' worth at the first
date is `1`, its worth there `2 / 3`), the `Gap` holds in
both orders, claims coming in agree at the first date,
eating and worth are ordered there, and claims carried
out are not: `1` against `1 / 2`. So `next_le`, and with
it the carried-out step of `one_path`, does not upgrade
to the (Ge, Le) asymmetry that `eat_le_ge_le` and
`worth_le_ge_le` do upgrade to; it does upgrade to the
pure opposite (Le, Ge) quadrant (`next_le_le_ge`). The
failing steps of the original `next_le` proof in this
quadrant are two, both spending the same missing pair,
as named in `carried_out_le_of_ge_le_both`: the eating
and worth comparison at the next dates, where the sides
have crossed, and the final conversion back to this
date. Here the crossed carrying-out is already there at
the second date, where the larger side comes in with
`1 / 2` against `1` and its return `3 / 2` beats the
smaller side's `1 / 2`, and only the two missing margin
directions could run either of those steps. Paths
meeting the stated fields, not an outcome of the core,
and no two outcomes are claimed from them. PAID:
nothing; the fields are met by the stated paths. CANCELS:
nothing. NOWHERE: the returns, the eating and the claims
are assumed paths, not paid by production, a split or a
compute path. -/
theorem next_le_ge_le_NEGATIVE :
    ∃ A B C q r A' B' C' q' r' : IHist Unit → ℝ,
      SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r
        ∧ SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A B C r A' B' C' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A' B' C' r' A B C r
        ∧ A (at' 0) ≤ A' (at' 0) ∧ ¬ B (at' 0) ≤ B' (at' 0)
        ∧ C (at' 0) ≤ C' (at' 0)
        ∧ C' (at' 0) ^ (-(1 : ℝ)) * q' (at' 0)
          ≤ C (at' 0) ^ (-(1 : ℝ)) * q (at' 0)
        ∧ ¬ SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r
        ∧ ¬ SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r' := by
  obtain ⟨A, B, C, q, rr, A', B', C', q', rr', hge, hle, g, g',
    hA, hB, hC, hw, hrr, hrr', hCeq, hC'eq, hqeq, hq'eq⟩ :=
    next_le_counterexample_of_returns
      (r := fun n => if n.1 = 0 then 1 else 1 / 2)
      (r' := fun n => if n.1 = 0 then 1 else 3 / 2)
      (fun n => by split_ifs <;> norm_num)
      (fun n => by split_ifs <;> norm_num)
      (fun n hn => by rw [ite_eq_right hn]; norm_num)
      (fun n hn => by
        rw [ite_eq_right (show n.1 ≠ 0 by omega)]; norm_num)
      (fun n hn => by
        rw [ite_eq_right (show n.1 ≠ 0 by omega)] )
      (by norm_num [at'])
      (fun n hn => by
        rw [ite_eq_right hn, ite_eq_right hn]
        constructor <;> norm_num)
  subst hrr; subst hrr'; subst hCeq; subst hC'eq
  subst hqeq; subst hq'eq
  refine ⟨A, B, _, _, _, A', B', _, _, _, hge, hle, g, g',
    hA, hB, hC, hw, fun hle2 => ?_, fun hge2 => ?_⟩
  · have h1 := hle2.euler_le (at' 0)
    have hchild : ∀ s : Unit,
        (if (ich (at' 0) s).1 = 0 then (1 : ℝ) else 1 / 2) = 1 / 2 :=
      fun s => ite_eq_right (Nat.succ_ne_zero _)
    simp only [Fintype.sum_unique, Real.rpow_neg_one, one_mul,
      mul_one, inv_one] at h1
    rw [hchild default] at h1
    norm_num at h1
  · have h1 := hge2.euler_ge (at' 0)
    have hchild : ∀ s : Unit,
        (if (ich (at' 0) s).1 = 0 then (3 / 2 : ℝ) else 1) = 1 :=
      fun s => ite_eq_right (Nat.succ_ne_zero _)
    have hrchild : ∀ s : Unit,
        (if (ich (at' 0) s).1 = 0 then (1 : ℝ) else 3 / 2) = 3 / 2 :=
      fun s => ite_eq_right (Nat.succ_ne_zero _)
    have hroot : (if (at' 0).1 = 0 then (3 / 2 : ℝ) else 1)
        = 3 / 2 := ite_eq_left rfl
    simp only [Fintype.sum_unique, Real.rpow_neg_one, one_mul,
      mul_one, hroot] at h1
    rw [hchild default, hrchild default] at h1
    norm_num at h1

/-- **Adding back the smaller side's `euler_le` alone
does not give the carried-out order (NEGATIVE).** The same
paths with the smaller side's return `3 / 2` after the
first date, so it meets the margin equation itself and is
a `Side`, and the larger side's return `2` after the first
date, so it is a `SideLe` and not a `SideGe` (its next
dates' worth at the first date is `5 / 4`, its worth there
`2 / 3`). The `Gap` holds in both orders, claims coming
in agree, eating and worth are ordered at the first date,
and claims carried out are not. So the larger side's
`euler_ge` is a named hypothesis the carried-out order
cannot drop, even with the smaller side holding outright.
Paths meeting the stated fields, not an outcome of the
core, and no two outcomes are claimed. PAID: nothing.
CANCELS: nothing. NOWHERE: the returns, the eating and
the claims are assumed paths. -/
theorem next_le_NEGATIVE_smaller_side :
    ∃ A B C q r A' B' C' q' r' : IHist Unit → ℝ,
      Side (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r
        ∧ SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A B C r A' B' C' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A' B' C' r' A B C r
        ∧ A (at' 0) ≤ A' (at' 0) ∧ ¬ B (at' 0) ≤ B' (at' 0)
        ∧ C (at' 0) ≤ C' (at' 0)
        ∧ C' (at' 0) ^ (-(1 : ℝ)) * q' (at' 0)
          ≤ C (at' 0) ^ (-(1 : ℝ)) * q (at' 0)
        ∧ ¬ SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r' := by
  obtain ⟨A, B, C, q, rr, A', B', C', q', rr', hge, hle, g, g',
    hA, hB, hC, hw, hrr, hrr', hCeq, hC'eq, hqeq, hq'eq⟩ :=
    next_le_counterexample_of_returns
      (r := fun n => if n.1 = 0 then 1 else 3 / 2)
      (r' := fun n => if n.1 = 0 then 1 else 2)
      (fun n => by split_ifs <;> norm_num)
      (fun n => by split_ifs <;> norm_num)
      (fun n hn => by rw [ite_eq_right hn] )
      (fun n hn => by
        rw [ite_eq_right (show n.1 ≠ 0 by omega)]; norm_num)
      (fun n hn => by
        rw [ite_eq_right (show n.1 ≠ 0 by omega)]; norm_num)
      (by norm_num [at'])
      (fun n hn => by
        rw [ite_eq_right hn, ite_eq_right hn]
        constructor <;> norm_num)
  subst hrr; subst hrr'; subst hCeq; subst hC'eq
  subst hqeq; subst hq'eq
  have hle2 : SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
      (fun _ => 0) (fun _ => False) (fun _ => 1) A B
      (fun _ => 1) (fun _ => 1)
      (fun n => if n.1 = 0 then 1 else 3 / 2) :=
    ⟨hge.next, hge.eat, hge.price, hge.pay, fun n => by
      have hchild : ∀ s : Unit,
          (if (ich n s).1 = 0 then (1 : ℝ) else 3 / 2) = 3 / 2 :=
        fun s => ite_eq_right (Nat.succ_ne_zero _)
      simp only [Fintype.sum_unique, Real.rpow_neg_one, one_mul,
        mul_one, inv_one]
      rw [hchild default]
      norm_num,
      hge.full, hge.keep⟩
  refine ⟨A, B, _, _, _, A', B', _, _, _,
    side_of_ge_le hge hle2, hle, g, g', hA, hB, hC, hw,
    fun hge2 => ?_⟩
  have h1 := hge2.euler_ge (at' 0)
  have hchild : ∀ s : Unit,
      (if (ich (at' 0) s).1 = 0 then (3 / 2 : ℝ) else 1) = 1 :=
    fun s => ite_eq_right (Nat.succ_ne_zero _)
  have hrchild : ∀ s : Unit,
      (if (ich (at' 0) s).1 = 0 then (1 : ℝ) else 2) = 2 :=
    fun s => ite_eq_right (Nat.succ_ne_zero _)
  have hroot : (if (at' 0).1 = 0 then (3 / 2 : ℝ) else 1)
      = 3 / 2 := ite_eq_left rfl
  simp only [Fintype.sum_unique, Real.rpow_neg_one, one_mul,
    mul_one, hroot] at h1
  rw [hchild default, hrchild default] at h1
  norm_num at h1

/-- **Adding back the larger side's `euler_ge` alone
does not give the carried-out order (NEGATIVE).** The same
paths with the smaller side's return `1 / 2` after the
first date, so it is a `SideGe` and not a `SideLe`, and
the larger side's return `5 / 6` at the second date and
`3 / 2` after, so it meets the margin equation itself:
at the first date its next dates' worth is
`(1 / 2) * (5 / 6 + 1 / 2) = 2 / 3`, its worth there, and
after that `1` against `1`. It is a `Side`, the `Gap`
holds in both orders, claims coming in agree, eating and
worth are ordered at the first date, and claims carried
out are not. So the smaller side's `euler_le` is also a
named hypothesis the carried-out order cannot drop, even
with the larger side holding outright. Together with
`next_le_NEGATIVE_smaller_side`, which shows the larger
side's `euler_ge` cannot be dropped either, and with
`next_le_le_ge`, which proves the order from those two
directions alone, this makes exactly that pair the price
of the carried-out order: the other two directions, the
smaller side's `euler_ge` and the larger side's
`euler_le`, can both be dropped together, and both
directions on both sides in
`carried_out_le_of_ge_le_both` is sufficient, not exact.
Paths meeting the stated fields, not an outcome of the
core, and no two outcomes are claimed. PAID: nothing.
CANCELS: nothing. NOWHERE: the returns, the eating and
the claims are
assumed paths. -/
theorem next_le_NEGATIVE_larger_side :
    ∃ A B C q r A' B' C' q' r' : IHist Unit → ℝ,
      SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r
        ∧ Side (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A' B' C' q' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A B C r A' B' C' r'
        ∧ Gap (S := Unit) (1 / 100) (1 / 2) A' B' C' r' A B C r
        ∧ A (at' 0) ≤ A' (at' 0) ∧ ¬ B (at' 0) ≤ B' (at' 0)
        ∧ C (at' 0) ≤ C' (at' 0)
        ∧ C' (at' 0) ^ (-(1 : ℝ)) * q' (at' 0)
          ≤ C (at' 0) ^ (-(1 : ℝ)) * q (at' 0)
        ∧ ¬ SideLe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
          (fun _ => 0) (fun _ => False) (fun _ => 1) A B C q r := by
  obtain ⟨A, B, C, q, rr, A', B', C', q', rr', hge, hle, g, g',
    hA, hB, hC, hw, hrr, hrr', hCeq, hC'eq, hqeq, hq'eq⟩ :=
    next_le_counterexample_of_returns
      (r := fun n => if n.1 = 0 then 1 else 1 / 2)
      (r' := fun n => if n.1 = 0 then 1
        else if n.1 = 1 then 5 / 6 else 3 / 2)
      (fun n => by split_ifs <;> norm_num)
      (fun n => by split_ifs <;> norm_num)
      (fun n hn => by rw [ite_eq_right hn]; norm_num)
      (fun n hn => by
        rw [ite_eq_right (show n.1 ≠ 0 by omega),
          ite_eq_left hn] )
      (fun n hn => by
        rw [ite_eq_right (show n.1 ≠ 0 by omega),
          ite_eq_right (show n.1 ≠ 1 by omega)] )
      (by norm_num [at'])
      (fun n hn => by
        rw [ite_eq_right hn]
        by_cases hn1 : n.1 = 1
        · rw [ite_eq_right hn, ite_eq_left hn1]
          constructor <;> norm_num
        · rw [ite_eq_right hn, ite_eq_right hn1]
          constructor <;> norm_num)
  subst hrr; subst hrr'; subst hCeq; subst hC'eq
  subst hqeq; subst hq'eq
  have hge2 : SideGe (S := Unit) 1 (1 / 2) 1 2 (1 / 2) 0
      (fun _ => 0) (fun _ => False) (fun _ => 1) A' B'
      (fun n => if n.1 = 0 then 3 / 2 else 1) (fun _ => 1)
      (fun n => if n.1 = 0 then 1
        else if n.1 = 1 then 5 / 6 else 3 / 2) :=
    ⟨hle.next, hle.eat, hle.price, hle.pay, fun n => by
      have hCchild : ∀ s : Unit,
          (if (ich n s).1 = 0 then (3 / 2 : ℝ) else 1) = 1 :=
        fun s => ite_eq_right (Nat.succ_ne_zero _)
      by_cases hn : n.1 = 0
      · have hrchild : ∀ s : Unit,
            (if (ich n s).1 = 0 then (1 : ℝ)
              else if (ich n s).1 = 1 then 5 / 6 else 3 / 2)
            = 5 / 6 := fun s => by
          show (if n.1 + 1 = 0 then (1 : ℝ)
            else if n.1 + 1 = 1 then 5 / 6 else 3 / 2) = 5 / 6
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simp [hn, hCchild, hrchild, Real.rpow_neg_one]
        norm_num
      · have hrchild : ∀ s : Unit,
            (if (ich n s).1 = 0 then (1 : ℝ)
              else if (ich n s).1 = 1 then 5 / 6 else 3 / 2)
            = 3 / 2 := fun s => by
          show (if n.1 + 1 = 0 then (1 : ℝ)
            else if n.1 + 1 = 1 then 5 / 6 else 3 / 2) = 3 / 2
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp [hn, hCchild, hrchild, Real.rpow_neg_one]
        norm_num,
      hle.full, hle.keep⟩
  refine ⟨A, B, _, _, _, A', B', _, _, _, hge,
    side_of_ge_le hge2 hle, g, g', hA, hB, hC, hw,
    fun hle2 => ?_⟩
  have h1 := hle2.euler_le (at' 0)
  have hchild : ∀ s : Unit,
      (if (ich (at' 0) s).1 = 0 then (1 : ℝ) else 1 / 2) = 1 / 2 :=
    fun s => ite_eq_right (Nat.succ_ne_zero _)
  simp only [Fintype.sum_unique, Real.rpow_neg_one, one_mul,
    mul_one, inv_one] at h1
  rw [hchild default] at h1
  norm_num at h1

/-- **A comeback segment between out dates has non-positive
carried-weighted gain (PROVED).** One household `j` doing some
of the work, in an outcome in the band, out at dates `T` and
`S` with `T < S`. No pair, no two-household hypothesis, no
financing-open hypothesis and no band condition on patience is
needed; curvature is above one by `Givens.base`
(`Base.σ_gt_one` in `CompleteLoopVoteTreeRange`, carried by
`VoteBase` and `Givens.base`), not asked equal to anyone's.
The sum over interior dates strictly between `T` and `S` of
claims carried, times patience to the date, times pay to minus
the curvature, times one minus patience times the return into
the next date times the pay ratio into that date to the
curvature, is at most zero. So eating relative to pay must
rise, carried-weighted, over any comeback segment between out
dates. Overlap audit: this reuses
`CoreOneWhenUnlike.carried_loss` by name with loss rate one
and the signed weight at each node equal to the worth of pay
there minus the next date's worth of pay times the return, so
no new varying-rate lemma is proved;
`CoreOneWhenUnlike.Givens.impatient` is not used, since its
uniform positive rate is exactly what the middle window
denies. The rival plan holds nothing strictly inside the
segment and rejoins the household's own plan from `S` on;
`crra_supergradient_general` prices the difference at the
worth of pay as in `impatient_out_stays_out`, the best-plan
field `h.votes.best` compares the plans, and
`CompleteLoopLongShare.dsum_line` and `chance_one` read the
sum on dates with chance one. PAID: pay inside the segment
and at `S` by holding nothing at `T` and inside the segment;
rejoining after `S` and the terminal term by holding nothing
at `S`, the terminal term being zero, not dropped unpaid.
CANCELS: the chance weights and patience inside each date's
worth-of-pay term. NOWHERE: the levy part, netted inside
return and pay as in `ret_ge_band`; the rival plan's uncarried
claims inside the segment have no receiver, which is the
splice itself. This does not decide the middle window, does
not pay an aggregate side or a one-household `Gap` through a
comeback, and no outcome meeting these hypotheses is
constructed here: middle window, receiver and headline
non-vacuity are OPEN. -/
theorem come_back_segment_sigma_nonpos [W.Plain]
    (G : Givens W lbar k m0 M cT e) (h : Out W c z a m0 M cT)
    {j : I} (hℓj : 0 < W.ℓ j) {T S : ℕ} (hTS : T < S)
    (houtT : a j (at' T) = 0) (houtS : a j (at' S) = 0) :
    ∑ t ∈ Finset.Ioo T S, a j (at' t)
        * (W.P.β j ^ t * W.y c z j (at' t) ^ (-W.σ j)
          * (1 - W.P.β j * W.r c z (at' (t + 1))
            * (W.y c z j (at' t) / W.y c z j (at' (t + 1)))
              ^ W.σ j)) ≤ 0 := by
  classical
  set Sig : ℝ := ∑ t ∈ Finset.Ioo T S, a j (at' t)
      * (W.P.β j ^ t * W.y c z j (at' t) ^ (-W.σ j)
        * (1 - W.P.β j * W.r c z (at' (t + 1))
          * (W.y c z j (at' t) / W.y c z j (at' (t + 1)))
            ^ W.σ j)) with hSig_def
  have hy : ∀ n, 0 < W.y c z j n := by
    intro n
    rw [VInf.Plain.y]
    exact mul_pos hℓj (G.pay_bounds.1.trans_le (G.wage_in h n).1)
  have hσ : 0 < W.σ j := by linarith [G.base.σ_gt_one j]
  have hσ1 : W.σ j ≠ 1 := by linarith [G.base.σ_gt_one j]
  have hπ : ∀ n, 0 < odds W j n := fun n =>
    mul_pos (pow_pos (G.base.reg.β_pos j) _) (G.ok.pr_pos n)
  -- the rival plan: nothing strictly inside the segment, the
  -- household's own plan from `S` on; `f` is the difference
  set g : IHist Unit → ℝ := fun n =>
    if T < n.1 ∧ n.1 < S then 0 else a j n with hg_def
  set f : IHist Unit → ℝ := fun n =>
    if T < n.1 ∧ n.1 < S then a j n else 0 with hf_def
  have hg_at : ∀ t, g (at' t)
      = if T < t ∧ t < S then 0 else a j (at' t) := fun t => rfl
  have hf_at : ∀ t, f (at' t)
      = if T < t ∧ t < S then a j (at' t) else 0 := fun t => rfl
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n => by
    show 0 ≤ if T < n.1 ∧ n.1 < S then 0 else a j n
    split_ifs
    · exact le_rfl
    · exact (h.votes.limits j n).1
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => by
    show 0 ≤ if T < n.1 ∧ n.1 < S then a j n else 0
    split_ifs
    · exact (h.votes.limits j n).1
    · exact le_rfl
  have hcN : ∀ (q : IHist Unit → ℝ) t,
      cN (W.house c) (W.r c z) (W.y c z) j q (at' t)
        = W.r c z (at' t) * ain (W.house c) j q (at' t)
          + W.y c z j (at' t) - q (at' t) := fun q t => rfl
  have hinn0 : inn f (at' 0) = 0 := by
    rw [show at' 0 = (⟨0, fun _ => ()⟩ : IHist Unit) from rfl]
    unfold inn ipar
    simp
  have hinn_succ : ∀ s, inn f (at' (s + 1)) = f (at' s) :=
    fun s => by rw [← CompleteLoopLongShare.at_succ, inn_ich]
  -- claims coming into the rival plan agree with the household's
  -- own outside the segment and at its closing date's next date
  have hain_eq : ∀ t, t ≤ T ∨ S < t →
      ain (W.house c) j g (at' t)
        = ain (W.house c) j (a j) (at' t) := by
    intro t ht
    cases t with
    | zero =>
      rw [CompleteLoopLongShare.ain_zero,
        CompleteLoopLongShare.ain_zero]
    | succ s =>
      rw [CompleteLoopLongShare.ain_succ,
        CompleteLoopLongShare.ain_succ, hg_at s,
        ite_eq_right (by omega : ¬ (T < s ∧ s < S))]
  have hain_g_zero : ∀ t, T < t → t ≤ S →
      ain (W.house c) j g (at' t) = 0 := by
    intro t ht1 ht2
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [CompleteLoopLongShare.ain_succ, hg_at s]
    by_cases hs : s = T
    · rw [ite_eq_right (by omega : ¬ (T < s ∧ s < S)), hs]
      exact houtT
    · rw [ite_eq_left ⟨by omega, by omega⟩]
  have hcNg_pay : ∀ t, T < t → t ≤ S →
      cN (W.house c) (W.r c z) (W.y c z) j g (at' t)
        = W.y c z j (at' t) := by
    intro t ht1 ht2
    rw [hcN, hain_g_zero t ht1 ht2, hg_at t]
    by_cases htS : t = S
    · rw [ite_eq_right (by omega : ¬ (T < t ∧ t < S)), htS, houtS]
      ring
    · rw [ite_eq_left ⟨ht1, by omega⟩]
      ring
  have hcNg_eq : ∀ t, t ≤ T ∨ S < t →
      cN (W.house c) (W.r c z) (W.y c z) j g (at' t)
        = cN (W.house c) (W.r c z) (W.y c z) j (a j) (at' t) := by
    intro t ht
    rw [hcN, hcN, hain_eq t ht, hg_at t,
      ite_eq_right (by omega : ¬ (T < t ∧ t < S))]
  have hdiff : ∀ t,
      cN (W.house c) (W.r c z) (W.y c z) j (a j) (at' t)
        - cN (W.house c) (W.r c z) (W.y c z) j g (at' t)
        = W.r c z (at' t) * inn f (at' t) - f (at' t) := by
    intro t
    have hain_diff : ain (W.house c) j (a j) (at' t)
        - ain (W.house c) j g (at' t) = inn f (at' t) := by
      cases t with
      | zero =>
        rw [CompleteLoopLongShare.ain_zero,
          CompleteLoopLongShare.ain_zero, hinn0]
        ring
      | succ s =>
        rw [CompleteLoopLongShare.ain_succ,
          CompleteLoopLongShare.ain_succ, hinn_succ, hg_at s,
          hf_at s]
        by_cases hs : T < s ∧ s < S
        · rw [ite_eq_left hs, ite_eq_left hs]
          ring
        · rw [ite_eq_right hs, ite_eq_right hs]
          ring
    have hag : a j (at' t) - g (at' t) = f (at' t) := by
      rw [hg_at t, hf_at t]
      by_cases ht : T < t ∧ t < S
      · rw [ite_eq_left ht, ite_eq_left ht]
        ring
      · rw [ite_eq_right ht, ite_eq_right ht]
        ring
    rw [hcN, hcN]
    have e : (W.r c z (at' t) * ain (W.house c) j (a j) (at' t)
          + W.y c z j (at' t) - a j (at' t))
        - (W.r c z (at' t) * ain (W.house c) j g (at' t)
          + W.y c z j (at' t) - g (at' t))
        = W.r c z (at' t)
            * (ain (W.house c) j (a j) (at' t)
              - ain (W.house c) j g (at' t))
          - (a j (at' t) - g (at' t)) := by ring
    rw [e, hain_diff, hag]
  have hzero_out : ∀ t, t ≤ T ∨ S < t →
      W.r c z (at' t) * inn f (at' t) - f (at' t) = 0 := by
    intro t ht
    rw [hf_at t, ite_eq_right (by omega : ¬ (T < t ∧ t < S))]
    cases t with
    | zero => rw [hinn0]; ring
    | succ s =>
      rw [hinn_succ, hf_at s,
        ite_eq_right (by omega : ¬ (T < s ∧ s < S))]
      ring
  have hain_g_nonneg : ∀ t, 0 ≤ ain (W.house c) j g (at' t) := by
    intro t
    cases t with
    | zero =>
      rw [CompleteLoopLongShare.ain_zero]
      exact mul_nonneg (G.base.x0_nonneg j)
        (G.m0_pos.le.trans G.start.1)
    | succ s =>
      rw [CompleteLoopLongShare.ain_succ]
      exact hg_nonneg _
  -- the rival plan keeps the limits: inside the segment it
  -- holds nothing, at `S` it holds nothing, elsewhere it is the
  -- household's own plan with the same claims coming in
  have hl : Limits (W.house c) j g := by
    intro n
    rw [CompleteLoopLongShare.at_eq n]
    by_cases hin : T < n.1 ∧ n.1 < S
    · refine ⟨hg_nonneg _, fun _ => ?_⟩
      rw [hg_at n.1, ite_eq_left hin]
      exact mul_nonneg (by linarith [G.base.δ_lt_one] : (0:ℝ) ≤ 1 - W.P.δ)
        (hain_g_nonneg n.1)
    · by_cases hnS : n.1 = S
      · refine ⟨hg_nonneg _, fun _ => ?_⟩
        rw [hg_at n.1, ite_eq_right hin, hnS, houtS]
        exact mul_nonneg (by linarith [G.base.δ_lt_one] : (0:ℝ) ≤ 1 - W.P.δ)
          (hain_g_nonneg S)
      · have ht : n.1 ≤ T ∨ S < n.1 := by omega
        have hown := h.votes.limits j (at' n.1)
        refine ⟨hg_nonneg _, fun hκ => ?_⟩
        rw [hg_at n.1, ite_eq_right hin, hain_eq n.1 ht]
        exact hown.2 hκ
  have hgpos : ∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j g n := by
    intro n
    rw [CompleteLoopLongShare.at_eq n]
    by_cases ht : T < n.1 ∧ n.1 ≤ S
    · rw [hcNg_pay n.1 ht.1 ht.2]
      exact hy _
    · rw [hcNg_eq n.1 (by omega)]
      exact h.votes.pos j _
  have hval : ∀ q, (∀ m, 0 < cN (W.house c) (W.r c z) (W.y c z) j q m)
      → ∀ N, valN (W.at c z (W.y c z)) 0 j q N
        = dsum N fun m => odds W j m
          * crraUtility (W.σ j)
            (cN (W.house c) (W.r c z) (W.y c z) j q m) :=
    fun q hq N => dsum_congr fun m _ => by
      show odds W j m * crraE (W.σ j)
          (cN (W.house c) (W.r c z) (W.y c z) j q m) = _
      rw [crraE_eq (hq m)]
  -- the worth of pay at a node, and its signed one-date gain
  set gfun : IHist Unit → ℝ := fun n =>
    odds W j n * W.y c z j n ^ (-W.σ j) with hgfun_def
  set wfun : IHist Unit → ℝ := fun n =>
    gfun n - ∑ s, gfun (ich n s) * W.r c z (ich n s) with hwfun_def
  have hsave : ∀ N, S ≤ N →
      valN (W.at c z (W.y c z)) 0 j (a j) (N + 1) + Sig
        ≤ valN (W.at c z (W.y c z)) 0 j g (N + 1) := by
    intro N hN
    have key := carried_loss (g := gfun) (R := W.r c z)
      (w := wfun) (ε := 1) hf_nonneg (fun n => by
        show (∑ s, gfun (ich n s) * W.r c z (ich n s))
            + 1 * (gfun n
              - ∑ s, gfun (ich n s) * W.r c z (ich n s))
          ≤ gfun n
        rw [one_mul, add_sub_cancel]) N
    have hdat : dat N (fun n => gfun n * f n) = 0 := by
      unfold dat
      refine sum_eq_zero fun v _ => ?_
      show gfun ⟨N, v⟩ * (if T < N ∧ N < S then a j ⟨N, v⟩ else 0) = 0
      rw [ite_eq_right (by omega : ¬ (T < N ∧ N < S)), mul_zero]
    have hdsum : dsum N (fun n => wfun n * f n) = Sig := by
      rw [CompleteLoopLongShare.dsum_line]
      rw [hSig_def]
      refine (Finset.sum_subset ?_ ?_).symm.trans
        (Finset.sum_congr rfl fun t ht => ?_)
      · intro t ht
        rw [Finset.mem_Ioo] at ht
        exact Finset.mem_range.2 (by omega)
      · intro t _ htIoo
        rw [Finset.mem_Ioo] at htIoo
        rw [hf_at t, ite_eq_right (by omega : ¬ (T < t ∧ t < S)),
          mul_zero]
      · rw [Finset.mem_Ioo] at ht
        have hw : wfun (at' t)
            = W.P.β j ^ t * W.y c z j (at' t) ^ (-W.σ j)
              - W.P.β j ^ (t + 1)
                * W.y c z j (at' (t + 1)) ^ (-W.σ j)
                * W.r c z (at' (t + 1)) := by
          show gfun (at' t)
              - ∑ s, gfun (ich (at' t) s) * W.r c z (ich (at' t) s)
            = _
          rw [Fintype.sum_unique, CompleteLoopLongShare.at_succ]
          show odds W j (at' t) * W.y c z j (at' t) ^ (-W.σ j)
              - odds W j (at' (t + 1))
                * W.y c z j (at' (t + 1)) ^ (-W.σ j)
                * W.r c z (at' (t + 1)) = _
          unfold odds
          rw [CompleteLoopLongShare.chance_one G.ok t,
            CompleteLoopLongShare.chance_one G.ok (t + 1),
            mul_one, mul_one]
          dsimp only [at']
          rw [Nat.add_comm 1 t]
          ring
        have hkey : W.y c z j (at' t) ^ (-W.σ j)
              * (W.y c z j (at' t) / W.y c z j (at' (t + 1)))
                ^ W.σ j
            = W.y c z j (at' (t + 1)) ^ (-W.σ j) := by
          rw [Real.div_rpow (hy _).le (hy _).le,
            Real.rpow_neg (hy _).le, Real.rpow_neg (hy _).le]
          field_simp [(Real.rpow_pos_of_pos (hy _) (W.σ j)).ne']
        rw [hf_at t, ite_eq_left ht, hw, pow_succ]
        have hXZ : (W.P.β j ^ t * W.y c z j (at' t) ^ (-W.σ j))
              * (W.y c z j (at' t) / W.y c z j (at' (t + 1)))
                ^ W.σ j
            = W.P.β j ^ t * W.y c z j (at' (t + 1)) ^ (-W.σ j) := by
          rw [mul_assoc, hkey]
        linear_combination
          (a j (at' t) * W.P.β j * W.r c z (at' (t + 1))) * hXZ
    have h2 : dsum (N + 1) (fun m => odds W j m
          * crraUtility (W.σ j)
            (cN (W.house c) (W.r c z) (W.y c z) j (a j) m))
        ≤ dsum (N + 1) (fun m => odds W j m
            * crraUtility (W.σ j)
              (cN (W.house c) (W.r c z) (W.y c z) j g m))
          + dsum (N + 1) (fun n => gfun n
              * (W.r c z n * inn f n - f n)) := by
      unfold dsum
      rw [← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      set n : IHist Unit := ⟨t, v⟩
      dsimp only
      have hsg := (crra_supergradient_general hσ hσ1 (hgpos n)).2
        _ (h.votes.pos j n)
      have hcoef : (cN (W.house c) (W.r c z) (W.y c z) j g n)
            ^ (-W.σ j)
          * (cN (W.house c) (W.r c z) (W.y c z) j (a j) n
            - cN (W.house c) (W.r c z) (W.y c z) j g n)
          ≤ W.y c z j n ^ (-W.σ j)
            * (W.r c z n * inn f n - f n) := by
        by_cases ht : T < n.1 ∧ n.1 ≤ S
        · have e1 := hcNg_pay n.1 ht.1 ht.2
          rw [← CompleteLoopLongShare.at_eq n] at e1
          have e2 := hdiff n.1
          rw [← CompleteLoopLongShare.at_eq n] at e2
          rw [e1, ← e2, e1]
        · have e1 := hcNg_eq n.1 (by omega)
          rw [← CompleteLoopLongShare.at_eq n] at e1
          have e2 := hzero_out n.1 (by omega)
          rw [← CompleteLoopLongShare.at_eq n] at e2
          rw [show cN (W.house c) (W.r c z) (W.y c z) j (a j) n
              - cN (W.house c) (W.r c z) (W.y c z) j g n = 0 by
            linarith [e1], mul_zero, e2, mul_zero]
      have h3 := mul_le_mul_of_nonneg_left hsg (hπ n).le
      have h4 := mul_le_mul_of_nonneg_left hcoef (hπ n).le
      rw [mul_add] at h3
      refine h3.trans ?_
      have h5 : odds W j n
            * (cN (W.house c) (W.r c z) (W.y c z) j g n
                ^ (-W.σ j)
              * (cN (W.house c) (W.r c z) (W.y c z) j (a j) n
                - cN (W.house c) (W.r c z) (W.y c z) j g n))
          ≤ gfun n * (W.r c z n * inn f n - f n) := by
        show odds W j n * _ ≤ (odds W j n * W.y c z j n ^ (-W.σ j)) * _
        convert h4 using 1
        ring
      exact add_le_add le_rfl h5
    rw [hval (a j) (h.votes.pos j), hval g hgpos]
    simp only [one_mul] at key
    linarith
  by_contra hpos
  push Not at hpos
  obtain ⟨M, hbest, hM⟩ := ((h.votes.best j g hl hgpos
    (Sig / 2) (by linarith)).and
    (eventually_ge_atTop (S + 1))).exists
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have hN : S ≤ N := by omega
  have hsaveN := hsave N hN
  linarith

/-- **The segment sum can be positive, and can be exactly zero
(condition witness).** Numbers only: patience `1 / 2`,
curvature `2`, pay `1` at every date, claims `1 / 4` at date
`1` and nothing at dates `0` and `2`, on the segment from date
`0` to date `2`. At return `1` the interior term is `1 / 16`,
positive; at return `2` patience times return is one, the
equality case, and the term is zero. These are numbers meeting
the shape of the sum in `come_back_segment_sigma_nonpos`, not
an outcome of the core and not a `Givens` economy; headline
non-vacuity, an outcome meeting its hypotheses, is OPEN.
PAID: nothing. CANCELS: nothing. NOWHERE: the constants are
assumed, which is the point of a condition witness. -/
theorem come_back_segment_sigma_witness :
    ∃ β σ : ℝ, ∃ y r r' a : ℕ → ℝ,
      0 < β ∧ β < 1 ∧ 1 < σ ∧ (∀ t, y t = 1)
      ∧ a 0 = 0 ∧ 0 < a 1 ∧ a 2 = 0
      ∧ (∑ t ∈ Finset.Ioo 0 2, a t
          * (β ^ t * y t ^ (-σ)
            * (1 - β * r (t + 1) * (y t / y (t + 1)) ^ σ)))
        = 1 / 16
      ∧ (∑ t ∈ Finset.Ioo 0 2, a t
          * (β ^ t * y t ^ (-σ)
            * (1 - β * r' (t + 1) * (y t / y (t + 1)) ^ σ)))
        = 0 := by
  refine ⟨1 / 2, 2, fun _ => 1, fun _ => 1, fun _ => 2,
    fun t => if t = 1 then 1 / 4 else 0,
    by norm_num, by norm_num, by norm_num, fun _ => rfl,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hIoo : Finset.Ioo 0 2 = {1} := by decide
    rw [hIoo]
    simp
    norm_num
  · have hIoo : Finset.Ioo 0 2 = {1} := by decide
    rw [hIoo]
    simp

/-- **The segment sum need not be positive at the accounts
level (NEGATIVE, accounts-level only).** The less patient's
numbers of `band_capital_comeback_NEGATIVE`, restated on the
segment from date `1` to date `3`, not extracted from its
existential: patience `25 / 32`, curvature `2`, fixed pay
`13 / 3`, claims `1 / 3` at even dates and nothing at odd
dates, return `81 / 128` at even dates and `2` at odd dates.
Out at dates `1` and `3`, holding at date `2`, and the
interior term is patience squared times `-27 / 2704`, negative,
because at the holding date patience times the return into
the next date is `25 / 16`, above one. So band, clearing, both
budgets and both margins together do not force the segment
sum of `come_back_segment_sigma_nonpos` positive, and the
positive-sum condition cannot be dropped from any
no-holding-inside conclusion at this level. Paths meeting the
accounts, not an outcome of the core; a full outcome-level
NEGATIVE, and the middle window itself, are OPEN. PAID: the
accounts as in `band_capital_comeback_NEGATIVE`. CANCELS: the
fixed pay in the pay ratio. NOWHERE: the cross-date link from
capital to return and pay, as there. -/
theorem come_back_segment_sigma_NEGATIVE_accounts :
    ∃ β σ : ℝ, ∃ y r a : ℕ → ℝ,
      0 < β ∧ β < 1 ∧ 1 < σ ∧ a 1 = 0 ∧ 0 < a 2 ∧ a 3 = 0
      ∧ (∑ t ∈ Finset.Ioo 1 3, a t
          * (β ^ t * y t ^ (-σ)
            * (1 - β * r (t + 1) * (y t / y (t + 1)) ^ σ)))
        = β ^ 2 * (-27 / 2704)
      ∧ β * r 3 * (y 2 / y 3) ^ σ = 25 / 16 := by
  have he : ∀ x : ℝ, 0 < x → x ^ (-(2 : ℝ)) = 1 / (x * x) :=
    fun x hx => by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hx.le, Real.rpow_natCast, pow_two, one_div]
  refine ⟨25 / 32, 2, fun _ => 13 / 3,
    fun t => if Even t then 81 / 128 else 2,
    fun t => if Even t then 1 / 3 else 0,
    by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hIoo : Finset.Ioo 1 3 = {2} := by decide
    rw [hIoo]
    simp only [Finset.sum_singleton]
    norm_num [he (13 / 3) (by norm_num)]
  · norm_num

end CoreWhoRunsOut

#print axioms CoreWhoRunsOut.weighted_step_le
#print axioms CoreWhoRunsOut.less_patient_runs_out_unlike_curvature
#print axioms CoreWhoRunsOut.pair_less_patient_runs_out
#print axioms CoreWhoRunsOut.stays_out_NEGATIVE
#print axioms CoreWhoRunsOut.weighted_step_ge
#print axioms CoreWhoRunsOut.weighted_step_eq
#print axioms CoreWhoRunsOut.somebody_holds
#print axioms CoreWhoRunsOut.two_person_out_step_ge
#print axioms CoreWhoRunsOut.come_back_eats_below_pay
#print axioms CoreWhoRunsOut.pair_out_for_good_or_back
#print axioms CoreWhoRunsOut.stays_out_witness
#print axioms CoreWhoRunsOut.holder_return_eq
#print axioms CoreWhoRunsOut.two_person_more_patient_holds_often
#print axioms CoreWhoRunsOut.pair_more_patient_holds_often
#print axioms CoreWhoRunsOut.two_person_out_holds_all
#print axioms CoreWhoRunsOut.pair_sole_holder_often
#print axioms CoreWhoRunsOut.tail_side
#print axioms CoreWhoRunsOut.tail_gap
#print axioms CoreWhoRunsOut.tail_one_outcome
#print axioms CoreWhoRunsOut.tail_ordered
#print axioms CoreWhoRunsOut.pair_comeback_or_ordered
#print axioms CoreWhoRunsOut.sole_holder_capital_not_pinned_NEGATIVE
#print axioms CoreWhoRunsOut.tail_capital_close
#print axioms CoreWhoRunsOut.tail_agree_or_gap_positive_close
#print axioms CoreWhoRunsOut.pair_comeback_or_close
#print axioms CoreWhoRunsOut.gap_close_not_exact_NEGATIVE
#print axioms CoreWhoRunsOut.impatient_out_stays_out
#print axioms CoreWhoRunsOut.pair_impatient_tail_one_outcome
#print axioms CoreWhoRunsOut.pair_impatient_agree_or_gap_close
#print axioms CoreWhoRunsOut.come_back_often_return_bound
#print axioms CoreWhoRunsOut.impatient_condition_witness
#print axioms CoreWhoRunsOut.come_back_often_pay_bound
#print axioms CoreWhoRunsOut.band_capital_comeback_NEGATIVE
#print axioms CoreWhoRunsOut.ret_ge_band
#print axioms CoreWhoRunsOut.come_back_band_necessary
#print axioms CoreWhoRunsOut.patient_out_stays_out
#print axioms CoreWhoRunsOut.pair_patient_tail_one_outcome
#print axioms CoreWhoRunsOut.pair_patient_agree_or_gap_close
#print axioms CoreWhoRunsOut.patient_condition_witness
#print axioms CoreWhoRunsOut.ret_ge_own_capital
#print axioms CoreWhoRunsOut.come_back_capital_necessary
#print axioms CoreWhoRunsOut.tail_gap_summable
#print axioms CoreWhoRunsOut.summable_gap_not_exact_NEGATIVE
#print axioms CoreWhoRunsOut.global_gap
#print axioms CoreWhoRunsOut.global_one_outcome_of_side
#print axioms CoreWhoRunsOut.aggregate_euler_NEGATIVE
#print axioms CoreWhoRunsOut.aggregate_euler_direction
#print axioms CoreWhoRunsOut.band_aggregate_euler_NEGATIVE
#print axioms CoreWhoRunsOut.sideGe_of_side
#print axioms CoreWhoRunsOut.sideLe_of_side
#print axioms CoreWhoRunsOut.eat_le_ge_le
#print axioms CoreWhoRunsOut.eat_le_ge_le_witness
#print axioms CoreWhoRunsOut.euler_ge_only_NEGATIVE
#print axioms CoreWhoRunsOut.tail_agree_or_gap_positive_summable
#print axioms CoreWhoRunsOut.come_back_often_own_capital
#print axioms CoreWhoRunsOut.worth_le_ge_le
#print axioms CoreWhoRunsOut.worth_le_ge_le_witness
#print axioms CoreWhoRunsOut.worth_le_ge_le_NEGATIVE_ge_only
#print axioms CoreWhoRunsOut.side_of_ge_le
#print axioms CoreWhoRunsOut.carried_out_le_of_ge_le_both
#print axioms CoreWhoRunsOut.carried_out_le_of_ge_le_both_witness
#print axioms CoreWhoRunsOut.next_le_le_ge
#print axioms CoreWhoRunsOut.next_le_le_ge_witness
#print axioms CoreWhoRunsOut.next_le_counterexample_of_returns
#print axioms CoreWhoRunsOut.next_le_ge_le_NEGATIVE
#print axioms CoreWhoRunsOut.next_le_NEGATIVE_smaller_side
#print axioms CoreWhoRunsOut.next_le_NEGATIVE_larger_side
#print axioms CoreWhoRunsOut.come_back_segment_sigma_nonpos
#print axioms CoreWhoRunsOut.come_back_segment_sigma_witness
#print axioms CoreWhoRunsOut.come_back_segment_sigma_NEGATIVE_accounts
