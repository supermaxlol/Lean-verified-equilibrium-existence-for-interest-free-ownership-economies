/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopFixedLoan
import CompleteLoopBorrowSmall

/-!
# Fixed loans with shocks, and somebody owing

`CompleteLoopFixedLoan` leaves one case open in words: with real shocks, an equilibrium in
which somebody does owe at a fixed interest. Its `price_supports` prices a core equilibrium
so that nobody trades. Its `claims_to_fixed` turns a loan in claims into a fixed loan when
the return of the next date is known one date ahead. Its `fixed_witness` has somebody owing
with no shocks, from `CompleteLoopLoansUsed.loans_used`. `CompleteLoopBorrowSmall.small_limits_used`
has somebody owing at small claim limits, also with no shocks.

This file does the following.

## PROVED

- `trade_supports_alloc` and `trade_supports_quiet`: a general support theorem for a trade
  that is not zero. The claims plan is best given the income after the loans in force.
  At each node either a safe unit is worth the price `q` to the household
  (`worthX = q`, the lender and the borrower who is not at the limit), or the household
  is at its borrower limit `q * d = -s` and a safe unit is worth no more than the price.
  Then the allocation is an allocation with fixed loans, and with quiet ballots a vote
  equilibrium. The proof is `CompleteLoopFixedLoan.loan_bound` applied to the change
  `e - d` from the loans in force, not to the loans themselves. This is a support
  theorem, not an existence theorem: the traded allocation and its worths are given.
- `claims_best_of_euler`: the claims-side step used in the witness. At a known return
  `R`, a claims plan whose Euler bracket is zero, or negative at the borrower limit,
  is a best plan, when the terminal term vanishes.
- `claims_best_of_euler_varying`: the same step with no return known one date ahead.
  The return at each child node enters the bracket at that child,
  `∑ t, muY (ich n t) * r (ich n t) - muY n`, at any given income. A claims plan
  whose bracket is zero, or negative at its lower limit, is a best plan there when
  the terminal term vanishes. `trade_supports_quiet_of_euler_varying` composes it
  with `trade_supports_quiet`: a traded allocation meeting the worth condition and
  this bracket condition is a vote equilibrium with fixed loans, whatever the return
  does between shocks. Finding such an allocation in general is the step that remains
  open below; checking one is not.
- `no_gainX_of_weighted_nonpos` and `trade_supports_moving_of_euler_varying`:
  the same support theorem with ballots that move incomes. A named household
  in every decisive coalition, whose income change under each ballot weighs
  to no more than any positive amount at all large depths at the marginal
  utility weights of the meals in force, does not gain from that ballot, by
  `loan_bound` applied to the change of loans and the change of income
  together. So no decisive coalition gains. The ballot may move everybody
  else's income, and may move the blocker's income down. This is a support
  theorem, not an existence theorem: the allocation, the blocker and the
  sign are given, and a ballot under which the blocker's weighted income
  rises is not covered. `split_at_lower_of_blocker` is the exact boundary:
  with a decisive singleton blocker whose labour part is below its claims
  part, at a node with positive levy and output, the split in force in any
  such equilibrium is the lower bound of the ballot, since lowering it a
  little would raise the blocker's income (`split_below_NEGATIVE`) and the
  blocker alone would gain (`split_gainX`). `split_at_upper_of_blocker` is
  the same statement the other way, for a blocker whose labour part is
  above its claims part. `trade_supports_moving_of_blocker_set` needs no
  single blocker: every decisive coalition meets a named set `B` and
  every member of `B` has weighted income change never positive in the
  limit under each ballot. `weighted_nonpos_of_pointwise` and
  `split_weighted_nonpos_of_rising` give that sign when a ballot never
  raises the household's income at any node, in particular a rising
  split for a claims-heavy household. With a decisive blocker on each
  side the ballot has one value only
  (`split_ballot_singleton_of_two_blockers_NEGATIVE`).
  `yInv_sub` is the same exact account for an investment ballot: at the
  ballot node income moves by the claims part times the fall in
  investment, at a child by the income change from the capacity carried
  out, and nowhere else (`yInv_sub_eq_zero`). Below the share in force a
  claims holder gains income at the ballot node (`inv_below_NEGATIVE`),
  the investment analogue of `split_below_NEGATIVE`; whether that
  outweighs the children is the weighted condition, still open.
  `trade_supports_moving_of_pointwise_blocker_set` replaces the weighted
  sign by the pointwise sign for the blocking set, which by the two
  locality statements is a check at the ballot node, and its children
  for investment, only. `inv_weighted_eq` makes the investment check
  exact and finite on both sides of the share in force: at every large
  depth the weighted sum is `invWeighted`, the node term weighed plus
  the child terms weighed, by `CompleteLoopVoteTreeCut.dsum_two` and
  the locality `yInv_sub_eq_zero`. So below the share in force, where a
  claims holder gains income at the node (`inv_below_NEGATIVE`), it is
  blocked exactly when the children outweigh the node, weighed:
  `inv_weighted_nonpos_of_finite` gives the weighted condition from the
  finite sign, `inv_weighted_pos_NEGATIVE` shows a positive finite sum
  fails it, and `trade_supports_moving_of_inv_finite_blocker_set`
  composes the finite sign with the blocking set. Finding the
  allocation, blocking set and signs from primitives alone remains
  OPEN below.
- `inv_gain_of_pos` and `moves_of_invGain_pos`: the positive-gain side
  of a two-sided investment ballot, in exact form. `invGain` is the
  finite utility change keeping the claims and loans in force: the node
  term of `yInv_sub_at_node` and the child terms of `yInv_sub`, in
  utility, nowhere else (`yInv_sub_eq_zero`). If it is positive and the
  meals keeping the plan under the ballot are positive, the household
  gains (`gain_keepX`), so a decisive coalition whose members all have
  positive `invGain` carries the ballot. Read the other way, in a vote
  equilibrium some member of every decisive coalition has `invGain` at
  most zero at every ballot (`exists_invGain_nonpos_of_decisive`), and a
  decisive blocker has it at most zero on both sides of the share in
  force (`invGain_nonpos_of_blocker`); the boundary is attained at the
  share in force (`invGain_self`). Concavity bounds the exact gain by
  the weighted sum, `invGain ≤ invWeighted`
  (`invGain_le_invWeighted`, by
  `CrraGeneralSigma.crra_supergradient_general`), so a positive exact
  gain needs a positive weighted sum
  (`pos_invWeighted_of_invGain_pos`) and a nonpositive weighted sum
  blocks every rival plan as well as the plan in force. The weighted
  sign is not the exact boundary for a gain: a positive weighted sum
  with a negative exact gain exists in numbers
  (`invWeighted_pos_not_gain_NEGATIVE`). What remains OPEN is a gain
  with a rival plan where `invGain` is at most zero, and finding the
  allocation, coalition and signs from primitives alone.
- `owe_necessary` and `lend_necessary`: exact necessary conditions for
  somebody to owe or lend in any allocation with fixed loans, with no
  tuned numbers. Where a household owes, another household lends at the
  same node (`exists_lender_of_owe`, loans clearing), its borrower limit
  there is positive, financing is open there, and what is due is at most
  its pay at every shock. `exists_owe_of_support` is the sufficient side
  as an existence claim: the support data of
  `trade_supports_moving_of_inv_finite_blocker_set` with one loan negative
  gives a vote equilibrium in which that household owes.
  `necessary_conditions_sharp_witness` checks every necessary condition
  in the repeated-shocks witness, where patience differs and the worker
  owes at every node, so none of them can be strengthened away in
  general. Necessary and sufficient do not meet: finding the support
  data from primitives alone remains OPEN below.
  `worth_dispersion_of_support` adds the price side of support data:
  with nonnegative limits, a lender values a safe unit at exactly the
  price and a borrower at no more, so the price lies between borrower
  and lender worths; off its limit every household values it at the
  price (`worth_eq_of_not_at_limit`), and the repeated-shocks witness
  meets both halves at every node
  (`worth_dispersion_sharp_witness`).
- `worth_condition_of_best`: the worth condition of the support theorems
  is necessary, derived from best plans and not given. Moving one loan a
  little at an open node (`loanPerturb`, `worth_slope_nonpos_of_best`)
  changes the meals at that node and its children and nowhere else, and
  the slope of that finite sum against `AllocX.best` gives
  `worthX ≤ q` for every household (`worth_le_of_best`) and
  `worthX = q` off the borrower limit
  (`worth_eq_of_best_of_not_at_limit`). So in any allocation a lender
  with a nonnegative limit values a safe unit at exactly the price and a
  borrower at no more (`worth_dispersion_of_alloc`,
  `owe_worth_necessary`), and where somebody lends the price is the
  maximum worth over all households (`price_eq_sup_worth_of_lend`, met
  in the repeated-shocks witness,
  `price_eq_sup_worth_sharp_witness`). Necessary and sufficient now
  agree on the worth condition. They do not yet meet overall: finding
  the allocation, price, bracket and blocker data from primitives alone
  remains OPEN below.
- `bracket_condition_of_best`: the Euler bracket condition of the support
  theorems is necessary, derived from best plans and not given. Moving
  the claims carried out of an open node a little (`claimsPerturb`,
  `bracket_slope_nonpos_of_best`) changes the meals at that node and its
  children and nowhere else, and the slope of that finite sum against
  `AllocX.best` gives `bracketX ≤ 0` for every household
  (`bracket_le_of_best`) and `bracketX = 0` where the household carries
  positive claims out and no child cap is tight
  (`bracket_eq_of_best_of_slack`). So with no tight child cap the exact
  `heuler` hypothesis of `trade_supports_quiet_of_euler_varying` is what
  best plans already say (`euler_condition_of_best_of_slack`), and the
  repeated-shocks witness meets the condition at every node
  (`bracket_condition_sharp_witness`). Necessary and sufficient now
  agree on the worth condition and, away from a tight child cap, on the
  bracket. They do not yet meet overall: finding the allocation, price,
  clearing, terminal and blocker data from primitives alone remains
  OPEN below.
- `support_conditions_of_best` and `owe_support_necessary`: the worth
  and bracket conditions together are necessary at an open node, and
  where somebody owes the lender and borrower both meet them, with the
  positive limit, open financing and due at most pay of
  `owe_necessary`. The repeated-shocks witness meets both conditions at
  every node (`support_conditions_sharp_witness`).
- `fixed_differing_return_witness`: yearly numbers on the `Bool` tree in which the
  return on claims differs between the two shocks and somebody still owes at a fixed
  interest. The levy is `0` after the good shock at the second date, `1/50` after the
  bad shock, and `1/100` at every other node; the split of the levy is fixed at a
  half. So the return is `25/24` after the good shock and `2569/2475` after the bad
  shock, and `41177/39600` at every other node. Patience is `39600/41177`, the
  reciprocal of that last return, against `17/20`. The worker's part of labour at the
  second date is a half after the good shock and `29/61` after the bad shock, chosen
  so the lender's income at the second date is the same after either shock. The
  lender holds all claims and lends at every node, its meal is the same at every
  node, and a safe unit is worth exactly the price to it. The worker holds no claims,
  owes a fixed amount due after the first date whichever shock comes, owes at every
  later node, is at its borrower limit at every node, and a safe unit is worth less
  than the price to it. Its meal at the second date is higher after the good shock
  by `Y/100` and lower after the bad shock by `Y/100` than at every other node,
  where `Y` is output. Votes are quiet: the split ballot is the single value a half
  and there is compute to spare, so no ballot moves anybody's income. This is not
  `claims_to_fixed`: no fixed payment is the loan in claims at both shocks
  (`return_differ_NEGATIVE`). The fixed loan and the claims are held side by side,
  and the bracket above is what makes the claims plan best.
- `fixed_repeated_shocks_witness`: the differing-return economy with the
  shock repeated at every date. The levy is `0` after a good shock and `1/50`
  after a bad shock at every date after the first, labour parts are a half
  for the worker after a good shock and `29/61` after a bad shock, so the
  return is `25/24` after a good shock and `2569/2475` after a bad shock at
  every date, and the worker's pay is `31Y/100` against `29Y/100`. The amount
  due on the fixed loan is the same `117Y/800` at every node, whichever shock
  comes, the worker is at its borrower limit at every node, the lender holds
  all claims, lends at every node and eats the same meal at every node, and
  the worker's meal moves by `Y/100` with the latest shock at every date.
  At every node no one fixed payment is a loan in claims at both shocks.
  The split ballot runs from a half to one with a half in force, so it moves
  incomes: raising the split at a node moves income from the lender to the
  worker, by the exact amounts in the statement, `Y/800` to the worker at
  the first date under a ballot of one. The worker has no votes, every
  decisive coalition contains the lender, and the lender's weighted income
  change is never positive, so no decisive coalition gains. The investment
  ballot is quiet, as above.
- `fixed_shocks_witness`: yearly numbers on the `Bool` tree. The two households differ
  in patience, `24/25` and `47/50`. At the first date the worker earns a quarter of all
  wages. At the second date its part is `2/5` after the bad shock and `3/5` after the
  good shock, and a half from then on. The return on claims is `25/24` at every node,
  so it is known one date ahead, and `claims_to_fixed` applies. The worker owes at
  every node, the other household lends at every node, the lender has `worthX = 24/25`
  at every node, and the worker is at its borrower limit at every node with
  `worthX ≤ 24/25`. Votes hold by `quiet_votes`: the split is fixed and there is
  compute to spare, so no ballot moves anybody's income.

## NEGATIVE

- `return_differ_NEGATIVE`: `CompleteLoopFixedLoan.differ_NEGATIVE` at the witness
  return. If the return on claims differed between the two shocks, no one fixed
  payment would be the loan in claims at both. Neither witness claims otherwise:
  the fixed loan is not a loan in claims in disguise, at the second date in
  `fixed_differing_return_witness` and at every date in
  `fixed_repeated_shocks_witness`.
- `limit_zero_no_trade`: with the limit zero nobody lends or owes, by
  `CompleteLoopFixedLoan.limit_zero`. The witness debt is really used.
- `CompleteLoopFixedLoan.default_NEGATIVE`, cited here. Drop only that loans
  are safe and a household that owes all it may can reach a shock at which it cannot pay.
- `split_below_NEGATIVE`: drop only that the split ballot does not go below
  the split in force. At a node with a positive levy and positive output, a
  household whose part of labour is below its part of the claims brought in
  then has strictly more income. In the repeated-shocks witness that is the
  lender, who holds all the claims and blocks every ballot, so the lower
  bound of its ballot is essential and the sign in the blocker argument
  really flips. With that blocker decisive alone, no interior split is an
  equilibrium at all (`split_at_lower_of_blocker`).
- `inv_weighted_pos_NEGATIVE`: drop only that the finite weighted sum of
  an investment ballot is nonpositive. If `invWeighted` is positive the
  weighted condition fails at every large depth, since the weighted sum
  is the finite sum itself (`inv_weighted_eq`). The finite sign is the
  exact boundary of the weighted argument for a two-sided investment
  ballot. It does not by itself show a gain.
- `invWeighted_pos_not_gain_NEGATIVE`: drop only that the exact finite
  gain `invGain` is positive, and keep the weighted sum positive.
  Numbers at curvature `2` with income changes `3/5` at the node and
  `-1/2` at a child then have a positive weighted sum and a negative
  exact utility change, so the weighted sign alone does not show a gain
  keeping the plan in force, and the gap in
  `invGain_le_invWeighted` is real. Arithmetic boundary, not an economy.
- `differing_patience_no_owe_NEGATIVE`: drop only that the borrower
  limit is somewhere positive. With the limit zero everywhere nobody
  owes (`limit_zero_no_trade`), however much patience differs. Differing
  patience alone does not make somebody owe; a positive safe limit is
  part of what general existence from primitives has to supply.
- `single_no_owe_NEGATIVE`: drop only that there is another household.
  One household never owes or lends, however positive its safe limit,
  since loans add up to zero and somebody owing needs somebody else
  lending (`exists_lender_of_owe`). At least two households is part of
  what general existence from primitives has to supply.
- `shut_no_owe_NEGATIVE`: drop only that financing is open somewhere.
  With `kap` zero at every node no loan is made anywhere, however much
  patience differs and however positive the limits are. An open node is
  part of what general existence from primitives has to supply.
- `worth_lender_drop_nonneg_NEGATIVE`: drop only that limits are
  nonnegative in `worth_dispersion_of_support`. A lender can then meet
  the at-limit half of the worth condition with worth below the price,
  so that conclusion really uses the nonnegative limit.
- `bracket_eq_drop_slack_NEGATIVE`: drop only that no child cap is tight
  in `bracket_eq_of_best_of_slack`. A child holding exactly at its cap
  against the claims brought in, with a strictly negative bracket, then
  meets the bracket condition through its tight-child half, so that half
  cannot be strengthened to equality. Arithmetic boundary, not an
  economy.
- `bracket_le_drop_open_NEGATIVE`: drop only that financing is open in
  `bracket_le_of_best`. At a closed node with claims exactly at the cap
  a strictly positive bracket is not ruled out by the slope, since
  carrying more claims is blocked. Arithmetic boundary, not an economy.
- `worth_eq_drop_not_at_limit_NEGATIVE`: drop only that the household is
  off its borrower limit in `worth_eq_of_best_of_not_at_limit`. A loan
  at the limit with worth strictly below the price then meets the worth
  condition through its at-limit half, so that half cannot be
  strengthened to equality. Arithmetic boundary, not an economy.

## Where every quantity is paid for

- Goods lent and borrowed at a node cancel: `d 0 n + d 1 n = 0`, so the goods paid out
  for loans, `-q * d 0 n - q * d 1 n`, sum to zero. CANCELS.
- What is due at the next node cancels in the same way, at each shock, because the
  payment is fixed. CANCELS.
- Claims held after the loans sum to capital: the lender holds `K`, the worker holds
  none, and the claims plans before the loans sum to `K`. PAID, by capital.
- Meals sum to `K / 24 + w`: the return on the capital brought in, plus all wages,
  less the capital carried out. Labour parts sum to one at every node, shocks
  included. PAID, by output and wages.
- The worker's due at a node is at most its pay there, since the limit is safe.
  PAID, by wages at that shock. What the lender receives is what the worker pays.
- The worker's limit is set node by node at exactly what it owes, `s 1 n = -p 1 n`
  in claims. That is a given limit that binds everywhere, not a limit derived from
  anything. The lender may not borrow at all, `s 0 n = 0`. Named here, not hidden.
- In the differing-return witness the return difference is paid for, not insured
  away for free. After the good shock capital income is higher by `Y/100` than after
  the bad shock and all wages are higher by `Y/100`, so meals together are higher by
  `2Y/100`: the levy there is `0` against `1/50` of output. The lender's pay for work
  is lower by `Y/100` after the good shock, which CANCELS its higher capital income
  and leaves its meal unchanged. The worker's pay is higher by `2Y/100` after the
  good shock, which PAID for its meal being higher by `2Y/100` there. The amount due
  on the fixed loan is the same after either shock, so the loan itself carries none
  of the difference. The worker's limit is again set at exactly what it owes at
  every node, a given limit that binds everywhere. The levy and labour parts at the
  second date are given numbers of that economy, chosen so these sums hold; they are
  not derived from anything. Named here, not hidden.
- In the repeated-shocks witness the same payment is made at every date. After
  a good shock capital income is higher by `Y/100` and all wages are higher by
  `Y/100` than after a bad shock, so meals together are higher by `2Y/100`:
  the levy there is `0` against `1/50` of output, at every date. The lender's
  pay for work is lower by `Y/100` after a good shock, which CANCELS its higher
  capital income and leaves its meal unchanged. The worker's pay is higher by
  `2Y/100` after a good shock, which PAID for its meal being higher by
  `2Y/100` there. The amount due, `117Y/800`, is the same at every node, so
  the loan carries none of the difference; it is the gap between the lender's
  first-date income before loans and its income after either shock, which is
  what makes its meal the same at the first date as at every later date. The
  worker's limit is set at exactly what it owes at every node, a given limit
  that binds everywhere. The levy and labour parts are given numbers of that
  economy, chosen so these sums hold; they are not derived from anything.
  Named here, not hidden.
- The income a rising split ballot moves in the repeated-shocks witness is
  paid for at the same node. The worker's gain there is
  `(τ - 1/2) * repLam n * Y * repLab 1 n` and the lender's change is
  `(τ - 1/2) * repLam n * Y * (repLab 0 n - 1)`, and labour parts add up to
  one, so the two changes sum to zero. CANCELS. No meal, claim or loan in
  force changes: this is the ballot's income change, weighed in
  `no_gainX_of_weighted_nonpos`, not a payment made in the equilibrium.
- The income an investment ballot moves is paid for across its two dates.
  At the ballot node the owners of claims pay for the investment made
  there, in their claims parts (`yInv_sub_at_node`): a ballot below the
  share in force hands that payment back at the node. At each child the
  income change is the change in output and rent income from the
  capacity carried out (`yInv_sub`), which is that same investment
  arriving as capacity. PAID, by the investment not made at the node
  against the capacity not carried to the children. `invWeighted` only
  weighs those two dated changes at marginal utility; it creates no
  goods. A child income gain with no investment paid for at the node is
  NOWHERE in this file. `invGain` weighs the same two dated changes in
  exact utility and creates no goods either: the meal at the node moves
  by the investment not made there, PAID by the claims holders, and the
  meals at the children move by the capacity not carried out, PAID by
  that same investment. A utility gain with no income change at the
  node or its children is NOWHERE in this file.
- A payment that insured the worker against a return that differs by shock, with no
  levy, wage or labour difference paying for it, is NOWHERE in this file.
- In `owe_necessary` nothing is received from nowhere. The goods a
  borrower gets at a node are the goods another household lends there,
  since loans add up to zero. CANCELS. What is due at the next date is
  at most the borrower pay at every shock, by safety and the limit.
  PAID, by wages at that shock. A due above pay at some shock, paid by
  a new loan or by nobody, is NOWHERE in this file.
- In `worth_slope_nonpos_of_best` the moved loan is a rival plan of one
  household at the given price, not a new allocation. Moving it by
  `δ * t` at a node pays `q n * (δ * t)` more goods at that node and
  receives `δ * t` more at the child node that occurs, whichever shock
  comes. PAID at the node, received at that child. No meal, claim or
  loan in force changes, and no counterparty is created: the slope only
  weighs those two dated changes at marginal utility. A child receipt
  with no payment at the node is NOWHERE in this file.
- In `bracket_slope_nonpos_of_best` the moved claims are a rival plan of
  one household, not a new allocation. Carrying `δ * t` more claims out
  of a node pays `δ * t` more goods at that node and receives
  `r (ich n u) * (δ * t)` more at the child node that occurs, at that
  child's return. PAID at the node, received at that child. No meal,
  claim or loan in force changes, and no counterparty is created: the
  slope only weighs those two dated changes at marginal utility. A child
  receipt with no payment at the node is NOWHERE in this file.

## Limits

- Existence in general, from differing patience alone, is **OPEN**. The support
  theorems take the traded allocation as given, and the
  witnesses are two economies with tuned numbers. The worth condition
  and, away from a tight child cap, the bracket condition are
  no longer part of what is given: both are necessary in any allocation
  (`worth_condition_of_best`, `bracket_condition_of_best`) and sufficient
  as part of the support data (`exists_owe_of_support`). The exact
  missing step is finding, from primitives alone, a price and an
  allocation meeting the worth condition, the varying-return bracket
  condition, safety, clearing and the terminal terms together. No counterexample is claimed: the
  differing-return witness shows
  the conditions can hold with a return that differs by shock, in one economy.
  Differing patience alone cannot be the whole hypothesis:
  `differing_patience_no_owe_NEGATIVE` shows nobody owes at a zero limit
  however much patience differs, so a positive safe limit is part of the
  missing step, not a detail. The necessary side is now exact
  (`owe_necessary`): another household lending at the node, a positive
  limit there, financing open there, and the due at most pay at every
  shock, with `single_no_owe_NEGATIVE` and `shut_no_owe_NEGATIVE`
  dropping the second household and the open node, and with the worth
  side exact (`owe_worth_necessary`, `price_eq_sup_worth_of_lend`).
  The sufficient side is the support data (`exists_owe_of_support`).
  The two sides agree on worths and, away from a tight child cap, on
  brackets, and do not yet meet overall, and
  closing that gap from primitives alone is the OPEN step.
- Existence with ballots that move incomes in general is **OPEN**, as in
  `CompleteLoopFixedLoan`. What is shown is narrower and exact: a support
  theorem when a named household is in every decisive coalition and its
  weighted income change under each ballot is never positive in the limit,
  and one economy, `fixed_repeated_shocks_witness`, where somebody owes at a
  fixed interest, the return differs by shock at every date, and the split
  ballot moves incomes from the lender to the worker. Still OPEN: a ballot
  that can move both ways from an interior split with no decisive blocker
  (with one, the split in force is at its bound, by
  `split_at_lower_of_blocker`; with one on each side the ballot is a
  single value), a ballot under which every member of every decisive
  coalition has weighted income rising, an investment ballot that moves incomes
  in the witness (there is compute to spare there), and finding the
  allocation, blocker and sign from primitives alone. For investment the
  sign itself is no longer the open part: it is the finite sign of
  `invWeighted`, exact on both sides of the share in force
  (`inv_weighted_eq`, `inv_weighted_pos_NEGATIVE`), and the exact gain
  keeping the plan in force is the finite utility sum `invGain`: a
  decisive coalition whose members all have positive `invGain` carries
  the ballot (`moves_of_invGain_pos`), some member of every decisive
  coalition has `invGain` at most zero in equilibrium
  (`exists_invGain_nonpos_of_decisive`), and `invGain ≤ invWeighted`
  with a real gap (`invGain_le_invWeighted`,
  `invWeighted_pos_not_gain_NEGATIVE`). What remains open is
  an economy, found from primitives, in which that sign is nonpositive
  for a blocking set at every ballot while somebody owes, and a gain
  with a rival plan where `invGain` is at most zero. In the
  differing-return witness the split ballot is still the single value a half
  at every node.
- Repeated shocks are shown only in the tuned economy of
  `fixed_repeated_shocks_witness`: the levy and labour parts depend only on
  the latest shock, the split ballot can only rise from a half, and the
  worker's limit binds
  everywhere. A return that differs by shock at every date in an economy
  found from primitives alone is part of the general existence step above,
  and remains OPEN.
- Not claimed: that a fixed interest is allowed or good, or better or worse than
  sharing. This file is beside the core, as `CompleteLoopFixedLoan` is.
-/

namespace CompleteLoopFixedLoanShocks

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse
  CrraGeneralSigma CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange
  CompleteLoopVoteTreeCut
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq dat dat_succ dsum_eq)
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopVoteMarket
  CompleteLoopRationed CompleteLoopWitness CompleteLoopLongShare
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever
  CompleteLoopBorrowZero CompleteLoopFixedLoan CompleteLoopBorrowSmall CompleteLoopLoansUsed
  CompleteLoopLongShareWorkers CompleteLoopOneOutcome
open CompleteLoopTreeRangeWitness (scarceP)
open CompleteLoopCapitalRange (ordP)
open CompleteLoopRationed (capTot capTot_pos)
open CompleteLoopVoteMarket (fixedL)

universe u

/-! ## A price at which somebody trades -/

section Support

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable [Fintype S] (W : VInf S I κ J) (s : I → IHist S → ℝ) (c : ℝ) (q : IHist S → ℝ)
  (z : Plan (IHist S)) (a d : I → IHist S → ℝ)

/-- Marginal utility weights at the meals eaten with the loans `d` in force. -/
noncomputable def muX (j : I) (n : IHist S) : ℝ :=
  (W.house c).π j n
    * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (-W.σ j)

/-- What a safe unit at the next date is worth to `j` at `n`, in goods now, at the
meals eaten with the loans in force. With no loans this is `CompleteLoopFixedLoan.worth`. -/
noncomputable def worthX (j : I) (n : IHist S) : ℝ :=
  (∑ t, muX W c q z a d j (ich n t)) / muX W c q z a d j n

/-- Income at a node covers the most that can be due there on a rival loan, and the
goods lent there in the allocation in force. This is the safety the change of loans
needs at the last date of a finite sum. -/
def SafeD : Prop :=
  ∀ j n, q n * d j n + bef (itree S) (fun i m => s i m / q m) j n ≤ W.y c z j n

/-- Marginal utility weights at the meals eaten with no loans. -/
noncomputable def muC (j : I) (n : IHist S) : ℝ :=
  (W.house c).π j n * cN (W.house c) (W.r c z) (W.y c z) j (a j) n ^ (-W.σ j)

variable {W s c q z a d}

/-- Value to a depth, written with true CRRA utility. -/
theorem val_eq_dsum (j : I) {y' : I → IHist S → ℝ} {b : IHist S → ℝ}
    (hb : ∀ n, 0 < cN (W.house c) (W.r c z) y' j b n) (N : ℕ) :
    valN (W.at c z y') 0 j b N
      = dsum N fun n => (W.house c).π j n
          * crraUtility (W.σ j) (cN (W.house c) (W.r c z) y' j b n) :=
  dsum_congr fun n _ => congrArg _ (crraE_eq (hb n))

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- Changing the loans from `d` to `e` is lending the difference on top of the
income after `d`. -/
theorem yF_sub {e : I → IHist S → ℝ} {y : I → IHist S → ℝ} :
    yF q (fun i n => e i n - d i n) (yF q d y) = yF q e y := by
  funext j n
  unfold yF bef
  rcases (itree S).par n with _ | m <;> ring

/-- **A traded allocation is supported at its price (PROVED).** The claims plan of
each household is best given the income after the loans in force. Where financing
is open, either a safe unit is worth the price, or the household is at its borrower
limit and a safe unit is worth no more than the price. Loans are safe, and income
covers the most that can be due plus the goods lent in force (`SafeD`). Then this
is an allocation with fixed loans. The loans `d` may be nonzero at every node.
Existence of such an allocation is not claimed. -/
theorem trade_supports_alloc [Nonempty S] [DecidableEq S] {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hq : ∀ n, 0 < q n) (hsafe : Safe W s c q z) (hsafeD : SafeD W s c q z d)
    (hlim : ∀ j, Limits (W.house c) j (a j)) (hloans : ∀ j, LoanPlan W s q d j)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)
    (hyD : ∀ j n, 0 ≤ yF q d (W.y c z) j n)
    (hr0 : ∀ n, 0 ≤ W.r c z n)
    (hbest0 : ∀ j (b : IHist S → ℝ), Limits (W.house c) j b →
      (∀ n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (W.at c z (yF q d (W.y c z))) 0 j b N
        ≤ valN (W.at c z (yF q d (W.y c z))) 0 j (a j) N + ε)
    (hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (1 - W.σ j))
      atTop (𝓝 Q))
    (hworth : ∀ j n, W.kap n ≠ 0 →
      (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
        ∨ worthX W c q z a d j n = q n)
    (hclear : ∀ n, z n 0 = ∑ j, a j n) (hloans_clear : ∀ n, ∑ j, d j n = 0)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n))
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1) :
    AllocX W s c q z a d := by
  have hπ : ∀ j n, 0 < (W.house c).π j n := fun j n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (ho.pr_pos n)
  have hmu : ∀ j n, 0 < muX W c q z a d j n := fun j n =>
    mul_pos (hπ j n) (Real.rpow_pos_of_pos (hpos j n) _)
  refine
    { price := hq
      safe := hsafe
      limits := hlim
      loans := hloans
      pos := hpos
      best := ?_
      clear := hclear
      loans_clear := hloans_clear
      build := hbuild
      split_mem := hsplit
      share_mem := hshare }
  intro j b e hbl hel hpc ε hε
  obtain ⟨Q, hQj⟩ := hQ j
  have ht := (hQj.const_sub Q).eventually (gt_mem_nhds (show Q - Q < ε by linarith))
  filter_upwards [ht, eventually_ge_atTop 0] with N hN _
  rw [val_eq_dsum j hpc, val_eq_dsum j (hpos j)]
  have hprice : ∀ n, ((∑ t, (W.house c).π j (ich n t)
          * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n t) ^ (-W.σ j))
        - q n * ((W.house c).π j n
          * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (-W.σ j)))
        * (e j n - d j n) ≤ 0 := by
    intro n
    by_cases hk : W.kap n = 0
    · rw [(hel n).2 hk, (hloans j n).2 hk]
      simp
    · have hsum : (∑ t, muX W c q z a d j (ich n t))
          = worthX W c q z a d j n * muX W c q z a d j n := by
        unfold worthX
        rw [div_mul_cancel₀ _ (hmu j n).ne']
      have hgoal : ((∑ t, (W.house c).π j (ich n t)
            * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n t) ^ (-W.σ j))
          - q n * ((W.house c).π j n
            * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (-W.σ j)))
          * (e j n - d j n)
          = muX W c q z a d j n * (worthX W c q z a d j n - q n) * (e j n - d j n) := by
        show ((∑ t, muX W c q z a d j (ich n t)) - q n * muX W c q z a d j n)
            * (e j n - d j n) = _
        rw [hsum]; ring
      rw [hgoal]
      rcases hworth j n hk with ⟨h1, h2⟩ | h1
      · have h3 : 0 ≤ e j n - d j n := by
          have h4 := (hel n).1
          have h5 : q n * (e j n - d j n) ≥ 0 := by linarith
          exact nonneg_of_mul_nonneg_right h5 (hq n)
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hmu j n).le (by linarith)) h3
      · rw [h1, sub_self, mul_zero, zero_mul]
  have hsafe' : ∀ n, -bef (itree S) (fun i m => e i m - d i m) j n
      ≤ yF q d (W.y c z) j n := by
    intro n
    rcases hp : (itree S).par n with _ | m
    · have h1 := hyD j n
      simp only [yF, bef, hp] at h1 ⊢
      linarith
    · simp only [yF, bef, hp]
      have h1 : -e j m ≤ s j m / q m := by
        rw [le_div_iff₀ (hq m)]
        have h2 := (hel m).1
        linarith
      have h3 := hsafeD j n
      simp only [bef, hp] at h3
      linarith
  have hc' : ∀ n, 0 < cN (W.house c) (W.r c z)
      (yF q (fun i m => e i m - d i m) (yF q d (W.y c z))) j b n := by
    intro n
    rw [yF_sub]
    exact hpc n
  have key := loan_bound (E := W.house c) (j := j) (σ := W.σ j) (r := W.r c z) (q := q)
    (y := yF q d (W.y c z)) (y' := yF q d (W.y c z)) (a := a j) (b := b)
    (d := fun i n => e i n - d i n)
    rfl (hb.σ_gt_one j) (hπ j) (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le)
    (sub_nonneg.mpr hb.reg.δ_le_one) hr0 (hyD j) (hlim j) (hpos j)
    (fun b hbl hbp ε hε => by
      filter_upwards [hbest0 j b hbl hbp ε hε] with N hN
      rwa [val_eq_dsum j hbp, val_eq_dsum j (hpos j)] at hN)
    hQj hbl hprice hsafe' hc' N
  have hzero : dsum N (fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (-W.σ j)
      * (yF q d (W.y c z) j n - yF q d (W.y c z) j n)) = 0 := by
    simp [dsum]
  rw [hzero, yF_sub] at key
  linarith

/-- **A traded allocation with quiet ballots is a vote equilibrium (PROVED).**
All hypotheses of `trade_supports_alloc`, and no ballot moves anybody's income. -/
theorem trade_supports_quiet [Nonempty S] [DecidableEq S] {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hz : ∀ n, 0 < z n 0)
    (hq : ∀ n, 0 < q n) (hsafe : Safe W s c q z) (hsafeD : SafeD W s c q z d)
    (hlim : ∀ j, Limits (W.house c) j (a j)) (hloans : ∀ j, LoanPlan W s q d j)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)
    (hyD : ∀ j n, 0 ≤ yF q d (W.y c z) j n)
    (hr0 : ∀ n, 0 ≤ W.r c z n)
    (hbest0 : ∀ j (b : IHist S → ℝ), Limits (W.house c) j b →
      (∀ n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (W.at c z (yF q d (W.y c z))) 0 j b N
        ≤ valN (W.at c z (yF q d (W.y c z))) 0 j (a j) N + ε)
    (hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (1 - W.σ j))
      atTop (𝓝 Q))
    (hworth : ∀ j n, W.kap n ≠ 0 →
      (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
        ∨ worthX W c q z a d j n = q n)
    (hclear : ∀ n, z n 0 = ∑ j, a j n) (hloans_clear : ∀ n, ∑ j, d j n = 0)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n))
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1)
    (h1 : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
      ySplit (W.full c) plain z a n τ = W.y c z)
    (h2 : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, yInv (W.full c) plain z a n θ = W.y c z) :
    VoteEqX W s c q z a d :=
  quiet_votes hb hz
    (trade_supports_alloc hb ho hq hsafe hsafeD hlim hloans hpos hyD hr0 hbest0 hQ
      hworth hclear hloans_clear hbuild hsplit hshare) h1 h2

/-- With no loans, `worthX` is the `worth` of `price_supports`. That theorem is the
zero-trade case: the price is at least what a safe unit is worth to each household,
and just that for who may owe, and nobody trades. Somebody owing needs the other
case of `trade_supports_alloc`, worth below the price at the borrower limit, or
worth equal to the price with a loan that is not zero. -/
theorem worthX_zero (j : I) (n : IHist S) :
    worthX W c q z a (fun _ _ => 0) j n = worth W c z a j n := by
  unfold worthX muX worth
  rw [yF_none]
  rfl

/-- **NEGATIVE: with the limit zero nobody trades (PROVED).** -/
theorem limit_zero_no_trade (h : AllocX W (fun _ _ => 0) c q z a d) : d = fun _ _ => 0 := by
  funext j n
  exact limit_zero h j n

/-- **NEGATIVE: a differing return is not a fixed payment (PROVED).** If claims
bring `r₁` at one shock and `r₂ ≠ r₁` at another, no fixed payment equals what a
loan of claims `x ≠ 0` pays at both. -/
theorem return_differ_NEGATIVE {r₁ r₂ x : ℝ} (hr : r₁ ≠ r₂) (hx : x ≠ 0) :
    ¬ ∃ d : ℝ, d = r₁ * x ∧ d = r₂ * x :=
  differ_NEGATIVE hr hx

end Support

/-! ## Best plans in claims, from the Euler bracket -/

section Euler

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable [Fintype S] {W : VInf S I κ J} {s : I → IHist S → ℝ} {c : ℝ}
  {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- **A claims plan at its Euler bracket is best (PROVED).** The return is the same
`R` at every node. At each node the bracket `R * ∑ t, muC (ich n t) - muC n`,
times any change of claims within the limit, is at most zero: the bracket is zero
for a household inside its limit, and at most zero for a household at its borrower
limit, whose change of claims can only go up. The terminal term vanishes. Then the
plan catches up with every rival plan within the limit. -/
theorem claims_best_of_euler [Nonempty S] {lbar : ℝ} {k : ℕ} {R : ℝ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hr : ∀ n, W.r c z n = R)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n)
    (heuler : ∀ j n (b : ℝ), -s j n ≤ b →
      (R * (∑ t, muC W c z a j (ich n t)) - muC W c z a j n) * (b - a j n) ≤ 0)
    (hterm : ∀ j, Tendsto (fun N => dat N fun n => muC W c z a j n * (a j n + s j n))
      atTop (𝓝 0)) :
    ∀ j (b : IHist S → ℝ), Limits (W.house c) j (fun n => b n + s j n) →
      (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (W.at c z (W.y c z)) 0 j b N
        ≤ valN (W.at c z (W.y c z)) 0 j (a j) N + ε := by
  intro j b hbnd hpc ε hε
  have hπ : ∀ n, 0 < (W.house c).π j n := fun n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (ho.pr_pos n)
  have hmu : ∀ n, 0 < muC W c z a j n := fun n =>
    mul_pos (hπ n) (Real.rpow_pos_of_pos (hpos j n) _)
  have hbnd' : ∀ n, -s j n ≤ b n := fun n => by
    have := (hbnd n).1
    linarith
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 ((hterm j).eventually (gt_mem_nhds hε))
  refine eventually_atTop.2 ⟨M0 + 1, fun N hN => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have htermM : dat M (fun n => muC W c z a j n * (a j n + s j n)) < ε := hM0 M (by omega)
  rw [val_eq_dsum j hpc, val_eq_dsum j (hpos j)]
  set diff : IHist S → ℝ := fun n => b n - a j n with hdiff
  have hsuper : dsum (M + 1) (fun n => (W.house c).π j n
        * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j b n))
      ≤ dsum (M + 1) (fun n => (W.house c).π j n
          * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) n))
        + dsum (M + 1) (fun n => muC W c z a j n
          * (cN (W.house c) (W.r c z) (W.y c z) j b n
            - cN (W.house c) (W.r c z) (W.y c z) j (a j) n)) := by
    have hadd : ∀ f g : IHist S → ℝ, dsum (M + 1) (fun n => f n + g n)
        = dsum (M + 1) f + dsum (M + 1) g := fun f g => by
      unfold dsum; simp only [sum_add_distrib]
    rw [← hadd]
    refine dsum_mono' (fun n => ?_) (M + 1)
    have g := (crra_supergradient_general (by linarith [hb.σ_gt_one j] : (0 : ℝ) < W.σ j)
      (hb.σ_gt_one j).ne' (hpos j n)).2 _ (hpc n)
    have g2 := mul_le_mul_of_nonneg_left g (hπ n).le
    unfold muC
    linarith
  have hcdiff : ∀ n, cN (W.house c) (W.r c z) (W.y c z) j b n
        - cN (W.house c) (W.r c z) (W.y c z) j (a j) n
      = R * bef (itree S) (fun _ m => diff m) j n - diff n := by
    intro n
    have hain : ain (W.house c) j b n - ain (W.house c) j (a j) n
        = bef (itree S) (fun _ m => diff m) j n := by
      unfold ain bef
      rw [show (W.house c).tr.par n = (itree S).par n from rfl]
      rcases (itree S).par n with _ | m <;> simp [hdiff]
    unfold cN
    rw [hr n]
    simp only [hdiff] at hain ⊢
    linear_combination R * hain
  have htele : dsum (M + 1) (fun n => muC W c z a j n
        * (cN (W.house c) (W.r c z) (W.y c z) j b n
          - cN (W.house c) (W.r c z) (W.y c z) j (a j) n))
      = dsum M (fun n => (R * (∑ t, muC W c z a j (ich n t)) - muC W c z a j n) * diff n)
        - dat M (fun n => muC W c z a j n * diff n) := by
    have hsub : ∀ (N : ℕ) (f g : IHist S → ℝ), dsum N (fun n => f n - g n)
        = dsum N f - dsum N g := fun N f g => by
      unfold dsum; simp only [sum_sub_distrib]
    have hmul : ∀ (N : ℕ) (f : IHist S → ℝ), dsum N (fun n => R * f n)
        = R * dsum N f := fun N f => by
      unfold dsum
      rw [Finset.mul_sum]
      exact sum_congr rfl fun t _ => by rw [Finset.mul_sum]
    have e1 : dsum (M + 1) (fun n => muC W c z a j n
          * (cN (W.house c) (W.r c z) (W.y c z) j b n
            - cN (W.house c) (W.r c z) (W.y c z) j (a j) n))
        = R * dsum (M + 1) (fun n => muC W c z a j n
            * bef (itree S) (fun _ m => diff m) j n)
          - dsum (M + 1) (fun n => muC W c z a j n * diff n) := by
      rw [show (fun n => muC W c z a j n
            * (cN (W.house c) (W.r c z) (W.y c z) j b n
              - cN (W.house c) (W.r c z) (W.y c z) j (a j) n))
          = fun n => R * (muC W c z a j n * bef (itree S) (fun _ m => diff m) j n)
            - muC W c z a j n * diff n from
        funext fun n => by rw [hcdiff n]; ring, hsub, hmul]
    have e2 := due_sum (j := j) (muC W c z a j) (fun _ m => diff m) M
    have e3 : dsum (M + 1) (fun n => muC W c z a j n * diff n)
        = dsum M (fun n => muC W c z a j n * diff n)
          + dat M (fun n => muC W c z a j n * diff n) := by
      rw [dsum_eq, dsum_eq, sum_range_succ]
    have e4 : dsum M (fun n => (R * (∑ t, muC W c z a j (ich n t))
          - muC W c z a j n) * diff n)
        = R * dsum M (fun n => (∑ t, muC W c z a j (ich n t)) * diff n)
          - dsum M (fun n => muC W c z a j n * diff n) := by
      rw [show (fun n => (R * (∑ t, muC W c z a j (ich n t)) - muC W c z a j n) * diff n)
          = fun n => R * ((∑ t, muC W c z a j (ich n t)) * diff n)
            - muC W c z a j n * diff n from funext fun n => by ring, hsub, hmul]
    linear_combination e1 + R * e2 - e3 - e4
  have hbracket : dsum M (fun n => (R * (∑ t, muC W c z a j (ich n t))
      - muC W c z a j n) * diff n) ≤ 0 := by
    unfold dsum
    refine sum_nonpos fun t _ => sum_nonpos fun h _ => ?_
    exact heuler j ⟨t, h⟩ (b ⟨t, h⟩) (hbnd' ⟨t, h⟩)
  have hdat : -dat M (fun n => muC W c z a j n * diff n)
      ≤ dat M (fun n => muC W c z a j n * (a j n + s j n)) := by
    unfold dat
    rw [← sum_neg_distrib]
    refine sum_le_sum fun h _ => ?_
    have h1 := mul_le_mul_of_nonneg_left
      (show a j ⟨M, h⟩ - b ⟨M, h⟩ ≤ a j ⟨M, h⟩ + s j ⟨M, h⟩ by
        linarith [hbnd' ⟨M, h⟩]) (hmu ⟨M, h⟩).le
    simp only [hdiff]
    linarith
  linarith [hsuper, htele, hbracket, hdat, htermM]

end Euler

/-! ## Best plans in claims when the return differs by shock -/

section Varying

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable [Fintype S] {W : VInf S I κ J} {s : I → IHist S → ℝ} {c : ℝ}
  {z : Plan (IHist S)} {a : I → IHist S → ℝ} {y' : I → IHist S → ℝ}

/-- Marginal utility weights at the meals eaten at a given income `y'`. With the
income after the loans in force this is `muX`; with the income before loans it
is `muC`. -/
noncomputable def muY (j : I) (n : IHist S) : ℝ :=
  (W.house c).π j n * cN (W.house c) (W.r c z) y' j (a j) n ^ (-W.σ j)

/-- **A claims plan at its Euler bracket is best, at any return (PROVED).** The
return need not be known one date ahead and need not be the same at two shocks:
the return at each child node enters the bracket at that child. At each node the
bracket `∑ t, muY (ich n t) * r (ich n t) - muY n`, times any change of claims
within the lower limit `-s`, is at most zero: the bracket is zero for a household
inside its limit, and at most zero for a household at its limit, whose change of
claims can only go up. The income `y'` is given, so this applies to the income
after fixed loans in force as well as to the income before them. The terminal
term vanishes. Then the plan catches up with every rival plan within the limit.
This is the step `claims_to_fixed` cannot take when the return differs by shock,
and it does not need it to: the claims and the fixed loan are held side by side. -/
theorem claims_best_of_euler_varying [Nonempty S] {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) y' j (a j) n)
    (heuler : ∀ j n (b : ℝ), -s j n ≤ b →
      ((∑ t, muY (W := W) (c := c) (z := z) (y' := y') (a := a) j (ich n t)
          * W.r c z (ich n t))
        - muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n) * (b - a j n) ≤ 0)
    (hterm : ∀ j, Tendsto (fun N => dat N fun n =>
      muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n * (a j n + s j n))
      atTop (𝓝 0)) :
    ∀ j (b : IHist S → ℝ), Limits (W.house c) j (fun n => b n + s j n) →
      (∀ n, 0 < cN (W.house c) (W.r c z) y' j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (W.at c z y') 0 j b N
        ≤ valN (W.at c z y') 0 j (a j) N + ε := by
  intro j b hbnd hpc ε hε
  have hπ : ∀ n, 0 < (W.house c).π j n := fun n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (ho.pr_pos n)
  have hmu : ∀ n, 0 < muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n := fun n =>
    mul_pos (hπ n) (Real.rpow_pos_of_pos (hpos j n) _)
  have hbnd' : ∀ n, -s j n ≤ b n := fun n => by
    have := (hbnd n).1
    linarith
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 ((hterm j).eventually (gt_mem_nhds hε))
  refine eventually_atTop.2 ⟨M0 + 1, fun N hN => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have htermM : dat M (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
      * (a j n + s j n)) < ε := hM0 M (by omega)
  rw [val_eq_dsum j hpc, val_eq_dsum j (hpos j)]
  set diff : IHist S → ℝ := fun n => b n - a j n with hdiff
  have hsuper : dsum (M + 1) (fun n => (W.house c).π j n
        * crraUtility (W.σ j) (cN (W.house c) (W.r c z) y' j b n))
      ≤ dsum (M + 1) (fun n => (W.house c).π j n
          * crraUtility (W.σ j) (cN (W.house c) (W.r c z) y' j (a j) n))
        + dsum (M + 1) (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
          * (cN (W.house c) (W.r c z) y' j b n
            - cN (W.house c) (W.r c z) y' j (a j) n)) := by
    have hadd : ∀ f g : IHist S → ℝ, dsum (M + 1) (fun n => f n + g n)
        = dsum (M + 1) f + dsum (M + 1) g := fun f g => by
      unfold dsum; simp only [sum_add_distrib]
    rw [← hadd]
    refine dsum_mono' (fun n => ?_) (M + 1)
    have g := (crra_supergradient_general (by linarith [hb.σ_gt_one j] : (0 : ℝ) < W.σ j)
      (hb.σ_gt_one j).ne' (hpos j n)).2 _ (hpc n)
    have g2 := mul_le_mul_of_nonneg_left g (hπ n).le
    unfold muY
    linarith
  have hcdiff : ∀ n, cN (W.house c) (W.r c z) y' j b n
        - cN (W.house c) (W.r c z) y' j (a j) n
      = W.r c z n * bef (itree S) (fun _ m => diff m) j n - diff n := by
    intro n
    have hain : ain (W.house c) j b n - ain (W.house c) j (a j) n
        = bef (itree S) (fun _ m => diff m) j n := by
      unfold ain bef
      rw [show (W.house c).tr.par n = (itree S).par n from rfl]
      rcases (itree S).par n with _ | m <;> simp [hdiff]
    unfold cN
    simp only [hdiff] at hain ⊢
    linear_combination W.r c z n * hain
  have htele : dsum (M + 1) (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
        * (cN (W.house c) (W.r c z) y' j b n
          - cN (W.house c) (W.r c z) y' j (a j) n))
      = dsum M (fun n => ((∑ t, muY (W := W) (c := c) (z := z) (y' := y') (a := a) j (ich n t)
            * W.r c z (ich n t))
          - muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n) * diff n)
        - dat M (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
            * diff n) := by
    have hsub : ∀ (N : ℕ) (f g : IHist S → ℝ), dsum N (fun n => f n - g n)
        = dsum N f - dsum N g := fun N f g => by
      unfold dsum; simp only [sum_sub_distrib]
    have e1 : dsum (M + 1) (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
          * (cN (W.house c) (W.r c z) y' j b n
            - cN (W.house c) (W.r c z) y' j (a j) n))
        = dsum (M + 1) (fun n => (muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
              * W.r c z n) * bef (itree S) (fun _ m => diff m) j n)
          - dsum (M + 1) (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
              * diff n) := by
      rw [show (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
            * (cN (W.house c) (W.r c z) y' j b n
              - cN (W.house c) (W.r c z) y' j (a j) n))
          = fun n => (muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
                * W.r c z n) * bef (itree S) (fun _ m => diff m) j n
            - muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n * diff n from
        funext fun n => by rw [hcdiff n]; ring, hsub]
    have e2 := due_sum (j := j)
      (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n * W.r c z n)
      (fun _ m => diff m) M
    have e3 : dsum (M + 1) (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
          * diff n)
        = dsum M (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n * diff n)
          + dat M (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
              * diff n) := by
      rw [dsum_eq, dsum_eq, sum_range_succ]
    have e4 : dsum M (fun n => ((∑ t, muY (W := W) (c := c) (z := z) (y' := y') (a := a) j
              (ich n t) * W.r c z (ich n t))
            - muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n) * diff n)
        = dsum M (fun n => (∑ t, muY (W := W) (c := c) (z := z) (y' := y') (a := a) j (ich n t)
              * W.r c z (ich n t)) * diff n)
          - dsum M (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
              * diff n) := by
      rw [show (fun n => ((∑ t, muY (W := W) (c := c) (z := z) (y' := y') (a := a) j (ich n t)
                * W.r c z (ich n t))
              - muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n) * diff n)
          = fun n => (∑ t, muY (W := W) (c := c) (z := z) (y' := y') (a := a) j (ich n t)
                * W.r c z (ich n t)) * diff n
            - muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n * diff n from
        funext fun n => by ring, hsub]
    linear_combination e1 + e2 - e3 - e4
  have hbracket : dsum M (fun n => ((∑ t, muY (W := W) (c := c) (z := z) (y' := y') (a := a) j
          (ich n t) * W.r c z (ich n t))
        - muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n) * diff n) ≤ 0 := by
    unfold dsum
    refine sum_nonpos fun t _ => sum_nonpos fun h _ => ?_
    exact heuler j ⟨t, h⟩ (b ⟨t, h⟩) (hbnd' ⟨t, h⟩)
  have hdat : -dat M (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n * diff n)
      ≤ dat M (fun n => muY (W := W) (c := c) (z := z) (y' := y') (a := a) j n
          * (a j n + s j n)) := by
    unfold dat
    rw [← sum_neg_distrib]
    refine sum_le_sum fun h _ => ?_
    have h1 := mul_le_mul_of_nonneg_left
      (show a j ⟨M, h⟩ - b ⟨M, h⟩ ≤ a j ⟨M, h⟩ + s j ⟨M, h⟩ by
        linarith [hbnd' ⟨M, h⟩]) (hmu ⟨M, h⟩).le
    simp only [hdiff]
    linarith
  linarith [hsuper, htele, hbracket, hdat, htermM]

end Varying

/-! ## A traded allocation supported at any return -/

section VaryingSupport

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable [Fintype S] (W : VInf S I κ J) (s : I → IHist S → ℝ) (c : ℝ) (q : IHist S → ℝ)
  (z : Plan (IHist S)) (a d : I → IHist S → ℝ)

variable {W s c q z a d}

omit [Fintype S] in
/-- At the income after the loans in force, `muY` is `muX`. -/
theorem muY_yF (j : I) (n : IHist S) :
    muY (W := W) (c := c) (z := z) (y' := yF q d (W.y c z)) (a := a) j n
      = muX W c q z a d j n := rfl

/-- **A traded allocation with quiet ballots is a vote equilibrium, at any return
(PROVED).** All hypotheses of `trade_supports_quiet`, except that the claims plan
being best given the income after the loans is replaced by its varying-return
Euler bracket condition and terminal term, at the meals eaten with the loans in
force. No hypothesis says the return is known one date ahead or the same at two
shocks. What is not proved is that such an allocation exists from primitives
alone: that is the open step named in the header. -/
theorem trade_supports_quiet_of_euler_varying [Nonempty S] [DecidableEq S] {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hz : ∀ n, 0 < z n 0)
    (hq : ∀ n, 0 < q n) (hsafe : Safe W s c q z) (hsafeD : SafeD W s c q z d)
    (hlim : ∀ j, Limits (W.house c) j (a j)) (hloans : ∀ j, LoanPlan W s q d j)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)
    (hyD : ∀ j n, 0 ≤ yF q d (W.y c z) j n)
    (hr0 : ∀ n, 0 ≤ W.r c z n)
    (heuler : ∀ j n (b : ℝ), 0 ≤ b →
      ((∑ t, muX W c q z a d j (ich n t) * W.r c z (ich n t)) - muX W c q z a d j n)
        * (b - a j n) ≤ 0)
    (hterm : ∀ j, Tendsto (fun N => dat N fun n => muX W c q z a d j n * a j n)
      atTop (𝓝 0))
    (hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (1 - W.σ j))
      atTop (𝓝 Q))
    (hworth : ∀ j n, W.kap n ≠ 0 →
      (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
        ∨ worthX W c q z a d j n = q n)
    (hclear : ∀ n, z n 0 = ∑ j, a j n) (hloans_clear : ∀ n, ∑ j, d j n = 0)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n))
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1)
    (h1 : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
      ySplit (W.full c) plain z a n τ = W.y c z)
    (h2 : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, yInv (W.full c) plain z a n θ = W.y c z) :
    VoteEqX W s c q z a d := by
  refine trade_supports_quiet hb ho hz hq hsafe hsafeD hlim hloans hpos hyD hr0
    (fun j b hbl hbp ε hε => ?_) hQ hworth hclear hloans_clear hbuild hsplit hshare h1 h2
  have hbest := claims_best_of_euler_varying (W := W) (s := fun _ _ => 0) (c := c) (z := z)
    (a := a) (y' := yF q d (W.y c z)) hb ho hpos
    (fun j n b hbnd => heuler j n b (by simpa using hbnd))
    (fun j => by simpa only [Pi.zero_apply, add_zero, muY_yF] using hterm j) j b (by simpa using hbl) hbp ε hε
  exact hbest

end VaryingSupport

/-! ## Ballots that move incomes, with a blocker -/

section MovingBallots

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable [Fintype S] (W : VInf S I κ J) (s : I → IHist S → ℝ) (c : ℝ) (q : IHist S → ℝ)
  (z : Plan (IHist S)) (a d : I → IHist S → ℝ)

variable {W s c q z a d}

omit [Fintype S] in
/-- What a split ballot does to income at its own node, exactly. The change is
the change in the split, times the levy taken at that node, times the gap
between the household's part of labour and its part of the claims brought in.
A household whose labour part is above its claims part gains income when the
split rises, and loses when it falls. The other household does the opposite,
since labour parts and claims parts each add up to one. -/
theorem ySplit_sub (j : I) (n : IHist S) (τ : ℝ) :
    ySplit (W.full c) plain z a n τ j n - W.y c z j n
      = (τ - z n 2) * ((W.full c).lam n * yN (W.full c) plain z n)
        * ((W.full c).lab j n - xN (W.full c) plain z a n j) := by
  unfold ySplit VInf.y
  rw [ite_eq_left rfl]
  ring

omit [Fintype S] in
/-- A split ballot moves no income away from its own node. -/
theorem ySplit_sub_of_ne {j : I} {n m : IHist S} {τ : ℝ} (hm : m ≠ n) :
    ySplit (W.full c) plain z a n τ j m - W.y c z j m = 0 := by
  unfold ySplit VInf.y
  rw [ite_eq_right hm]
  ring

omit [Fintype S] in
/-- **NEGATIVE: below the split in force, the claims holder gains income
(PROVED).** Drop only that the ballot does not go below the split in force.
At a node with a positive levy and positive output, a household whose part
of labour is below its part of the claims brought in has strictly more
income under the lower split. So the sign that blocks a rising split in
`fixed_repeated_shocks_witness` flips below the split in force: the lower
bound of that ballot is doing real work, and a ballot that can move both
ways from an interior split is not covered by the blocker argument. That
case remains OPEN. -/
theorem split_below_NEGATIVE {j : I} {n : IHist S} {τ : ℝ}
    (hτ : τ < z n 2) (hlam : 0 < (W.full c).lam n)
    (hyN : 0 < yN (W.full c) plain z n)
    (hlab : (W.full c).lab j n < xN (W.full c) plain z a n j) :
    W.y c z j n < ySplit (W.full c) plain z a n τ j n := by
  have h := ySplit_sub (W := W) (c := c) (z := z) (a := a) j n τ
  have hpos : 0 < (τ - z n 2) * ((W.full c).lam n * yN (W.full c) plain z n)
      * ((W.full c).lab j n - xN (W.full c) plain z a n j) :=
    mul_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (sub_neg.mpr hτ) (mul_pos hlam hyN))
      (sub_neg.mpr hlab)
  linarith

/-- **A household whose weighted income does not rise does not gain
(PROVED).** The claims plan of `j0` is best given the income after the loans
in force, and the worth condition of `trade_supports_alloc` holds for `j0`.
The incomes `y'` may differ from the incomes in force: this is a ballot that
moves incomes. If the change in `j0`'s income, weighed by the marginal
utility weights at the meals eaten with the loans in force, adds up to no
more than any positive amount at all large depths, then `j0` has no rival
claims and loan plan that beats its plan in force by a fixed amount at
infinitely many depths. The proof is `CompleteLoopFixedLoan.loan_bound`
applied to the change of loans `e - d` and the change of income `y' - y`
together. The loans in force cancel in the income change, so what is weighed
is exactly the ballot's change in income, no more. -/
theorem no_gainX_of_weighted_nonpos [Nonempty S] [DecidableEq S] {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hq : ∀ n, 0 < q n) (hsafeD : SafeD W s c q z d)
    {j0 : I}
    (hlim : Limits (W.house c) j0 (a j0)) (hloans : LoanPlan W s q d j0)
    (hpos : ∀ n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j0 (a j0) n)
    (hyD : ∀ n, 0 ≤ yF q d (W.y c z) j0 n)
    (hr0 : ∀ n, 0 ≤ W.r c z n)
    (hbest0 : ∀ (b : IHist S → ℝ), Limits (W.house c) j0 b →
      (∀ n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j0 b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (W.at c z (yF q d (W.y c z))) 0 j0 b N
        ≤ valN (W.at c z (yF q d (W.y c z))) 0 j0 (a j0) N + ε)
    (hQ : ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j0 n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j0 (a j0) n ^ (1 - W.σ j0))
      atTop (𝓝 Q))
    (hworth : ∀ n, W.kap n ≠ 0 →
      (worthX W c q z a d j0 n ≤ q n ∧ q n * d j0 n = -s j0 n)
        ∨ worthX W c q z a d j0 n = q n)
    {n : IHist S} {y' : I → IHist S → ℝ}
    (hweighted : ∀ ε > 0, ∀ᶠ N in atTop,
      dsum N (fun m => muX W c q z a d j0 m * (y' j0 m - W.y c z j0 m)) ≤ ε) :
    ¬ GainsX W s c q z a d j0 n y' := by
  rintro ⟨b, e, hbl, hel, -, hpc, η, hη, hfreq⟩
  obtain ⟨Q, hQj⟩ := hQ
  have hπ : ∀ m, 0 < (W.house c).π j0 m := fun m =>
    mul_pos (pow_pos (hb.reg.β_pos j0) _) (ho.pr_pos m)
  have hmu : ∀ m, 0 < muX W c q z a d j0 m := fun m =>
    mul_pos (hπ m) (Real.rpow_pos_of_pos (hpos m) _)
  have ht := (hQj.const_sub Q).eventually
    (gt_mem_nhds (show Q - Q < η / 4 by linarith))
  have hbound : ∀ᶠ N in atTop,
      valN (W.at c z (yF q e y')) 0 j0 b N
        ≤ valN (W.at c z (yF q d (W.y c z))) 0 j0 (a j0) N + η / 2 := by
    filter_upwards [ht, hweighted (η / 4) (by linarith)] with N hN hwN
    rw [val_eq_dsum j0 hpc, val_eq_dsum j0 hpos]
    have hprice : ∀ m, ((∑ t, (W.house c).π j0 (ich m t)
            * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j0 (a j0) (ich m t)
              ^ (-W.σ j0))
          - q m * ((W.house c).π j0 m
            * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j0 (a j0) m
              ^ (-W.σ j0)))
          * (e j0 m - d j0 m) ≤ 0 := by
      intro m
      by_cases hk : W.kap m = 0
      · rw [(hel m).2 hk, (hloans m).2 hk]
        simp
      · have hsum : (∑ t, muX W c q z a d j0 (ich m t))
            = worthX W c q z a d j0 m * muX W c q z a d j0 m := by
          unfold worthX
          rw [div_mul_cancel₀ _ (hmu m).ne']
        have hgoal : ((∑ t, (W.house c).π j0 (ich m t)
              * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j0 (a j0) (ich m t)
                ^ (-W.σ j0))
            - q m * ((W.house c).π j0 m
              * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j0 (a j0) m
                ^ (-W.σ j0)))
            * (e j0 m - d j0 m)
            = muX W c q z a d j0 m * (worthX W c q z a d j0 m - q m)
              * (e j0 m - d j0 m) := by
          show ((∑ t, muX W c q z a d j0 (ich m t))
              - q m * muX W c q z a d j0 m) * (e j0 m - d j0 m) = _
          rw [hsum]; ring
        rw [hgoal]
        rcases hworth m hk with ⟨h1, h2⟩ | h1
        · have h3 : 0 ≤ e j0 m - d j0 m := by
            have h4 := (hel m).1
            have h5 : q m * (e j0 m - d j0 m) ≥ 0 := by linarith
            exact nonneg_of_mul_nonneg_right h5 (hq m)
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (hmu m).le (by linarith)) h3
        · rw [h1, sub_self, mul_zero, zero_mul]
    have hsafe' : ∀ m, -bef (itree S) (fun i t => e i t - d i t) j0 m
        ≤ yF q d (W.y c z) j0 m := by
      intro m
      rcases hp : (itree S).par m with _ | t
      · have h1 := hyD m
        simp only [yF, bef, hp] at h1 ⊢
        linarith
      · simp only [yF, bef, hp]
        have h1 : -e j0 t ≤ s j0 t / q t := by
          rw [le_div_iff₀ (hq t)]
          have h2 := (hel t).1
          linarith
        have h3 := hsafeD j0 m
        simp only [bef, hp] at h3
        linarith
    have hc' : ∀ m, 0 < cN (W.house c) (W.r c z)
        (yF q (fun i t => e i t - d i t) (yF q d y')) j0 b m := by
      intro m
      rw [yF_sub]
      exact hpc m
    have key := loan_bound (E := W.house c) (j := j0) (σ := W.σ j0)
      (r := W.r c z) (q := q)
      (y := yF q d (W.y c z)) (y' := yF q d y') (a := a j0) (b := b)
      (d := fun i m => e i m - d i m)
      rfl (hb.σ_gt_one j0) hπ (mul_nonneg (hb.x0_nonneg j0) hb.reg.K0_pos.le)
      (sub_nonneg.mpr hb.reg.δ_le_one) hr0 hyD hlim hpos
      (fun b hbl hbp ε hε => by
        filter_upwards [hbest0 b hbl hbp ε hε] with N hN
        rwa [val_eq_dsum j0 hbp, val_eq_dsum j0 hpos] at hN)
      hQj hbl hprice hsafe' hc' N
    have hterm_eq : dsum N (fun m => (W.house c).π j0 m
          * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j0 (a j0) m ^ (-W.σ j0)
          * (yF q d y' j0 m - yF q d (W.y c z) j0 m))
        = dsum N (fun m => muX W c q z a d j0 m * (y' j0 m - W.y c z j0 m)) :=
      dsum_congr fun m _ => by unfold muX yF; ring
    rw [yF_sub, hterm_eq] at key
    linarith
  obtain ⟨N, h1, h2⟩ := (hfreq.and_eventually hbound).exists
  linarith

/-- **A traded allocation with ballots that move incomes is a vote
equilibrium, when one household blocks and does not gain (PROVED).** All
hypotheses of `trade_supports_quiet_of_euler_varying`, except that no ballot
is asked to leave incomes alone. In their place: every decisive coalition,
at every node, contains the named household `j0`, and at every split and
investment ballot the weighted change in `j0`'s income, weighed as in
`no_gainX_of_weighted_nonpos`, adds up to no more than any positive amount
at all large depths. Then no decisive coalition gains from either ballot,
because every such coalition contains `j0` and `j0` does not gain. The
ballots may move everybody else's income, and may move `j0`'s income down.
What is not proved is that such an allocation, blocker and sign exist from
primitives alone, or anything about a ballot under which the blocker's
weighted income rises. Both remain OPEN, and `split_below_NEGATIVE` shows
the second is a real boundary, not a gap in the proof. -/
theorem trade_supports_moving_of_euler_varying [Nonempty S] [DecidableEq S]
    {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hq : ∀ n, 0 < q n) (hsafe : Safe W s c q z) (hsafeD : SafeD W s c q z d)
    (hlim : ∀ j, Limits (W.house c) j (a j)) (hloans : ∀ j, LoanPlan W s q d j)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)
    (hyD : ∀ j n, 0 ≤ yF q d (W.y c z) j n)
    (hr0 : ∀ n, 0 ≤ W.r c z n)
    (heuler : ∀ j n (b : ℝ), 0 ≤ b →
      ((∑ t, muX W c q z a d j (ich n t) * W.r c z (ich n t)) - muX W c q z a d j n)
        * (b - a j n) ≤ 0)
    (hterm : ∀ j, Tendsto (fun N => dat N fun n => muX W c q z a d j n * a j n)
      atTop (𝓝 0))
    (hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (1 - W.σ j))
      atTop (𝓝 Q))
    (hworth : ∀ j n, W.kap n ≠ 0 →
      (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
        ∨ worthX W c q z a d j n = q n)
    (hclear : ∀ n, z n 0 = ∑ j, a j n) (hloans_clear : ∀ n, ∑ j, d j n = 0)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n))
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1)
    {j0 : I}
    (hblock : ∀ n (G : Finset I),
      VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
        (W.rl n).quota G → j0 ∈ G)
    (hsplit_weighted : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n), ∀ ε > 0,
      ∀ᶠ N in atTop, dsum N (fun m => muX W c q z a d j0 m
        * (ySplit (W.full c) plain z a n τ j0 m - W.y c z j0 m)) ≤ ε)
    (hinv_weighted : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ ε > 0,
      ∀ᶠ N in atTop, dsum N (fun m => muX W c q z a d j0 m
        * (yInv (W.full c) plain z a n θ j0 m - W.y c z j0 m)) ≤ ε) :
    VoteEqX W s c q z a d := by
  have hbest0 : ∀ j (b : IHist S → ℝ), Limits (W.house c) j b →
      (∀ n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (W.at c z (yF q d (W.y c z))) 0 j b N
        ≤ valN (W.at c z (yF q d (W.y c z))) 0 j (a j) N + ε := by
    intro j b hbl hbp ε hε
    have hbest := claims_best_of_euler_varying (W := W) (s := fun _ _ => 0)
      (c := c) (z := z) (a := a) (y' := yF q d (W.y c z)) hb ho hpos
      (fun j n b hbnd => heuler j n b (by simpa using hbnd))
      (fun j => by simpa only [Pi.zero_apply, add_zero, muY_yF] using hterm j)
      j b (by simpa using hbl) hbp ε hε
    exact hbest
  have hAlloc := trade_supports_alloc hb ho hq hsafe hsafeD hlim hloans hpos hyD
    hr0 hbest0 hQ hworth hclear hloans_clear hbuild hsplit hshare
  refine
    { toAllocX := hAlloc
      split_unbeaten := fun n τ hτ hmove => ?_
      invest_unbeaten := fun n θ hθ hmove => ?_ }
  · obtain ⟨G, hG, hg⟩ := hmove
    exact no_gainX_of_weighted_nonpos hb ho hq hsafeD (hlim j0) (hloans j0)
      (hpos j0) (hyD j0) hr0 (hbest0 j0) (hQ j0) (hworth j0)
      (hsplit_weighted n τ hτ) (hg j0 (hblock n G hG))
  · obtain ⟨G, hG, hg⟩ := hmove
    exact no_gainX_of_weighted_nonpos hb ho hq hsafeD (hlim j0) (hloans j0)
      (hpos j0) (hyD j0) hr0 (hbest0 j0) (hQ j0) (hworth j0)
      (hinv_weighted n θ hθ) (hg j0 (hblock n G hG))

/-- **Who eats more with the same claims and loans gains (PROVED).** Incomes
change before depth `N0`, and the claims and loans in force, kept as they
are, are worth more under the new incomes. This is
`CompleteLoopBorrowZero.gain_keep` with the loans in force kept in both
incomes. -/
theorem gain_keepX (h : AllocX W s c q z a d) {i : I} {n : IHist S}
    {y' : I → IHist S → ℝ} {N0 : ℕ}
    (h0 : ∀ k : IHist S, N0 ≤ k.1 → y' i k = W.y c z i k)
    (hp : ∀ k, 0 < cN (W.house c) (W.r c z) (yF q d y') i (a i) k)
    (hD : dsum N0 (fun k => (W.house c).π i k * crraUtility (W.σ i)
        (cN (W.house c) (W.r c z) (yF q d (W.y c z)) i (a i) k))
      < dsum N0 (fun k => (W.house c).π i k * crraUtility (W.σ i)
        (cN (W.house c) (W.r c z) (yF q d y') i (a i) k))) :
    GainsX W s c q z a d i n y' := by
  refine ⟨a i, d, h.limits i, h.loans i, fun _ _ => ⟨rfl, rfl⟩, hp, _,
    sub_pos.mpr hD, Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop N0] with N hN
  rw [val_eq_dsum i (h.pos i), val_eq_dsum i hp, dsum_split hN, dsum_split hN]
  have h1 : dIco N0 N (fun k => (W.house c).π i k * crraUtility (W.σ i)
        (cN (W.house c) (W.r c z) (yF q d (W.y c z)) i (a i) k))
      ≤ dIco N0 N (fun k => (W.house c).π i k * crraUtility (W.σ i)
        (cN (W.house c) (W.r c z) (yF q d y') i (a i) k)) :=
    dIco_mono_on fun k hk _ => le_of_eq (by
      unfold cN yF
      rw [h0 k hk])
  linarith

/-- **A split ballot that raises a household's income at its node is a gain
to it, with fixed loans (PROVED).** The household keeps its claims and its
loans. Its meal at that node rises by exactly the income rise, and no other
meal moves. -/
theorem split_gainX {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {i : I} {n : IHist S} {τ : ℝ}
    (hn : 0 < ySplit (W.full c) plain z a n τ i n - W.y c z i n) :
    GainsX W s c q z a d i n (ySplit (W.full c) plain z a n τ) := by
  have hz0 : ∀ m, m ≠ n →
      ySplit (W.full c) plain z a n τ i m = W.y c z i m := fun m hm => by
    have h1 := ySplit_sub_of_ne (W := W) (c := c) (z := z) (a := a)
      (j := i) (n := n) (m := m) (τ := τ) hm
    linarith
  have hmeal : ∀ m,
      cN (W.house c) (W.r c z) (yF q d (ySplit (W.full c) plain z a n τ)) i (a i) m
        = cN (W.house c) (W.r c z) (yF q d (W.y c z)) i (a i) m
          + (ySplit (W.full c) plain z a n τ i m - W.y c z i m) := fun m => by
    unfold cN yF
    ring
  have hc : ∀ m, cN (W.house c) (W.r c z) (yF q d (W.y c z)) i (a i) m
      ≤ cN (W.house c) (W.r c z)
        (yF q d (ySplit (W.full c) plain z a n τ)) i (a i) m := fun m => by
    rw [hmeal m]
    by_cases hm : m = n
    · rw [hm]; linarith
    · rw [hz0 m hm]; linarith
  have hπ : 0 < (W.house c).π i n :=
    mul_pos (pow_pos (hb.reg.β_pos i) _) (ho.pr_pos n)
  refine gain_keepX h (N0 := n.1 + 1)
    (fun m hm => hz0 m fun e => by rw [e] at hm; omega)
    (fun m => (h.pos i m).trans_le (hc m)) (sub_pos.mp ?_)
  rw [← dsum_sub, dsum_one (n := n) (by omega) _ fun m hm => by
    unfold cN yF
    rw [hz0 m hm, sub_self]]
  rw [← mul_sub]
  refine mul_pos hπ (sub_pos.mpr
    (CompleteLoopBorrowZero.crra_lt (hb.σ_gt_one i) (h.pos i n) ?_))
  rw [hmeal n]
  linarith

/-- **With a decisive blocker, the split in force sits at the bound the
blocker wants (PROVED).** If the singleton `{j0}` is decisive at `n`, the
levy and output there are positive, and `j0`'s part of labour is below its
part of the claims brought in, then in a vote equilibrium with fixed loans
the split in force is the lower bound of the ballot. Any split above the
lower bound could be lowered a little, that would raise the blocker's
income at `n` by `split_below_NEGATIVE`, and the blocker alone would gain
by `split_gainX`. So the lower bound in `fixed_repeated_shocks_witness` is
not a choice of the witness: with the lender holding all the claims, no
interior split is an equilibrium there. Existence of such an equilibrium
from primitives alone remains OPEN. -/
theorem split_at_lower_of_blocker {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : VoteEqX W s c q z a d) {j0 : I} {n : IHist S}
    (hdec : VotingPower.Decisive
      ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota {j0})
    (hlam : 0 < (W.full c).lam n)
    (hyN : 0 < yN (W.full c) plain z n)
    (hlab : (W.full c).lab j0 n < xN (W.full c) plain z a n j0) :
    z n 2 = W.lo n := by
  refine le_antisymm ?_ (h.split_mem n).1
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨τ, hτlo, hτlt⟩ := exists_between hlt
  have hτ : τ ∈ Set.Icc (W.lo n) (W.hi n) :=
    ⟨hτlo.le, hτlt.le.trans (h.split_mem n).2⟩
  have hgain : GainsX W s c q z a d j0 n (ySplit (W.full c) plain z a n τ) :=
    split_gainX hb ho h.toAllocX
      (sub_pos.mpr (split_below_NEGATIVE hτlt hlam hyN hlab))
  exact h.split_unbeaten n τ hτ
    ⟨{j0}, hdec, fun i hi => by
      rw [Finset.mem_singleton] at hi
      rw [hi]
      exact hgain⟩

/-- **With a decisive blocker, the split in force sits at the bound the
blocker wants, the other way (PROVED).** If the singleton `{j0}` is decisive
at `n`, the levy and output there are positive, and `j0`'s part of labour is
above its part of the claims brought in, then in a vote equilibrium with
fixed loans the split in force is the upper bound of the ballot. Any split
below the upper bound could be raised a little, that would raise the
blocker's income at `n` by `ySplit_sub`, and the blocker alone would gain
by `split_gainX`. Together with `split_at_lower_of_blocker` this says a
decisive singleton blocker whose labour and claims parts differ holds the
split at one bound or the other, never in the interior. Existence of such
an equilibrium from primitives alone remains OPEN. -/
theorem split_at_upper_of_blocker {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : VoteEqX W s c q z a d) {j0 : I} {n : IHist S}
    (hdec : VotingPower.Decisive
      ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota {j0})
    (hlam : 0 < (W.full c).lam n)
    (hyN : 0 < yN (W.full c) plain z n)
    (hlab : xN (W.full c) plain z a n j0 < (W.full c).lab j0 n) :
    z n 2 = W.hi n := by
  refine le_antisymm (h.split_mem n).2 ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨τ, hτgt, hτhi⟩ := exists_between hlt
  have hτ : τ ∈ Set.Icc (W.lo n) (W.hi n) :=
    ⟨(h.split_mem n).1.trans hτgt.le, hτhi.le⟩
  have hdiff : 0 < ySplit (W.full c) plain z a n τ j0 n - W.y c z j0 n := by
    rw [ySplit_sub]
    exact mul_pos (mul_pos (sub_pos.mpr hτgt) (mul_pos hlam hyN))
      (sub_pos.mpr hlab)
  have hgain : GainsX W s c q z a d j0 n (ySplit (W.full c) plain z a n τ) :=
    split_gainX hb ho h.toAllocX hdiff
  exact h.split_unbeaten n τ hτ
    ⟨{j0}, hdec, fun i hi => by
      rw [Finset.mem_singleton] at hi
      rw [hi]
      exact hgain⟩

/-- **A ballot that never raises a household's income weighs to no more
than nothing (PROVED).** The marginal utility weights at the meals in
force are positive, so if the new income of `j0` is no higher at any
node, every term of the weighted sum in `no_gainX_of_weighted_nonpos`
is nonpositive and the whole sum is. This is a sufficient condition,
not a necessary one: a ballot that raises income at one node and lowers
it by more, weighed, at others also meets the weighted condition, and
is not covered here. -/
theorem weighted_nonpos_of_pointwise [Nonempty S] [DecidableEq S]
    {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    {j0 : I}
    (hpos : ∀ n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j0 (a j0) n)
    {y' : I → IHist S → ℝ}
    (hy' : ∀ m, y' j0 m ≤ W.y c z j0 m) :
    ∀ ε > 0, ∀ᶠ N in atTop,
      dsum N (fun m => muX W c q z a d j0 m * (y' j0 m - W.y c z j0 m)) ≤ ε := by
  have hmu : ∀ m, 0 < muX W c q z a d j0 m := fun m =>
    mul_pos (mul_pos (pow_pos (hb.reg.β_pos j0) _) (ho.pr_pos m))
      (Real.rpow_pos_of_pos (hpos m) _)
  intro ε hε
  refine Filter.Eventually.of_forall fun N => ?_
  refine le_trans (dsum_mono' (g := fun _ => 0) (fun m =>
    mul_nonpos_of_nonneg_of_nonpos (hmu m).le (sub_nonpos.mpr (hy' m))) N) ?_
  simp [dsum, hε.le]

/-- **A rising split ballot weighs to no more than nothing for a
claims-heavy household (PROVED).** If the ballot split `τ` is at or
above the split in force and `j0`'s part of labour at `n` is at or
below its part of the claims brought in, the ballot does not raise
`j0`'s income at `n` (`ySplit_sub`) and moves no income at any other
node (`ySplit_sub_of_ne`), so the weighted condition of
`no_gainX_of_weighted_nonpos` holds by `weighted_nonpos_of_pointwise`.
In `fixed_repeated_shocks_witness` this is the lender at every node:
it holds all the claims and its labour part is below one. A falling
split, or a household whose labour part is above its claims part, has
the opposite sign and is not covered; `split_below_NEGATIVE` is that
boundary. -/
theorem split_weighted_nonpos_of_rising [Nonempty S] [DecidableEq S]
    {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    {j0 : I} {n : IHist S} {τ : ℝ}
    (hpos : ∀ m, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j0 (a j0) m)
    (hτ : z n 2 ≤ τ)
    (hlam : 0 ≤ (W.full c).lam n)
    (hyN : 0 ≤ yN (W.full c) plain z n)
    (hlab : (W.full c).lab j0 n ≤ xN (W.full c) plain z a n j0) :
    ∀ ε > 0, ∀ᶠ N in atTop,
      dsum N (fun m => muX W c q z a d j0 m
        * (ySplit (W.full c) plain z a n τ j0 m - W.y c z j0 m)) ≤ ε := by
  refine weighted_nonpos_of_pointwise hb ho hpos fun m => ?_
  by_cases hm : m = n
  · rw [hm]
    have h := ySplit_sub (W := W) (c := c) (z := z) (a := a) j0 n τ
    have hnonpos : (τ - z n 2) * ((W.full c).lam n * yN (W.full c) plain z n)
        * ((W.full c).lab j0 n - xN (W.full c) plain z a n j0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sub_nonneg.mpr hτ) (mul_nonneg hlam hyN))
        (sub_nonpos.mpr hlab)
    linarith
  · have h := ySplit_sub_of_ne (W := W) (c := c) (z := z) (a := a)
      (j := j0) (n := n) (m := m) (τ := τ) hm
    linarith

/-- **A traded allocation with ballots that move incomes is a vote
equilibrium, when a set of households blocks and none of them gains
(PROVED).** The same hypotheses as
`trade_supports_moving_of_euler_varying`, except that no single
household need be in every decisive coalition. In its place: every
decisive coalition, at every node, meets the named set `B`, and for
every household in `B` the weighted change in its income under each
split and investment ballot adds up to no more than any positive
amount at all large depths. Then no decisive coalition gains, because
it contains a member of `B` and that member does not gain, by
`no_gainX_of_weighted_nonpos`. The single-blocker theorem is the case
`B = {j0}`. What is not proved is that such an allocation, blocking
set and signs exist from primitives alone, or anything about a ballot
under which every member of every decisive coalition has weighted
income rising. Both remain OPEN. -/
theorem trade_supports_moving_of_blocker_set [Nonempty S] [DecidableEq S]
    {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hq : ∀ n, 0 < q n) (hsafe : Safe W s c q z) (hsafeD : SafeD W s c q z d)
    (hlim : ∀ j, Limits (W.house c) j (a j)) (hloans : ∀ j, LoanPlan W s q d j)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)
    (hyD : ∀ j n, 0 ≤ yF q d (W.y c z) j n)
    (hr0 : ∀ n, 0 ≤ W.r c z n)
    (heuler : ∀ j n (b : ℝ), 0 ≤ b →
      ((∑ t, muX W c q z a d j (ich n t) * W.r c z (ich n t)) - muX W c q z a d j n)
        * (b - a j n) ≤ 0)
    (hterm : ∀ j, Tendsto (fun N => dat N fun n => muX W c q z a d j n * a j n)
      atTop (𝓝 0))
    (hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (1 - W.σ j))
      atTop (𝓝 Q))
    (hworth : ∀ j n, W.kap n ≠ 0 →
      (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
        ∨ worthX W c q z a d j n = q n)
    (hclear : ∀ n, z n 0 = ∑ j, a j n) (hloans_clear : ∀ n, ∑ j, d j n = 0)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n))
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1)
    {B : Finset I}
    (hblock : ∀ n (G : Finset I),
      VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
        (W.rl n).quota G → ∃ j ∈ B, j ∈ G)
    (hsplit_weighted : ∀ j ∈ B, ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
      ∀ ε > 0, ∀ᶠ N in atTop, dsum N (fun m => muX W c q z a d j m
        * (ySplit (W.full c) plain z a n τ j m - W.y c z j m)) ≤ ε)
    (hinv_weighted : ∀ j ∈ B, ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ ε > 0,
      ∀ᶠ N in atTop, dsum N (fun m => muX W c q z a d j m
        * (yInv (W.full c) plain z a n θ j m - W.y c z j m)) ≤ ε) :
    VoteEqX W s c q z a d := by
  have hbest0 : ∀ j (b : IHist S → ℝ), Limits (W.house c) j b →
      (∀ n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (W.at c z (yF q d (W.y c z))) 0 j b N
        ≤ valN (W.at c z (yF q d (W.y c z))) 0 j (a j) N + ε := by
    intro j b hbl hbp ε hε
    have hbest := claims_best_of_euler_varying (W := W) (s := fun _ _ => 0)
      (c := c) (z := z) (a := a) (y' := yF q d (W.y c z)) hb ho hpos
      (fun j n b hbnd => heuler j n b (by simpa using hbnd))
      (fun j => by simpa only [Pi.zero_apply, add_zero, muY_yF] using hterm j)
      j b (by simpa using hbl) hbp ε hε
    exact hbest
  have hAlloc := trade_supports_alloc hb ho hq hsafe hsafeD hlim hloans hpos hyD
    hr0 hbest0 hQ hworth hclear hloans_clear hbuild hsplit hshare
  refine
    { toAllocX := hAlloc
      split_unbeaten := fun n τ hτ hmove => ?_
      invest_unbeaten := fun n θ hθ hmove => ?_ }
  · obtain ⟨G, hG, hg⟩ := hmove
    obtain ⟨j, hjB, hjG⟩ := hblock n G hG
    exact no_gainX_of_weighted_nonpos hb ho hq hsafeD (hlim j) (hloans j)
      (hpos j) (hyD j) hr0 (hbest0 j) (hQ j) (hworth j)
      (hsplit_weighted j hjB n τ hτ) (hg j hjG)
  · obtain ⟨G, hG, hg⟩ := hmove
    obtain ⟨j, hjB, hjG⟩ := hblock n G hG
    exact no_gainX_of_weighted_nonpos hb ho hq hsafeD (hlim j) (hloans j)
      (hpos j) (hyD j) hr0 (hbest0 j) (hQ j) (hworth j)
      (hinv_weighted j hjB n θ hθ) (hg j hjG)

/-- **NEGATIVE: two opposing decisive blockers leave the split ballot
one value (PROVED).** Drop only that at most one side can block alone.
If the singleton `{j1}` is decisive at `n` and `j1`'s labour part is
below its claims part, `split_at_lower_of_blocker` holds the split in
force at the lower bound. If the singleton `{j2}` is also decisive
and `j2`'s labour part is above its claims part,
`split_at_upper_of_blocker` holds it at the upper bound. So in any
vote equilibrium with fixed loans the ballot at `n` is the single
value `W.lo n = W.hi n`: a split ballot that really moves both ways
cannot have a decisive blocker on each side. No economy with both
singletons decisive is exhibited here, and none is claimed; this is
the exact boundary of the blocker argument, not an existence result.
A ballot moving both ways with no decisive singleton on either side
remains OPEN. -/
theorem split_ballot_singleton_of_two_blockers_NEGATIVE {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : VoteEqX W s c q z a d) {j1 j2 : I} {n : IHist S}
    (hdec1 : VotingPower.Decisive
      ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota {j1})
    (hdec2 : VotingPower.Decisive
      ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota {j2})
    (hlam : 0 < (W.full c).lam n)
    (hyN : 0 < yN (W.full c) plain z n)
    (hlab1 : (W.full c).lab j1 n < xN (W.full c) plain z a n j1)
    (hlab2 : xN (W.full c) plain z a n j2 < (W.full c).lab j2 n) :
    W.lo n = W.hi n ∧ z n 2 = W.lo n := by
  have hlower := split_at_lower_of_blocker hb ho h hdec1 hlam hyN hlab1
  have hupper := split_at_upper_of_blocker hb ho h hdec2 hlam hyN hlab2
  exact ⟨by rw [← hlower, hupper], hlower⟩

omit [Fintype S] in
open Classical in
/-- **What an investment ballot does to income, exactly (PROVED).** At the
ballot node the owners of claims pay for the change in investment: income
moves by the household's part of the claims brought in times the fall in
investment. At a child node income moves by the change in income from
output and rent when capacity carried out moves. At every other node
income does not move (`yInv_sub_eq_zero`). This is the investment analogue
of `ySplit_sub`, and it is what a pointwise sign check for an investment
ballot has to check: the ballot node and its children, nowhere else. -/
theorem yInv_sub (j : I) (n k : IHist S) (θ : ℝ) :
    yInv (W.full c) plain z a n θ j k - W.y c z j k
      = (if k = n then xN (W.full c) plain z a n j
          * (iN (W.full c) plain z n - spN (W.full c) plain z n θ) else 0)
        + (if (W.full c).tr.par k = some n then
            incN (W.full c) plain z a j k (capTh (W.full c) plain z n θ)
              - incN (W.full c) plain z a j k (capTh (W.full c) plain z n (z n 3))
          else 0) := by
  unfold yInv VInf.y
  ring

omit [Fintype S] in
/-- **An investment ballot moves no income away from its node and its
children (PROVED).** -/
theorem yInv_sub_eq_zero {j : I} {n k : IHist S} {θ : ℝ}
    (hk : k ≠ n) (hpar : (W.full c).tr.par k ≠ some n) :
    yInv (W.full c) plain z a n θ j k - W.y c z j k = 0 := by
  rw [yInv_sub, ite_eq_right hk, ite_eq_right hpar, add_zero]

omit [Fintype S] in
/-- **At its own node an investment ballot moves income by the claims part
times the fall in investment (PROVED).** The child term of `yInv_sub`
does not apply at the node itself, since no node is its own parent. -/
theorem yInv_sub_at_node (j : I) (n : IHist S) (θ : ℝ) :
    yInv (W.full c) plain z a n θ j n - W.y c z j n
      = xN (W.full c) plain z a n j
        * (iN (W.full c) plain z n - spN (W.full c) plain z n θ) := by
  have hpar : (W.full c).tr.par n ≠ some n := by
    intro h
    have hr : n.1 = n.1 + 1 := (W.full c).tr.rank_par n n h
    omega
  rw [yInv_sub, ite_eq_left rfl, ite_eq_right hpar, add_zero]

omit [Fintype S] in
/-- **NEGATIVE: below the investment share in force, a claims holder gains
income at the ballot node (PROVED).** Drop only that the ballot does not
go below the share in force. If investment can still rise at `n`
(`baseN < topN`), the household holds a positive part of the claims
brought in, and the ballot share `θ` is below the share in force, then
its income at `n` is strictly higher under the ballot, by
`yInv_sub_at_node`: it pays for less investment there. So the sign that
blocks a rising investment share for a claims holder flips below the
share in force, as `split_below_NEGATIVE` does for the split. What this
does not show is a gain overall: incomes at the children move the other
way with capacity, and whether the node gain outweighs them is exactly
the weighted condition of `no_gainX_of_weighted_nonpos`, which remains
the open part of a two-sided investment ballot. -/
theorem inv_below_NEGATIVE [Nonempty S] {j : I} {n : IHist S} {θ : ℝ}
    (htop : baseN (W.full c) z n < topN (W.full c) plain z n)
    (hx : 0 < xN (W.full c) plain z a n j)
    (hθ : θ < z n 3) :
    W.y c z j n < yInv (W.full c) plain z a n θ j n := by
  have hdiff : 0 < yInv (W.full c) plain z a n θ j n - W.y c z j n := by
    rw [yInv_sub_at_node]
    unfold iN spN
    rw [ite_eq_left (inner_full n), ite_eq_left (inner_full n)]
    have heq : xN (W.full c) plain z a n j
          * ((baseN (W.full c) z n
              + z n 3 * (topN (W.full c) plain z n - baseN (W.full c) z n))
            - (baseN (W.full c) z n
              + θ * (topN (W.full c) plain z n - baseN (W.full c) z n)))
        = xN (W.full c) plain z a n j
          * ((z n 3 - θ) * (topN (W.full c) plain z n - baseN (W.full c) z n)) := by
      ring
    rw [heq]
    exact mul_pos hx (mul_pos (sub_pos.mpr hθ) (sub_pos.mpr htop))
  linarith

/-- **A traded allocation with ballots that move incomes is a vote
equilibrium, when a set of households blocks and no ballot raises any
member's income anywhere (PROVED).** The same hypotheses as
`trade_supports_moving_of_blocker_set`, except that the weighted sign
condition on each ballot is replaced by the pointwise sign: under every
split and investment ballot, every member of the blocking set `B` has
income no higher at any node than in force. By `ySplit_sub_of_ne` and
`yInv_sub_eq_zero` that check is only at the ballot node for a split,
and only at the ballot node and its children for investment. The
pointwise sign gives the weighted sign by
`weighted_nonpos_of_pointwise`, and the conclusion is
`trade_supports_moving_of_blocker_set`. This is still a support theorem,
not existence: finding the allocation, the blocking set and the signs
from primitives alone remains OPEN, as does a ballot under which every
member of every decisive coalition has income rising somewhere weighed
positive overall. -/
theorem trade_supports_moving_of_pointwise_blocker_set [Nonempty S] [DecidableEq S]
    {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hq : ∀ n, 0 < q n) (hsafe : Safe W s c q z) (hsafeD : SafeD W s c q z d)
    (hlim : ∀ j, Limits (W.house c) j (a j)) (hloans : ∀ j, LoanPlan W s q d j)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)
    (hyD : ∀ j n, 0 ≤ yF q d (W.y c z) j n)
    (hr0 : ∀ n, 0 ≤ W.r c z n)
    (heuler : ∀ j n (b : ℝ), 0 ≤ b →
      ((∑ t, muX W c q z a d j (ich n t) * W.r c z (ich n t)) - muX W c q z a d j n)
        * (b - a j n) ≤ 0)
    (hterm : ∀ j, Tendsto (fun N => dat N fun n => muX W c q z a d j n * a j n)
      atTop (𝓝 0))
    (hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (1 - W.σ j))
      atTop (𝓝 Q))
    (hworth : ∀ j n, W.kap n ≠ 0 →
      (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
        ∨ worthX W c q z a d j n = q n)
    (hclear : ∀ n, z n 0 = ∑ j, a j n) (hloans_clear : ∀ n, ∑ j, d j n = 0)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n))
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1)
    {B : Finset I}
    (hblock : ∀ n (G : Finset I),
      VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
        (W.rl n).quota G → ∃ j ∈ B, j ∈ G)
    (hsplit_pointwise : ∀ j ∈ B, ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
      ∀ m, ySplit (W.full c) plain z a n τ j m ≤ W.y c z j m)
    (hinv_pointwise : ∀ j ∈ B, ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∀ m, yInv (W.full c) plain z a n θ j m ≤ W.y c z j m) :
    VoteEqX W s c q z a d :=
  trade_supports_moving_of_blocker_set hb ho hq hsafe hsafeD hlim hloans hpos
    hyD hr0 heuler hterm hQ hworth hclear hloans_clear hbuild hsplit hshare
    hblock
    (fun j hj n τ hτ =>
      weighted_nonpos_of_pointwise hb ho (hpos j) (hsplit_pointwise j hj n τ hτ))
    (fun j hj n θ hθ =>
      weighted_nonpos_of_pointwise hb ho (hpos j) (hinv_pointwise j hj n θ hθ))

/-- The weighted income change of an investment ballot, as a finite sum:
the ballot node, weighed, plus its children, weighed. By
`inv_weighted_eq` this is the whole weighted sum in
`no_gainX_of_weighted_nonpos` at every large depth, because an investment
ballot moves income nowhere else (`yInv_sub_eq_zero`). -/
noncomputable def invWeighted (j : I) (n : IHist S) (θ : ℝ) : ℝ :=
  muX W c q z a d j n
      * (xN (W.full c) plain z a n j
        * (iN (W.full c) plain z n - spN (W.full c) plain z n θ))
    + ∑ t, muX W c q z a d j (ich n t)
        * (incN (W.full c) plain z a j (ich n t) (capTh (W.full c) plain z n θ)
          - incN (W.full c) plain z a j (ich n t)
            (capTh (W.full c) plain z n (z n 3)))

/-- **The weighted change of an investment ballot is a finite sum
(PROVED).** At every depth past the children of `n`, the weighted sum in
`no_gainX_of_weighted_nonpos` for the investment ballot `θ` at `n` is
exactly `invWeighted`: the node term of `yInv_sub_at_node`, weighed, plus
the child terms of `yInv_sub`, weighed. This is
`CompleteLoopVoteTreeCut.dsum_two` with the locality
`yInv_sub_eq_zero`. So a two-sided investment ballot, one that goes below
the share in force and raises a claims holder's income at the node
(`inv_below_NEGATIVE`), is not an infinite check: whether the children
outweigh the node is the sign of one finite sum. -/
theorem inv_weighted_eq {j : I} {n : IHist S} {θ : ℝ} {N : ℕ}
    (hN : n.1 + 1 < N) :
    dsum N (fun m => muX W c q z a d j m
        * (yInv (W.full c) plain z a n θ j m - W.y c z j m))
      = invWeighted (W := W) (c := c) (q := q) (z := z) (a := a) (d := d)
          j n θ := by
  unfold invWeighted
  rw [dsum_two hN _ (fun k hk hpar => by
    rw [yInv_sub_eq_zero hk hpar, mul_zero])]
  congr 1
  · rw [yInv_sub_at_node]
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hne : ich n t ≠ n := fun e => by
      have h1 := congrArg Sigma.fst e
      simp [ich] at h1
    have hchild : yInv (W.full c) plain z a n θ j (ich n t)
          - W.y c z j (ich n t)
        = incN (W.full c) plain z a j (ich n t) (capTh (W.full c) plain z n θ)
          - incN (W.full c) plain z a j (ich n t)
            (capTh (W.full c) plain z n (z n 3)) := by
      rw [yInv_sub, ite_eq_right hne,
        ite_eq_left (show (W.full c).tr.par (ich n t) = some n from
          ipar_ich n t), zero_add]
    rw [hchild]

/-- **The finite sum is zero at the share in force (PROVED).** The
boundary in `inv_weighted_nonpos_of_finite` and
`inv_weighted_pos_NEGATIVE` is attained: at `θ = z n 3` investment does
not move, capacity carried out does not move, and `invWeighted` is
zero. -/
theorem invWeighted_self (j : I) (n : IHist S) :
    invWeighted (W := W) (c := c) (q := q) (z := z) (a := a) (d := d)
        j n (z n 3) = 0 := by
  simp [invWeighted, iN]

/-- **A nonpositive finite sum blocks a two-sided investment ballot
(PROVED).** If `invWeighted j n θ ≤ 0` then the weighted condition of
`no_gainX_of_weighted_nonpos` holds for that ballot, by
`inv_weighted_eq` at every large depth. The ballot may go below the
share in force, so the node term may be positive
(`inv_below_NEGATIVE`): what blocks it is the children outweighing the
node, weighed, and that is now a finite sign to check, not a limit. -/
theorem inv_weighted_nonpos_of_finite {j : I} {n : IHist S} {θ : ℝ}
    (hfin : invWeighted (W := W) (c := c) (q := q) (z := z) (a := a)
      (d := d) j n θ ≤ 0) :
    ∀ ε > 0, ∀ᶠ N in atTop,
      dsum N (fun m => muX W c q z a d j m
        * (yInv (W.full c) plain z a n θ j m - W.y c z j m)) ≤ ε := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (n.1 + 2)] with N hN
  rw [inv_weighted_eq (by omega : n.1 + 1 < N)]
  linarith

/-- **NEGATIVE: a positive finite sum is not blocked (PROVED).** Drop
only `invWeighted j n θ ≤ 0`. If the finite sum is positive, the
weighted condition of `no_gainX_of_weighted_nonpos` fails for that
ballot: at every large depth the weighted sum is the finite sum itself
(`inv_weighted_eq`), so it is not below half of itself. Together with
`inv_weighted_nonpos_of_finite` the sign of the finite sum is the exact
boundary of the weighted argument for an investment ballot, on both
sides of the share in force. It does not by itself show a gain: the
exact gain keeping the plan in force is `invGain` below
(`inv_gain_of_pos`), a positive weighted sum is necessary for it
(`pos_invWeighted_of_invGain_pos`) and not sufficient
(`invWeighted_pos_not_gain_NEGATIVE`), and a gain with a rival plan
where `invGain` is at most zero remains OPEN. -/
theorem inv_weighted_pos_NEGATIVE {j : I} {n : IHist S} {θ : ℝ}
    (hfin : 0 < invWeighted (W := W) (c := c) (q := q) (z := z) (a := a)
      (d := d) j n θ) :
    ¬ ∀ ε > 0, ∀ᶠ N in atTop,
      dsum N (fun m => muX W c q z a d j m
        * (yInv (W.full c) plain z a n θ j m - W.y c z j m)) ≤ ε := by
  intro hw
  obtain ⟨N, h1, h2⟩ := ((hw _ (half_pos hfin)).and
    (eventually_ge_atTop (n.1 + 2))).exists
  rw [inv_weighted_eq (by omega : n.1 + 1 < N)] at h1
  linarith

/-- **A traded allocation with ballots that move incomes is a vote
equilibrium, when a set of households blocks and every investment
ballot weighs nonpositive for them in the finite sum (PROVED).** The
same hypotheses as `trade_supports_moving_of_blocker_set`, except that
the weighted sign condition on each investment ballot is replaced by
the finite sign `invWeighted j n θ ≤ 0`, which gives it by
`inv_weighted_nonpos_of_finite`. The investment ballot may move both
ways from the share in force: below it, a claims holder in the blocking
set gains income at the ballot node (`inv_below_NEGATIVE`), and is
blocked exactly when its children outweigh that gain, weighed. This is
still a support theorem, not existence: finding the allocation, the
blocking set and the signs from primitives alone remains OPEN. A
decisive coalition whose members all have positive exact finite gain
`invGain` carries the ballot (`moves_of_invGain_pos` below); a positive
weighted sum alone does not show that gain
(`invWeighted_pos_not_gain_NEGATIVE`). -/
theorem trade_supports_moving_of_inv_finite_blocker_set [Nonempty S]
    [DecidableEq S] {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hq : ∀ n, 0 < q n) (hsafe : Safe W s c q z) (hsafeD : SafeD W s c q z d)
    (hlim : ∀ j, Limits (W.house c) j (a j)) (hloans : ∀ j, LoanPlan W s q d j)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)
    (hyD : ∀ j n, 0 ≤ yF q d (W.y c z) j n)
    (hr0 : ∀ n, 0 ≤ W.r c z n)
    (heuler : ∀ j n (b : ℝ), 0 ≤ b →
      ((∑ t, muX W c q z a d j (ich n t) * W.r c z (ich n t)) - muX W c q z a d j n)
        * (b - a j n) ≤ 0)
    (hterm : ∀ j, Tendsto (fun N => dat N fun n => muX W c q z a d j n * a j n)
      atTop (𝓝 0))
    (hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (1 - W.σ j))
      atTop (𝓝 Q))
    (hworth : ∀ j n, W.kap n ≠ 0 →
      (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
        ∨ worthX W c q z a d j n = q n)
    (hclear : ∀ n, z n 0 = ∑ j, a j n) (hloans_clear : ∀ n, ∑ j, d j n = 0)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n))
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1)
    {B : Finset I}
    (hblock : ∀ n (G : Finset I),
      VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
        (W.rl n).quota G → ∃ j ∈ B, j ∈ G)
    (hsplit_weighted : ∀ j ∈ B, ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
      ∀ ε > 0, ∀ᶠ N in atTop, dsum N (fun m => muX W c q z a d j m
        * (ySplit (W.full c) plain z a n τ j m - W.y c z j m)) ≤ ε)
    (hinv_finite : ∀ j ∈ B, ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      invWeighted (W := W) (c := c) (q := q) (z := z) (a := a) (d := d)
        j n θ ≤ 0) :
    VoteEqX W s c q z a d :=
  trade_supports_moving_of_blocker_set hb ho hq hsafe hsafeD hlim hloans hpos
    hyD hr0 heuler hterm hQ hworth hclear hloans_clear hbuild hsplit hshare
    hblock hsplit_weighted
    (fun j hj n θ hθ => inv_weighted_nonpos_of_finite (hinv_finite j hj n θ hθ))

/-- **NEGATIVE: differing patience alone does not make anybody owe
(PROVED).** Drop only that the borrower limit is somewhere positive.
With the limit zero everywhere nobody lends or owes
(`limit_zero_no_trade`), however much patience differs between two
households. So existence of an equilibrium in which somebody owes, from
primitives alone, cannot rest on differing patience alone: a positive
safe limit, and a price and allocation meeting the worth, bracket,
safety, clearing and terminal conditions together, are part of what has
to be found. That search remains OPEN; the witnesses show it can be met
in tuned economies, with the limit set at exactly what is owed. -/
theorem differing_patience_no_owe_NEGATIVE {j1 j2 : I}
    (_hβ : W.P.β j1 ≠ W.P.β j2)
    (h : AllocX W (fun _ _ => 0) c q z a d) :
    d = fun _ _ => 0 :=
  limit_zero_no_trade h

end MovingBallots

/-! ## Bounded meals on the shock tree -/

section Bounds

/-- Discounted weights against meals bounded below add up. -/
theorem dsum_tendsto_of_meal_bound {β m : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hm : 0 < m)
    {meal : IHist Bool → ℝ} (hmeal : ∀ n, m ≤ meal n) :
    ∃ Q, Tendsto (fun N => dsum N fun n => β ^ n.1 * (1 / 2 : ℝ) ^ n.1
      * meal n ^ (-1 : ℝ)) atTop (𝓝 Q) := by
  refine CompleteLoopTreeRangeInfinite.dsum_tendsto (fun n => ?_)
    (B := 1 / (m * (1 - β))) fun N => ?_
  · refine mul_nonneg (mul_nonneg (pow_nonneg hβ0 _) (by positivity)) ?_
    exact Real.rpow_nonneg (hm.le.trans (hmeal n)) _
  · have hdat : ∀ t, dat t (fun n => β ^ n.1 * (1 / 2 : ℝ) ^ n.1 * meal n ^ (-1 : ℝ))
        ≤ β ^ t / m := by
      intro t
      unfold dat
      calc (∑ h : Fin t → Bool, β ^ (⟨t, h⟩ : IHist Bool).1
              * (1 / 2 : ℝ) ^ (⟨t, h⟩ : IHist Bool).1 * meal ⟨t, h⟩ ^ (-1 : ℝ))
          ≤ ∑ _h : Fin t → Bool, β ^ t * (1 / 2 : ℝ) ^ t * (1 / m) := by
            refine sum_le_sum fun h _ => ?_
            have h1 : meal ⟨t, h⟩ ^ (-1 : ℝ) ≤ 1 / m := by
              rw [show meal ⟨t, h⟩ ^ (-1 : ℝ) = (meal ⟨t, h⟩)⁻¹ by
                rw [Real.rpow_neg_one], one_div]
              exact inv_anti₀ hm (hmeal ⟨t, h⟩)
            exact mul_le_mul_of_nonneg_left h1
              (mul_nonneg (pow_nonneg hβ0 _) (by positivity))
        _ = β ^ t / m := by
            rw [sum_const, card_univ]
            simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
            rw [show (1 / 2 : ℝ) ^ t = (2 ^ t)⁻¹ by rw [one_div, inv_pow]]
            field_simp
            push_cast
            ring
    rw [dsum_eq]
    calc (∑ t ∈ range N, dat t fun n => β ^ n.1 * (1 / 2 : ℝ) ^ n.1 * meal n ^ (-1 : ℝ))
        ≤ ∑ t ∈ range N, β ^ t / m := sum_le_sum fun t _ => hdat t
      _ ≤ 1 / (m * (1 - β)) := by
          have hsum : (∑ t ∈ range N, β ^ t) ≤ 1 / (1 - β) := by
            rw [one_div, ← tsum_geometric_of_lt_one hβ0 hβ1]
            exact (summable_geometric_of_lt_one hβ0 hβ1).sum_le_tsum (range N)
              fun t _ => pow_nonneg hβ0 t
          calc (∑ t ∈ range N, β ^ t / m) = (∑ t ∈ range N, β ^ t) / m := by rw [← sum_div]
            _ ≤ (1 / (1 - β)) / m := div_le_div_of_nonneg_right hsum hm.le
            _ = 1 / (m * (1 - β)) := by field_simp

/-- Discounted marginal weights against a bounded holding vanish at depth. -/
theorem dat_tendsto_zero_of_meal_bound {β m C : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hm : 0 < m) (_hC : 0 ≤ C) {meal hold : IHist Bool → ℝ}
    (hmeal : ∀ n, m ≤ meal n) (hhold : ∀ n, 0 ≤ hold n ∧ hold n ≤ C) :
    Tendsto (fun N => dat N fun n => β ^ n.1 * (1 / 2 : ℝ) ^ n.1
      * meal n ^ (-2 : ℝ) * hold n) atTop (𝓝 0) := by
  refine squeeze_zero (fun N => ?_) (fun N => ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const (C / m ^ 2))
  · unfold dat
    refine sum_nonneg fun h _ => ?_
    refine mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hβ0 _) (by positivity)) ?_)
      (hhold ⟨N, h⟩).1
    exact Real.rpow_nonneg (hm.le.trans (hmeal ⟨N, h⟩)) _
  · unfold dat
    calc (∑ h : Fin N → Bool, β ^ (⟨N, h⟩ : IHist Bool).1
            * (1 / 2 : ℝ) ^ (⟨N, h⟩ : IHist Bool).1 * meal ⟨N, h⟩ ^ (-2 : ℝ)
            * hold ⟨N, h⟩)
        ≤ ∑ _h : Fin N → Bool, β ^ N * (1 / 2 : ℝ) ^ N * (1 / m ^ 2) * C := by
          refine sum_le_sum fun h _ => ?_
          have h1 : meal ⟨N, h⟩ ^ (-2 : ℝ) ≤ 1 / m ^ 2 := by
            rw [show meal ⟨N, h⟩ ^ (-2 : ℝ) = (meal ⟨N, h⟩ ^ 2)⁻¹ by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hm.le.trans (hmeal ⟨N, h⟩)),
                Real.rpow_natCast], one_div]
            exact inv_anti₀ (pow_pos hm 2)
              (pow_le_pow_left₀ hm.le (hmeal ⟨N, h⟩) 2)
          have h2 : meal ⟨N, h⟩ ^ (-2 : ℝ) * hold ⟨N, h⟩ ≤ (1 / m ^ 2) * C :=
            mul_le_mul h1 (hhold ⟨N, h⟩).2 (hhold ⟨N, h⟩).1
              (by positivity : (0:ℝ) ≤ 1 / m ^ 2)
          calc β ^ (⟨N, h⟩ : IHist Bool).1 * (1 / 2 : ℝ) ^ (⟨N, h⟩ : IHist Bool).1
                * meal ⟨N, h⟩ ^ (-2 : ℝ) * hold ⟨N, h⟩
              = (β ^ N * (1 / 2 : ℝ) ^ N)
                * (meal ⟨N, h⟩ ^ (-2 : ℝ) * hold ⟨N, h⟩) := by ring
            _ ≤ (β ^ N * (1 / 2 : ℝ) ^ N) * ((1 / m ^ 2) * C) :=
                mul_le_mul_of_nonneg_left h2
                  (mul_nonneg (pow_nonneg hβ0 _) (by positivity))
            _ = β ^ N * (1 / 2 : ℝ) ^ N * (1 / m ^ 2) * C := by ring
      _ = β ^ N * (C / m ^ 2) := by
          rw [sum_const, card_univ]
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          rw [show (1 / 2 : ℝ) ^ N = (2 ^ N)⁻¹ by rw [one_div, inv_pow]]
          field_simp
          push_cast
          ring

end Bounds

/-! ## The yearly economy with a shock at the second date -/

section Witness

/-- The first shock in a history, `false` at the root. -/
def good (n : IHist Bool) : Bool :=
  if h : 0 < n.1 then n.2 ⟨0, h⟩ else false

theorem good_ich (n : IHist Bool) (t : Bool) :
    good (ich n t) = if n.1 = 0 then t else good n := by
  unfold good ich
  by_cases h : n.1 = 0
  · rw [ite_eq_left h, dite_eq_left (by omega : 0 < n.1 + 1)]
    obtain ⟨k, v⟩ := n
    simp only at h
    subst h
    exact Fin.snoc_last (α := fun _ => Bool) t v
  · rw [ite_eq_right h, dite_eq_left (by omega : 0 < n.1 + 1), dite_eq_left (Nat.pos_of_ne_zero h)]
    obtain ⟨k, v⟩ := n
    cases k with
    | zero => exact absurd rfl h
    | succ k =>
      show Fin.snoc (α := fun _ => Bool) v t ⟨0, Nat.zero_lt_succ _⟩
          = v ⟨0, Nat.zero_lt_succ k⟩
      rw [show (⟨0, Nat.zero_lt_succ _⟩ : Fin (k + 1 + 1))
          = Fin.castSucc ⟨0, Nat.zero_lt_succ k⟩ from Fin.ext rfl]
      exact Fin.snoc_castSucc (α := fun _ => Bool) t v ⟨0, Nat.zero_lt_succ k⟩

theorem exists_ich {n : IHist Bool} (h : 0 < n.1) : ∃ m t, n = ich m t := by
  obtain ⟨t, v⟩ := n
  cases t with
  | zero => simp at h
  | succ t =>
    exact ⟨⟨t, Fin.init v⟩, v (Fin.last t),
      Sigma.ext rfl (heq_of_eq (Fin.snoc_init_self (α := fun _ => Bool) v).symm)⟩

/-- Labour parts. A quarter for the worker at the first date, `2/5` or `3/5` at
the second date by the shock, a half each from then on. -/
noncomputable def shockLab (j : Fin 2) (n : IHist Bool) : ℝ :=
  if n.1 = 0 then ![3 / 4, 1 / 4] j
  else if n.1 = 1 then (if good n then ![2 / 5, 3 / 5] j else ![3 / 5, 2 / 5] j)
  else 1 / 2

/-- The yearly primitives, with patience `24/25` and `47/50`. -/
noncomputable def shockP (K q : ℝ) : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { restP K q with β := ![24 / 25, 47 / 50] }

/-- The yearly economy on the shock tree. The levy is `1/100` with one split,
financing is open, each shock has chance a half, and the first household holds
all first claims. -/
noncomputable def shockW (K q : ℝ) : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { twinD q 0 0 0 with
    P := shockP K q, prod := fixedL (shockP K q), x0 := ![1, 0]
    lam := fun _ => 1 / 100, kap := fun _ => 1, pr := fun n => (1 / 2) ^ n.1
    lq := 1 / 2, lab := shockLab
    keep :=
      { lq_pos := by norm_num
        lq_le := by norm_num
        lab_low := fun j n => by
          show 1 / 2 * (1 / 2 : ℝ) ≤ shockLab j n
          unfold shockLab
          split_ifs <;> fin_cases j <;> norm_num
        lab_sum := fun _ n => by
          unfold shockLab
          split_ifs <;> norm_num [Fin.sum_univ_two]
        lab_shut := fun _ _ _ h0 _ => absurd h0 one_ne_zero
        lo_ge := fun _ => le_rfl
        lo_le := fun h _ => h
        hi_le := fun _ => le_rfl
        quota := fun h _ => h
        cont := fun h _ j => h j } }

theorem shockP_regular {K q : ℝ} (hK : 0 < K) (hq : 0 < q) : Regular (shockP K q) :=
  { restP_regular hK hq with
    β_pos := fun j => by fin_cases j <;> norm_num [shockP] }

theorem shockW_base {K q : ℝ} (hK : 0 < K) (hq : 0 < q) :
    VoteBase (shockW K q).toVData (1 / 50) :=
  { twinD_base (q := q) (lo := 0) (hi := 0) (d := 0) hq le_rfl le_rfl zero_le_one le_rfl
      one_pos with
    reg := shockP_regular hK hq
    mreg := fixedL_reg (shockP_regular hK hq) (by norm_num [shockP, restP, twinP, scarceP, ordP])
    top := fixedL_top (shockP_regular hK hq) (by norm_num [shockP, restP, twinP, scarceP, ordP])
    β_lt_one := fun j => by
      show (shockP K q).β j < 1
      fin_cases j <;> norm_num [shockP]
    able := fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)
    x0_nonneg := fun j => by
      show 0 ≤ (![1, 0] : Fin 2 → ℝ) j
      fin_cases j <;> norm_num
    x0_sum := by show ∑ j, (![1, 0] : Fin 2 → ℝ) j = 1; rw [Fin.sum_univ_two]; simp }

theorem shockW_ok (K q : ℝ) : InfOK (shockW K q) (1 / 50) 0 where
  lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 100; norm_num
  lam_le := fun _ => by show (1 / 100 : ℝ) ≤ 1 / 50; norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [shockW]
  pr_pos := fun n => by show 0 < (1 / 2 : ℝ) ^ n.1; positivity
  pr_root := fun _ => rfl
  pr_sum := fun n => by
    show (∑ t : Bool, (1 / 2 : ℝ) ^ (ich n t).1) = (1 / 2) ^ n.1
    rw [Fintype.sum_bool]
    show (1 / 2 : ℝ) ^ (n.1 + 1) + (1 / 2) ^ (n.1 + 1) = (1 / 2) ^ n.1
    rw [pow_succ]
    ring

/-- Capital, capacity, split and share that do not move. -/
def stillB (K C : ℝ) : Plan (IHist Bool) := fun _ => ![K, C, 0, 0]

/-- Prices, incomes and ballots of the shock economy at rest. The return is
`25/24` at every node, so it is known one date ahead. All wages are
`w = 61/100` of output. -/
theorem shock_facts {K q : ℝ} (hK : 0 < K) (hq : 0 < q)
    (hD : (fixedL (restP K q)).D K = q)
    (hR : 24 / 25 * (33 / 100 * (fixedL (restP K q)).Y q K / K + 23 / 25) = 1) :
    let z := stillB K (capTot (shockW K q).P)
    let w := 61 / 100 * (fixedL (shockP K q)).Y q K
    (∀ n, kN ((shockW K q).full q) plain z n = K)
      ∧ (∀ n, (shockW K q).r q z n = 25 / 24)
      ∧ (∀ j n, (shockW K q).y q z j n = shockLab j n * w)
      ∧ (∀ n, capOut ((shockW K q).full q) plain z n = capTot (shockW K q).P)
      ∧ ∀ (a : Fin 2 → IHist Bool → ℝ) n θ,
          yInv ((shockW K q).full q) plain z a n θ = (shockW K q).y q z := by
  intro z w
  have hb := shockW_base hK hq
  have hcq : capTot (shockW K q).P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : ((shockW K q).full q).prod.α = 33 / 100 := by
    show (shockP K q).α = 33 / 100
    norm_num [shockP, restP, twinP, scarceP, ordP]
  have eδ : ((shockW K q).full q).P.δ = 2 / 25 := by
    show (shockP K q).δ = 2 / 25
    norm_num [shockP, restP, twinP, scarceP, ordP]
  have eω : ((shockW K q).full q).prod.ω = 62 / 100 := by
    show 1 - (shockP K q).α - (shockP K q).γ = 62 / 100
    norm_num [shockP, restP, twinP, scarceP, ordP]
  have hY : ((shockW K q).full q).prod.Y q K = (fixedL (restP K q)).Y q K := rfl
  have hY2 : ((shockW K q).full q).prod.Y q K = (fixedL (shockP K q)).Y q K := rfl
  have hD' : (shockW K q).prod.D K ≤ capTot (shockP K q) := by
    show (fixedL (shockP K q)).D K ≤ capTot (shockP K q)
    rw [show capTot (shockP K q) = q from hcq]
    have h1 : (fixedL (shockP K q)).D K = (fixedL (restP K q)).D K := rfl
    rw [h1, hD]
  have eK : ∀ n, kN ((shockW K q).full q) plain z n = K := fun n => by
    unfold kN
    rcases ((shockW K q).full q).tr.par n with _ | m <;> rfl
  have eC : ∀ n, cap ((shockW K q).full q) z n = capTot (shockW K q).P := fun n => by
    unfold cap
    rcases ((shockW K q).full q).tr.par n with _ | m <;> rfl
  have ern : ∀ n, rnN ((shockW K q).full q) plain z n = 0 := fun n => by
    unfold rnN
    rw [eK, eC]
    have hC : 0 < capTot (shockP K q) := by
      rw [show capTot (shockP K q) = q from hcq]
      exact hq
    show (shockW K q).prod.rn (capTot (shockP K q)) K = 0
    have hnn : 0 ≤ (shockW K q).prod.rn (capTot (shockP K q)) K :=
      hb.mreg.rn_nonneg hC hK
    have hiff : 0 < (shockW K q).prod.rn (capTot (shockP K q)) K
        ↔ capTot (shockP K q) < (shockW K q).prod.D K :=
      hb.mreg.rn_pos_iff hC hK
    refine le_antisymm (not_lt.1 fun h' => ?_) hnn
    linarith [hiff.1 h', hD']
  have ebase : ∀ n, baseN ((shockW K q).full q) z n = 0 := fun n => by
    unfold baseN
    rw [eC, show ((shockW K q).full q).dc = 0 from rfl,
      show ((shockW K q).full q).cl n = q from rfl, hcq]
    simp
  have etop : ∀ n, topN ((shockW K q).full q) plain z n = 0 := fun n => by
    unfold topN
    rw [ern]
    exact min_eq_left (mul_nonneg hb.bc_pos.le (le_max_left _ _))
  have esp : ∀ n θ, spN ((shockW K q).full q) plain z n θ = 0 := fun n θ => by
    unfold spN
    rw [ebase, etop]
    split_ifs <;> ring
  have ei : ∀ n, iN ((shockW K q).full q) plain z n = 0 := fun n => esp n _
  refine ⟨eK, fun n => ?_, fun j n => ?_, fun n => ?_, fun a n θ => ?_⟩
  · show capI ((shockW K q).full q) plain z n / kN ((shockW K q).full q) plain z n = 25 / 24
    unfold capI yN
    rw [ern, ei, eK, eC, hcq, show z n 2 = 0 from rfl,
      show ((shockW K q).full q).lam n = 1 / 100 from rfl, eα, eδ, hY]
    have hK' : K ≠ 0 := hK.ne'
    have hR2 : 24 / 25 * (33 / 100 * (fixedL (restP K q)).Y q K + 23 / 25 * K) = K := by
      have h1 := congrArg (· * K) hR
      field_simp at h1
      linarith [h1]
    field_simp
    linarith [hR2]
  · show shockLab j n * wgN ((shockW K q).full q) plain z n = shockLab j n * w
    congr 1
    unfold wgN yN
    rw [eK, eC, hcq, show z n 2 = 0 from rfl,
      show ((shockW K q).full q).lam n = 1 / 100 from rfl, eω, hY2]
    ring
  · unfold capOut
    rw [ite_eq_left (inner_full n), ei, eC]
    show (1 - ((shockW K q).full q).dc) * capTot (shockW K q).P + 0 / ((shockW K q).full q).bc
      = capTot (shockW K q).P
    rw [show ((shockW K q).full q).dc = 0 from rfl]
    simp
  · funext i m
    unfold yInv
    have e1 : capTh ((shockW K q).full q) plain z n θ
        = capTh ((shockW K q).full q) plain z n (z n 3) := by
      unfold capTh
      rw [esp, esp]
    rw [ei, esp, e1, sub_self, sub_self, mul_zero, ite_self, ite_self, add_zero, add_zero]
    rfl

/-- The debt at which the lender's Euler equation holds at the root. Below
`6w/25` a safe unit is worth more than `24/25` to the lender, by convexity of
`1 / c ^ 2` across the two shocks. At `241w/1000` it is worth less. -/
theorem debt_level {K w : ℝ} (hK : 0 ≤ K) (hw : 0 < w) :
    ∃ D, 6 * w / 25 ≤ D ∧ D ≤ 241 * w / 1000 ∧
      1 / (K / 24 + 3 * w / 4 - D) ^ 2
        = (1 / 2) * (1 / (K / 24 + 63 * w / 125 + D / 24) ^ 2
          + 1 / (K / 24 + 62 * w / 125 + D / 24) ^ 2) := by
  set f : ℝ → ℝ := fun D => (1 / 2) * (1 / (K / 24 + 63 * w / 125 + D / 24) ^ 2
    + 1 / (K / 24 + 62 * w / 125 + D / 24) ^ 2) - 1 / (K / 24 + 3 * w / 4 - D) ^ 2 with hf
  have hpos : ∀ D ∈ Set.Icc (6 * w / 25) (241 * w / 1000),
      0 < K / 24 + 3 * w / 4 - D ∧ 0 < K / 24 + 63 * w / 125 + D / 24
        ∧ 0 < K / 24 + 62 * w / 125 + D / 24 := fun D hD => by
    refine ⟨by linarith [hD.2], by linarith [hD.1], by linarith [hD.1]⟩
  have hcont : ContinuousOn f (Set.Icc (6 * w / 25) (241 * w / 1000)) := by
    rw [hf]
    refine ContinuousOn.sub (ContinuousOn.mul continuousOn_const
      (ContinuousOn.add ?_ ?_)) ?_
    · exact ContinuousOn.div continuousOn_const
        (ContinuousOn.pow (by fun_prop) 2)
        (fun D hD => pow_ne_zero 2 (hpos D hD).2.1.ne')
    · exact ContinuousOn.div continuousOn_const
        (ContinuousOn.pow (by fun_prop) 2)
        (fun D hD => pow_ne_zero 2 (hpos D hD).2.2.ne')
    · exact ContinuousOn.div continuousOn_const
        (ContinuousOn.pow (by fun_prop) 2)
        (fun D hD => pow_ne_zero 2 (hpos D hD).1.ne')
  have hfa : 0 < f (6 * w / 25) := by
    set A : ℝ := K / 24 + 51 * w / 100 with hA_def
    set u : ℝ := w / 250 with hu_def
    have hA : 51 * w / 100 ≤ A := by rw [hA_def]; linarith
    have hu : 0 < u := by rw [hu_def]; linarith
    have hAu : u < A := by rw [hu_def]; linarith
    have e1 : K / 24 + 63 * w / 125 + 6 * w / 25 / 24 = A + u := by
      rw [hA_def, hu_def]; ring
    have e2 : K / 24 + 62 * w / 125 + 6 * w / 25 / 24 = A - u := by
      rw [hA_def, hu_def]; ring
    have e3 : K / 24 + 3 * w / 4 - 6 * w / 25 = A := by
      rw [hA_def]; ring
    have hid : f (6 * w / 25)
        = u ^ 2 * (3 * A ^ 2 - u ^ 2) / (A ^ 2 * (A - u) ^ 2 * (A + u) ^ 2) := by
      rw [hf]
      simp only
      rw [e1, e2, e3]
      have hA0 : A ≠ 0 := by linarith
      have h1 : A - u ≠ 0 := by linarith
      have h2 : A + u ≠ 0 := by linarith
      field_simp
      ring
    rw [hid]
    refine div_pos (mul_pos (by positivity) ?_) (by positivity)
    nlinarith [hA, hu, hw]
  have hfb : f (241 * w / 1000) < 0 := by
    set B : ℝ := K / 24 + 12241 * w / 24000 with hB_def
    set u : ℝ := w / 250 with hu_def
    have hB : w / 2 ≤ B := by rw [hB_def]; linarith
    have hu : 0 < u := by rw [hu_def]; linarith
    have hBu : u < B := by rw [hu_def]; linarith
    have e1 : K / 24 + 63 * w / 125 + 241 * w / 1000 / 24 = B + u := by
      rw [hB_def, hu_def]; ring
    have e2 : K / 24 + 62 * w / 125 + 241 * w / 1000 / 24 = B - u := by
      rw [hB_def, hu_def]; ring
    have e3 : K / 24 + 3 * w / 4 - 241 * w / 1000 = B - w / 960 := by
      rw [hB_def]; ring
    have hid : f (241 * w / 1000)
        = ((B ^ 2 + u ^ 2) * (B - w / 960) ^ 2 - (B ^ 2 - u ^ 2) ^ 2)
          / ((B ^ 2 - u ^ 2) ^ 2 * (B - w / 960) ^ 2) := by
      rw [hf]
      simp only
      rw [e1, e2, e3]
      have h1 : B - u ≠ 0 := by linarith
      have h2 : B + u ≠ 0 := by linarith
      have h3 : B - w / 960 ≠ 0 := by linarith
      have h4 : B ^ 2 - u ^ 2 ≠ 0 := by
        have : (0 : ℝ) < B ^ 2 - u ^ 2 := by nlinarith [hBu, hu, hB, hw]
        exact this.ne'
      have h5 : (B - u) ^ 2 ≠ 0 := pow_ne_zero 2 h1
      have h6 : (B + u) ^ 2 ≠ 0 := pow_ne_zero 2 h2
      have h7 : (B - w / 960) ^ 2 ≠ 0 := pow_ne_zero 2 h3
      have h8 : (B ^ 2 - u ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h4
      have hsum : (1 / 2 : ℝ) * (1 / (B + u) ^ 2 + 1 / (B - u) ^ 2)
          = (B ^ 2 + u ^ 2) / (B ^ 2 - u ^ 2) ^ 2 := by
        rw [div_add_div _ _ h6 h5, ← mul_div_assoc,
          div_eq_div_iff (mul_ne_zero h6 h5) h8]
        ring
      rw [hsum, div_sub_div _ _ h8 h7]
      congr 1
      ring
    rw [hid]
    refine div_neg_of_neg_of_pos ?_ (mul_pos
      (pow_pos (by nlinarith [hBu, hu, hB, hw] : (0:ℝ) < B ^ 2 - u ^ 2) 2)
      (pow_pos (by linarith : (0:ℝ) < B - w / 960) 2))
    have hpoly : (B ^ 2 - u ^ 2) ^ 2 - (B ^ 2 + u ^ 2) * (B - w / 960) ^ 2
        = B ^ 3 * w / 480 - 28273 * B ^ 2 * w ^ 2 / 576000000
          + B * w ^ 3 / 30000000 + 8591 * w ^ 4 / 36000000000000 := by
      rw [hu_def]
      ring
    have hpos' : 0 < (B ^ 2 - u ^ 2) ^ 2 - (B ^ 2 + u ^ 2) * (B - w / 960) ^ 2 := by
      rw [hpoly]
      have hBpos : 0 < B := by linarith
      have hbound : 28273 * B ^ 2 * w ^ 2 / 576000000 ≤ B ^ 3 * w / 960 := by
        rw [div_le_iff₀ (by norm_num : (0:ℝ) < 576000000)]
        have h1 : B ^ 2 * w * w ≤ B ^ 2 * w * (2 * B) :=
          mul_le_mul_of_nonneg_left (by linarith : w ≤ 2 * B)
            (mul_nonneg (sq_nonneg B) hw.le)
        have h2 : 0 ≤ B ^ 3 * w := by positivity
        linarith [h1, h2]
      have hmain : 0 < B ^ 3 * w / 960 := by positivity
      have hrest : 0 < B * w ^ 3 / 30000000 + 8591 * w ^ 4 / 36000000000000 := by
        positivity
      linarith [hbound, hmain, hrest]
    linarith
  obtain ⟨D, hD, hfD⟩ := intermediate_value_Icc' (by linarith : 6 * w / 25 ≤ 241 * w / 1000)
    hcont ⟨hfb.le, hfa.le⟩
  refine ⟨D, hD.1, hD.2, ?_⟩
  have : f D = 0 := hfD
  rw [hf] at this
  simp only at this
  linarith

/-- What the worker holds in claims. It owes `D` at the first date. After the
good shock it owes `D - 12w/125`, after the bad shock `D + 12w/125`, and then
the same at every later date in that branch. -/
noncomputable def debtClaims (w D : ℝ) (n : IHist Bool) : ℝ :=
  if n.1 = 0 then -D else if good n then 12 * w / 125 - D else -12 * w / 125 - D

/-- Claims plans of the two households. They sum to `K` at every node. -/
noncomputable def shockClaims (K w D : ℝ) (j : Fin 2) (n : IHist Bool) : ℝ :=
  if j = 1 then debtClaims w D n else K - debtClaims w D n

/-- Borrower limits. The worker's limit is exactly what it owes, node by node.
The lender may not borrow. -/
noncomputable def shockLimits (w D : ℝ) (j : Fin 2) (n : IHist Bool) : ℝ :=
  if j = 1 then -debtClaims w D n else 0

/-- **Witness: somebody owes at a fixed interest, with real shocks (PROVED).**
Yearly numbers. Patience differs, `24/25` against `47/50`. The worker earns a
quarter of all wages at the first date, `2/5` after the bad shock and `3/5`
after the good shock at the second date, and a half from then on. The return
on claims is `25/24` at every node, known one date ahead. At the fixed price
`24/25` the worker owes at every node and is at its borrower limit there, with
a safe unit worth no more than the price to it. The lender lends at every node
and a safe unit is worth exactly the price to it. This is a vote equilibrium
with no last date. The votes are quiet. A return that differs by shock is not
shown, and remains OPEN. -/
theorem fixed_shocks_witness :
    ∃ (K q c w D : ℝ) (z : Plan (IHist Bool)) (a d s : Fin 2 → IHist Bool → ℝ),
      0 < K ∧ 0 < w ∧ 6 * w / 25 ≤ D ∧ D ≤ 241 * w / 1000 ∧
      VoteBase (shockW K q).toVData (1 / 50) ∧ InfOK (shockW K q) (1 / 50) 0 ∧
      (shockW K q).P.β 0 = 24 / 25 ∧ (shockW K q).P.β 1 = 47 / 50 ∧
      VoteEqX (shockW K q) s c (fun _ => 24 / 25) z a d ∧
      (∀ n, d 1 n < 0 ∧ 0 < d 0 n) ∧
      (∀ n t, (shockW K q).r c z (ich n t) = 25 / 24) ∧
      (shockW K q).y c z 1 (ich ⟨0, Fin.elim0⟩ false) = 2 / 5 * w ∧
      (shockW K q).y c z 1 (ich ⟨0, Fin.elim0⟩ true) = 3 / 5 * w ∧
      (∀ n, worthX (shockW K q) c (fun _ => 24 / 25) z a d 0 n = 24 / 25) ∧
      ∀ n, worthX (shockW K q) c (fun _ => 24 / 25) z a d 1 n ≤ 24 / 25
        ∧ (24 / 25) * d 1 n = -s 1 n := by
  obtain ⟨K, q, hK, hq, hDcap, hR⟩ := rest_level
  have hb := shockW_base hK hq
  have ho := shockW_ok K q
  have hcq : capTot (shockW K q).P = q := by show ∑ _j : Fin 1, q = q; simp
  set w : ℝ := 61 / 100 * (fixedL (shockP K q)).Y q K with hw_def
  have hw : 0 < w := by
    refine mul_pos (by norm_num) ?_
    exact hb.mreg.Y_pos (by rw [← hcq]; exact capTot_pos hb.reg) hK
  obtain ⟨D, hD1, hD2, hDeq⟩ := debt_level hK.le hw
  set z : Plan (IHist Bool) := stillB K (capTot (shockW K q).P) with hz_def
  obtain ⟨eK, er, ey, eco, eiv⟩ := shock_facts hK hq hDcap hR
  rw [← hz_def] at eK er ey eco eiv
  rw [← hw_def] at ey
  set p : Fin 2 → IHist Bool → ℝ := shockClaims K w D with hp_def
  set s : Fin 2 → IHist Bool → ℝ := shockLimits w D with hs_def
  have hp1 : ∀ n, p 1 n = debtClaims w D n := fun n => rfl
  have hp0 : ∀ n, p 0 n = K - debtClaims w D n := fun n => rfl
  have hs1 : ∀ n, s 1 n = -debtClaims w D n := fun n => rfl
  have hs0 : ∀ n, s 0 n = 0 := fun n => rfl
  have hdebt_neg : ∀ n, debtClaims w D n < 0 := by
    intro n
    unfold debtClaims
    split_ifs <;> linarith
  have hdebt_low : ∀ n, -D - 12 * w / 125 ≤ debtClaims w D n := by
    intro n
    unfold debtClaims
    split_ifs <;> linarith
  have hβ0 : (shockW K q).P.β 0 = 24 / 25 := rfl
  have hβ1 : (shockW K q).P.β 1 = 47 / 50 := rfl
  -- meals in claims
  have hcons1 : ∀ n, cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
        1 (p 1) n
      = if n.1 = 0 then w / 4 + D
        else if good n then 63 * w / 125 - D / 24 else 62 * w / 125 - D / 24 := by
    intro n
    rcases Nat.eq_zero_or_pos n.1 with h0 | h0
    · have hain : ain ((shockW K q).house q) 1 (p 1) n = 0 := by
        unfold ain
        rw [show ((shockW K q).house q).tr.par n = (itree Bool).par n from rfl]
        have hp : (itree Bool).par n = none := by
          obtain ⟨t, v⟩ := n
          cases t with
          | zero => rfl
          | succ t => simp at h0
        rw [hp]
        show (shockW K q).x0 1 * K = 0
        norm_num [shockW]
      unfold cN
      rw [er, ey, hain, hp1]
      unfold shockLab debtClaims
      rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]
      norm_num
      ring
    · obtain ⟨m, t, rfl⟩ := exists_ich h0
      have hain : ain ((shockW K q).house q) 1 (p 1) (ich m t) = p 1 m := by
        unfold ain
        rw [show ((shockW K q).house q).tr.par (ich m t) = (itree Bool).par (ich m t)
          from rfl, show (itree Bool).par (ich m t) = some m from ipar_ich m t]
      unfold cN
      rw [er, ey, hain, hp1, hp1]
      by_cases hm : m.1 = 0
      · have hn : (ich m t).1 = 1 := by show m.1 + 1 = 1; omega
        unfold shockLab debtClaims
        rw [ite_eq_right (by omega : (ich m t).1 ≠ 0), ite_eq_left hn, good_ich, ite_eq_left hm,
          ite_eq_left hm, ite_eq_right (by omega : (ich m t).1 ≠ 0),
          ite_eq_right (by omega : (ich m t).1 ≠ 0)]
        cases t <;> norm_num <;> ring
      · have hn0 : (ich m t).1 ≠ 0 := by show m.1 + 1 ≠ 0; omega
        have hn1 : (ich m t).1 ≠ 1 := by show m.1 + 1 ≠ 1; omega
        unfold shockLab debtClaims
        rw [ite_eq_right hn0, ite_eq_right hn1, good_ich, ite_eq_right hm, ite_eq_right hm, ite_eq_right hn0]
        split_ifs <;> ring
  have hcons0 : ∀ n, cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
        0 (p 0) n
      = if n.1 = 0 then K / 24 + 3 * w / 4 - D
        else if good n then K / 24 + 62 * w / 125 + D / 24
        else K / 24 + 63 * w / 125 + D / 24 := by
    intro n
    rcases Nat.eq_zero_or_pos n.1 with h0 | h0
    · have hain : ain ((shockW K q).house q) 0 (p 0) n = K := by
        unfold ain
        rw [show ((shockW K q).house q).tr.par n = (itree Bool).par n from rfl]
        have hp : (itree Bool).par n = none := by
          obtain ⟨t, v⟩ := n
          cases t with
          | zero => rfl
          | succ t => simp at h0
        rw [hp]
        show (shockW K q).x0 0 * K = K
        norm_num [shockW]
      unfold cN
      rw [er, ey, hain, hp0]
      unfold shockLab debtClaims
      rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left h0]
      norm_num
      ring
    · obtain ⟨m, t, rfl⟩ := exists_ich h0
      have hain : ain ((shockW K q).house q) 0 (p 0) (ich m t) = p 0 m := by
        unfold ain
        rw [show ((shockW K q).house q).tr.par (ich m t) = (itree Bool).par (ich m t)
          from rfl, show (itree Bool).par (ich m t) = some m from ipar_ich m t]
      unfold cN
      rw [er, ey, hain, hp0, hp0]
      by_cases hm : m.1 = 0
      · have hn : (ich m t).1 = 1 := by show m.1 + 1 = 1; omega
        unfold shockLab debtClaims
        rw [ite_eq_right (by omega : (ich m t).1 ≠ 0), ite_eq_left hn, good_ich, ite_eq_left hm,
          ite_eq_left hm, ite_eq_right (by omega : (ich m t).1 ≠ 0),
          ite_eq_right (by omega : (ich m t).1 ≠ 0)]
        cases t <;> norm_num <;> ring
      · have hn0 : (ich m t).1 ≠ 0 := by show m.1 + 1 ≠ 0; omega
        have hn1 : (ich m t).1 ≠ 1 := by show m.1 + 1 ≠ 1; omega
        unfold shockLab debtClaims
        rw [ite_eq_right hn0, ite_eq_right hn1, good_ich, ite_eq_right hm, ite_eq_right hm, ite_eq_right hn0]
        split_ifs <;> ring
  have hpos : ∀ j n, 0 < cN ((shockW K q).house q) ((shockW K q).r q z)
      ((shockW K q).y q z) j (p j) n := by
    intro j n
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hcons0]
      split_ifs <;> linarith
    · rw [hcons1]
      split_ifs <;> linarith
  -- marginal utility weights in claims
  have hmuC : ∀ j n, muC (shockW K q) q z p j n
      = (shockW K q).P.β j ^ n.1 * (1 / 2) ^ n.1
        * cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z) j (p j) n
          ^ (-2 : ℝ) := by
    intro j n
    unfold muC
    rfl
  have hmu_pos : ∀ j n, 0 < muC (shockW K q) q z p j n := by
    intro j n
    rw [hmuC]
    refine mul_pos (mul_pos (pow_pos ?_ _) (by positivity))
      (Real.rpow_pos_of_pos (hpos j n) _)
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hβ0]; norm_num
    · rw [hβ1]; norm_num
  have hcons_child : ∀ j n t, n.1 ≠ 0 →
      cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z) j (p j) (ich n t)
        = cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z) j (p j) n := by
    intro j n t hn
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hcons0, hcons0, ite_eq_right hn, ite_eq_right (by show n.1 + 1 ≠ 0; omega),
        good_ich, ite_eq_right hn]
    · rw [hcons1, hcons1, ite_eq_right hn, ite_eq_right (by show n.1 + 1 ≠ 0; omega),
        good_ich, ite_eq_right hn]
  have hsum_child : ∀ j n, n.1 ≠ 0 →
      (∑ t, muC (shockW K q) q z p j (ich n t))
        = (shockW K q).P.β j * muC (shockW K q) q z p j n := by
    intro j n hn
    rw [Fintype.sum_bool, hmuC, hmuC, hmuC, hcons_child j n false hn,
      hcons_child j n true hn]
    show (shockW K q).P.β j ^ (n.1 + 1) * (1 / 2) ^ (n.1 + 1) * _ 
        + (shockW K q).P.β j ^ (n.1 + 1) * (1 / 2) ^ (n.1 + 1) * _
      = (shockW K q).P.β j * ((shockW K q).P.β j ^ n.1 * (1 / 2) ^ n.1 * _)
    rw [pow_succ, pow_succ]
    ring
  -- the Euler bracket, at the root and after it
  have hbracket : ∀ j n,
      25 / 24 * (∑ t, muC (shockW K q) q z p j (ich n t)) - muC (shockW K q) q z p j n ≤ 0
      ∧ (j = 0 → 25 / 24 * (∑ t, muC (shockW K q) q z p j (ich n t))
          - muC (shockW K q) q z p j n = 0) := by
    intro j n
    by_cases hn : n.1 = 0
    · -- root: children are the two branches
      have hroot : ∀ j, muC (shockW K q) q z p j n
          = cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z) j (p j) n
            ^ (-2 : ℝ) := by
        intro j
        rw [hmuC, hn]
        simp only [pow_zero, one_mul]
      have hchild : ∀ j (t : Bool), muC (shockW K q) q z p j (ich n t)
          = (shockW K q).P.β j / 2
            * cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z) j (p j)
                (ich n t) ^ (-2 : ℝ) := by
        intro j t
        rw [hmuC]
        show (shockW K q).P.β j ^ (n.1 + 1) * (1 / 2) ^ (n.1 + 1) * _ = _
        rw [hn]
        norm_num only [pow_one]
        ring
      have hcn : ∀ t : Bool, (ich n t).1 ≠ 0 ∧ good (ich n t) = t := fun t =>
        ⟨by show n.1 + 1 ≠ 0; omega, by rw [good_ich, ite_eq_left hn]⟩
      rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
      · have hcroot : cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
            0 (p 0) n = K / 24 + 3 * w / 4 - D := by rw [hcons0, ite_eq_left hn]
        have hcbad : cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
            0 (p 0) (ich n false) = K / 24 + 63 * w / 125 + D / 24 := by
          rw [hcons0, ite_eq_right (hcn false).1, ite_eq_right (by rw [(hcn false).2]; simp)]
        have hcgood : cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
            0 (p 0) (ich n true) = K / 24 + 62 * w / 125 + D / 24 := by
          rw [hcons0, ite_eq_right (hcn true).1, ite_eq_left (by rw [(hcn true).2])]
        have heq : 25 / 24 * (∑ t, muC (shockW K q) q z p 0 (ich n t))
            - muC (shockW K q) q z p 0 n = 0 := by
          rw [Fintype.sum_bool, hchild, hchild, hroot, hcroot, hcbad, hcgood, hβ0]
          have e1 : ∀ x : ℝ, x ^ (-2 : ℝ) = 1 / x ^ 2 := fun x => by
            rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
            simp [zpow_neg, one_div]
          rw [e1, e1, e1]
          linarith [hDeq]
        exact ⟨heq.le, fun _ => heq⟩
      · have hcroot : cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
            1 (p 1) n = w / 4 + D := by rw [hcons1, ite_eq_left hn]
        have hcbad : cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
            1 (p 1) (ich n false) = 62 * w / 125 - D / 24 := by
          rw [hcons1, ite_eq_right (hcn false).1, ite_eq_right (by rw [(hcn false).2]; simp)]
        have hcgood : cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
            1 (p 1) (ich n true) = 63 * w / 125 - D / 24 := by
          rw [hcons1, ite_eq_right (hcn true).1, ite_eq_left (by rw [(hcn true).2])]
        refine ⟨?_, fun h => absurd h (by norm_num)⟩
        rw [Fintype.sum_bool, hchild, hchild, hroot, hcroot, hcbad, hcgood, hβ1]
        have e1 : ∀ x : ℝ, 0 < x → x ^ (-2 : ℝ) = 1 / x ^ 2 := fun x hx => by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
            Real.rpow_natCast]
          simp [one_div]
        have hbad_pos : 0 < 62 * w / 125 - D / 24 := by linarith
        have hgood_pos : 0 < 63 * w / 125 - D / 24 := by linarith
        have hroot_pos : 0 < w / 4 + D := by linarith
        rw [e1 _ hbad_pos, e1 _ hgood_pos, e1 _ hroot_pos]
        have hbad_low : 11663 * w / 24000 ≤ 62 * w / 125 - D / 24 := by linarith
        have hgood_low : 11855 * w / 24000 ≤ 63 * w / 125 - D / 24 := by linarith
        have hroot_high : w / 4 + D ≤ 491 * w / 1000 := by linarith
        have h1 : 1 / (62 * w / 125 - D / 24) ^ 2 ≤ 1 / (11663 * w / 24000) ^ 2 :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) hbad_low 2)
        have h2 : 1 / (63 * w / 125 - D / 24) ^ 2 ≤ 1 / (11855 * w / 24000) ^ 2 :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) hgood_low 2)
        have h3 : 1 / (491 * w / 1000) ^ 2 ≤ 1 / (w / 4 + D) ^ 2 :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ hroot_pos.le hroot_high 2)
        have hnum : (25 / 24) * (47 / 50 / 2 * ((24000 / 11663) ^ 2 + (24000 / 11855) ^ 2))
            ≤ (1000 / 491) ^ 2 := by norm_num
        have hscale : (25 / 24) * (47 / 50 / 2
              * (1 / (11663 * w / 24000) ^ 2 + 1 / (11855 * w / 24000) ^ 2))
            ≤ 1 / (491 * w / 1000) ^ 2 := by
          have hw' : w ≠ 0 := hw.ne'
          have eL : (25 / 24) * (47 / 50 / 2
                * (1 / (11663 * w / 24000) ^ 2 + 1 / (11855 * w / 24000) ^ 2))
              = ((25 / 24) * (47 / 100)
                * ((24000 / 11663) ^ 2 + (24000 / 11855) ^ 2)) / w ^ 2 := by
            field_simp
            ring
          have eR : 1 / (491 * w / 1000) ^ 2 = (1000 / 491) ^ 2 / w ^ 2 := by
            field_simp
          rw [eL, eR]
          gcongr
          norm_num
        linarith [h1, h2, h3, hscale]
    · rw [hsum_child j n hn]
      rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
      · have heq : 25 / 24 * ((shockW K q).P.β 0 * muC (shockW K q) q z p 0 n)
            - muC (shockW K q) q z p 0 n = 0 := by rw [hβ0]; ring
        exact ⟨heq.le, fun _ => heq⟩
      · refine ⟨?_, fun h => absurd h (by norm_num)⟩
        rw [hβ1]
        have := hmu_pos 1 n
        linarith
  -- terminal term
  have hterm : ∀ j, Tendsto (fun N => dat N fun n => muC (shockW K q) q z p j n
      * (p j n + s j n)) atTop (𝓝 0) := by
    intro j
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · -- lender: meals are at least `49w/100`, claims at most `K + D + 12w/125`
      set C : ℝ := (49 * w / 100) ^ (-2 : ℝ) * (K + D + 12 * w / 125) with hC_def
      have hC : 0 ≤ C := by
        refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith)
      refine squeeze_zero (fun N => ?_) (fun N => ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 24 / 25) (by norm_num)).mul_const C)
      · unfold dat
        refine sum_nonneg fun h _ => mul_nonneg (hmu_pos 0 ⟨N, h⟩).le ?_
        rw [hp0, hs0]
        have := hdebt_neg ⟨N, h⟩
        linarith
      · have hbound : ∀ h : Fin N → Bool,
            muC (shockW K q) q z p 0 ⟨N, h⟩ * (p 0 ⟨N, h⟩ + s 0 ⟨N, h⟩)
              ≤ (24 / 25) ^ N * C * (1 / 2) ^ N := by
          intro h
          have hc_low : 49 * w / 100
              ≤ cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z)
                  0 (p 0) ⟨N, h⟩ := by
            rw [hcons0]
            split_ifs <;> linarith
          have hmu_le : muC (shockW K q) q z p 0 ⟨N, h⟩
              ≤ (24 / 25) ^ N * (1 / 2) ^ N * (49 * w / 100) ^ (-2 : ℝ) := by
            rw [hmuC, hβ0]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow_of_nonpos (by positivity) hc_low (by norm_num)
          have hp_le : p 0 ⟨N, h⟩ + s 0 ⟨N, h⟩ ≤ K + D + 12 * w / 125 := by
            rw [hp0, hs0]
            have := hdebt_low ⟨N, h⟩
            linarith
          have hp_nonneg : 0 ≤ p 0 ⟨N, h⟩ + s 0 ⟨N, h⟩ := by
            rw [hp0, hs0]
            have := hdebt_neg ⟨N, h⟩
            linarith
          calc muC (shockW K q) q z p 0 ⟨N, h⟩ * (p 0 ⟨N, h⟩ + s 0 ⟨N, h⟩)
              ≤ ((24 / 25) ^ N * (1 / 2) ^ N * (49 * w / 100) ^ (-2 : ℝ))
                * (K + D + 12 * w / 125) :=
                mul_le_mul hmu_le hp_le hp_nonneg (by positivity)
            _ = (24 / 25) ^ N * C * (1 / 2) ^ N := by rw [hC_def]; ring
        unfold dat
        calc (∑ h : Fin N → Bool, muC (shockW K q) q z p 0 ⟨N, h⟩
              * (p 0 ⟨N, h⟩ + s 0 ⟨N, h⟩))
            ≤ ∑ _h : Fin N → Bool, (24 / 25) ^ N * C * (1 / 2) ^ N :=
              sum_le_sum fun h _ => hbound h
          _ = (24 / 25) ^ N * C := by
              rw [sum_const, card_univ]
              simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                nsmul_eq_mul]
              rw [show (1 / 2 : ℝ) ^ N = (2 ^ N)⁻¹ by rw [one_div, inv_pow]]
              field_simp
              push_cast
              ring
    · have : (fun N => dat N fun n => muC (shockW K q) q z p 1 n * (p 1 n + s 1 n))
          = fun _ => 0 := by
        funext N
        unfold dat
        refine sum_eq_zero fun h _ => ?_
        show muC (shockW K q) q z p 1 ⟨N, h⟩ * (p 1 ⟨N, h⟩ + s 1 ⟨N, h⟩) = 0
        rw [hp1, hs1]
        simp
      exact this.symm ▸ tendsto_const_nhds
  -- allocation in claims
  have hAllocF : AllocF (shockW K q) s q z p := by
    refine ⟨?_, hpos, ?_, ?_, ?_, ?_, ?_⟩
    · intro j n
      refine ⟨?_, fun hκ => absurd hκ one_ne_zero⟩
      rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
      · show 0 ≤ p 0 n + s 0 n
        rw [hp0, hs0]
        have := hdebt_neg n
        linarith
      · show 0 ≤ p 1 n + s 1 n
        rw [hp1, hs1]
        simp
    · refine claims_best_of_euler hb ho er hpos (fun j n b hbnd => ?_) hterm
      rcases hbracket j n with ⟨h1, h2⟩
      rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
      · rw [h2 rfl]
        simp
      · refine mul_nonpos_of_nonpos_of_nonneg h1 ?_
        rw [hs1] at hbnd
        rw [hp1]
        linarith
    · intro n
      show z n 0 = ∑ j, p j n
      rw [Fin.sum_univ_two, hp0, hp1]
      show K = (K - debtClaims w D n) + debtClaims w D n
      ring
    · intro n
      show z n 1 = capOut ((shockW K q).full q) plain z n
      rw [eco n]
      rfl
    · intro n
      show z n 2 ∈ Set.Icc ((shockW K q).lo n) ((shockW K q).hi n)
      exact ⟨le_rfl, le_rfl⟩
    · intro n
      show z n 3 ∈ Set.Icc (0 : ℝ) 1
      exact ⟨le_rfl, zero_le_one⟩
  -- fixed loans, by `claims_to_fixed`
  set d : Fin 2 → IHist Bool → ℝ :=
    fun j n => 25 / 24 * (p j n - keepClaims p j n) with hd_def
  have hs_nonneg : ∀ j n, 0 ≤ s j n := by
    intro j n
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hs0]
    · rw [hs1]
      have := hdebt_neg n
      linarith
  have hsafe : Safe (shockW K q) s q (fun _ => 1 / (25 / 24)) z := by
    intro j n t
    rw [ey]
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hs0]
      simp only [zero_div]
      refine mul_nonneg ?_ hw.le
      unfold shockLab
      split_ifs <;> norm_num
    · rw [hs1]
      have hlab : 2 / 5 ≤ shockLab 1 (ich n t) := by
        unfold shockLab
        by_cases hn : n.1 = 0
        · have h1 : (ich n t).1 = 1 := by show n.1 + 1 = 1; omega
          rw [ite_eq_right (by omega : (ich n t).1 ≠ 0), ite_eq_left h1, good_ich, ite_eq_left hn]
          cases t <;> norm_num
        · rw [ite_eq_right (by show n.1 + 1 ≠ 0; omega),
            ite_eq_right (by show n.1 + 1 ≠ 1; omega)]
          norm_num
      have hdebt : -debtClaims w D n ≤ D + 12 * w / 125 := by
        have := hdebt_low n
        linarith
      have h1 : (-debtClaims w D n) / (1 / (25 / 24)) ≤ 2 / 5 * w := by
        rw [div_div_eq_mul_div, div_one]
        linarith [hdebt, hw, hD2]
      exact h1.trans (mul_le_mul_of_nonneg_right hlab hw.le)
  have hAllocX : AllocX (shockW K q) s q (fun _ => 24 / 25) z (keepClaims p) d := by
    have h1 := claims_to_fixed (rr := fun _ => 25 / 24) hAllocF hs_nonneg
      (fun _ => rfl) (fun n => hK) (fun n t => er (ich n t))
      (fun _ => by norm_num) hsafe
    have hprice : (fun _ : IHist Bool => 1 / (25 / 24 : ℝ)) = fun _ => 24 / 25 := by
      funext n
      norm_num
    rw [hprice] at h1
    exact h1
  have hVote : VoteEqX (shockW K q) s q (fun _ => 24 / 25) z (keepClaims p) d := by
    refine quiet_votes hb (fun n => hK) hAllocX (fun n τ hτ => ?_)
      (fun n θ _ => eiv (keepClaims p) n θ)
    have hτ' : τ = z n 2 := le_antisymm hτ.2 hτ.1
    funext i m
    unfold ySplit VInf.y
    rw [hτ', sub_self, zero_mul, zero_mul, ite_self, add_zero]
  -- claims held, loans, and worths
  have hkeep1 : ∀ n, keepClaims p 1 n = 0 := by
    intro n
    unfold keepClaims
    rw [hp1, max_eq_left (hdebt_neg n).le, mul_zero]
  have hkeep0 : ∀ n, keepClaims p 0 n = K := by
    intro n
    unfold keepClaims lentPart
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hp0, hp1,
      max_eq_left (show -(K - debtClaims w D n) ≤ 0 by
        have := hdebt_neg n; linarith),
      max_eq_right (show (0 : ℝ) ≤ -debtClaims w D n by
        have := hdebt_neg n; linarith),
      max_eq_right (show (0 : ℝ) ≤ K - debtClaims w D n by
        have := hdebt_neg n; linarith),
      max_eq_left (hdebt_neg n).le]
    have hne : K - debtClaims w D n ≠ 0 := by
      have := hdebt_neg n
      linarith [hK]
    field_simp
    ring_nf
    field_simp
    ring
  have hd1 : ∀ n, d 1 n = 25 / 24 * debtClaims w D n := by
    intro n
    show 25 / 24 * (p 1 n - keepClaims p 1 n) = _
    rw [hp1, hkeep1, sub_zero]
  have hd0 : ∀ n, d 0 n = 25 / 24 * (-debtClaims w D n) := by
    intro n
    show 25 / 24 * (p 0 n - keepClaims p 0 n) = _
    rw [hp0, hkeep0]
    ring
  have hcd : ∀ j n, cN ((shockW K q).house q) ((shockW K q).r q z)
        (yF (fun _ => 24 / 25) d ((shockW K q).y q z)) j (keepClaims p j) n
      = cN ((shockW K q).house q) ((shockW K q).r q z) ((shockW K q).y q z) j (p j) n := by
    intro j n
    have h1 := eats_same ((shockW K q).house q) rfl (rr := fun _ => 25 / 24)
      (fun n t => er (ich n t)) (fun _ => by norm_num) ((shockW K q).y q z)
      (keepClaims p j) d j n
    have hprice : (fun _ : IHist Bool => 1 / (25 / 24 : ℝ)) = fun _ => 24 / 25 := by
      funext n
      norm_num
    rw [hprice] at h1
    rw [h1]
    congr 1
    funext m
    show keepClaims p j m + 1 / (25 / 24) * d j m = p j m
    show keepClaims p j m + 1 / (25 / 24)
        * (25 / 24 * (p j m - keepClaims p j m)) = p j m
    field_simp
    ring
  have hmuX : ∀ j n, muX (shockW K q) q (fun _ => 24 / 25) z (keepClaims p) d j n
      = muC (shockW K q) q z p j n := by
    intro j n
    unfold muX muC
    rw [hcd]
  have hworth : ∀ j n, worthX (shockW K q) q (fun _ => 24 / 25) z (keepClaims p) d j n
      = (∑ t, muC (shockW K q) q z p j (ich n t)) / muC (shockW K q) q z p j n := by
    intro j n
    unfold worthX
    rw [hmuX]
    congr 1
    exact sum_congr rfl fun t _ => hmuX j (ich n t)
  refine ⟨K, q, q, w, D, z, keepClaims p, d, s, hK, hw, hD1, hD2, hb, ho, hβ0, hβ1,
    hVote, fun n => ⟨?_, ?_⟩, fun n t => er (ich n t), ?_, ?_, fun n => ?_, fun n => ⟨?_, ?_⟩⟩
  · rw [hd1]
    exact mul_neg_of_pos_of_neg (by norm_num) (hdebt_neg n)
  · rw [hd0]
    exact mul_pos (by norm_num) (by linarith [hdebt_neg n])
  · rw [ey]
    show shockLab 1 (ich ⟨0, Fin.elim0⟩ false) * w = 2 / 5 * w
    unfold shockLab
    rw [ite_eq_right (by decide : (ich ⟨0, Fin.elim0⟩ false).1 ≠ 0),
      ite_eq_left (by rfl : (ich ⟨0, Fin.elim0⟩ false).1 = 1), good_ich,
      ite_eq_left rfl]
    norm_num
  · rw [ey]
    show shockLab 1 (ich ⟨0, Fin.elim0⟩ true) * w = 3 / 5 * w
    unfold shockLab
    rw [ite_eq_right (by decide : (ich ⟨0, Fin.elim0⟩ true).1 ≠ 0),
      ite_eq_left (by rfl : (ich ⟨0, Fin.elim0⟩ true).1 = 1), good_ich,
      ite_eq_left rfl]
    norm_num
  · rw [hworth, div_eq_iff (hmu_pos 0 n).ne']
    have h1 := (hbracket 0 n).2 rfl
    linarith
  · rw [hworth, div_le_iff₀ (hmu_pos 1 n)]
    have h1 := (hbracket 1 n).1
    linarith
  · rw [hd1, hs1]
    ring



end Witness



/-! ## The yearly economy in which the return differs by shock -/

section Differing

/-- The price of a safe unit in the differing-return economy: the reciprocal of
the return at every node but the second date, `41177/39600`. -/
noncomputable def diffQ : ℝ := 39600 / 41177

/-- The levy. Nothing after the good shock at the second date, `1/50` after the
bad shock, `1/100` at every other node. This is what makes the return differ. -/
noncomputable def diffLam (n : IHist Bool) : ℝ :=
  if n.1 = 1 then if good n then 0 else 1 / 50 else 1 / 100

/-- Labour parts. A quarter for the worker at the first date, a half after the
good shock and `29/61` after the bad shock at the second date, a half from then
on. The second-date parts make the lender's income there the same after either
shock: its part is a half of wages `62Y/100` after the good shock, and `32/61`
of wages `61Y/100` less the levy part `Y/100` of capital income after the bad
shock, and both are `31Y/100` before the return on capital brought in. -/
noncomputable def diffLab (j : Fin 2) (n : IHist Bool) : ℝ :=
  if n.1 = 0 then ![3 / 4, 1 / 4] j
  else if n.1 = 1 then (if good n then ![1 / 2, 1 / 2] j else ![32 / 61, 29 / 61] j)
  else 1 / 2

/-- The yearly primitives, with patience `diffQ` and `17/20`. -/
noncomputable def diffP (K q : ℝ) : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { restP K q with β := ![diffQ, 17 / 20] }

/-- The yearly economy on the shock tree. The split of the levy is fixed at a
half, financing is open, each shock has chance a half, and the first household
holds all first claims. -/
noncomputable def diffW (K q : ℝ) : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { twinD q (1 / 2) (1 / 2) 0 with
    P := diffP K q, prod := fixedL (diffP K q), x0 := ![1, 0]
    lam := diffLam, kap := fun _ => 1, pr := fun n => (1 / 2) ^ n.1
    lq := 1 / 2, lab := diffLab
    keep :=
      { lq_pos := by norm_num
        lq_le := by norm_num
        lab_low := fun j n => by
          show 1 / 2 * (1 / 2 : ℝ) ≤ diffLab j n
          unfold diffLab
          split_ifs <;> fin_cases j <;> norm_num
        lab_sum := fun _ n => by
          unfold diffLab
          split_ifs <;> norm_num [Fin.sum_univ_two]
        lab_shut := fun _ _ _ h0 _ => absurd h0 one_ne_zero
        lo_ge := fun _ => le_rfl
        lo_le := fun h _ => h
        hi_le := fun _ => le_rfl
        quota := fun h _ => h
        cont := fun h _ j => h j } }

theorem diffP_regular {K q : ℝ} (hK : 0 < K) (hq : 0 < q) : Regular (diffP K q) :=
  { restP_regular hK hq with
    β_pos := fun j => by fin_cases j <;> norm_num [diffP, diffQ] }

theorem diffW_base {K q : ℝ} (hK : 0 < K) (hq : 0 < q) :
    VoteBase (diffW K q).toVData (1 / 50) :=
  { twinD_base (q := q) (lo := 1 / 2) (hi := 1 / 2) (d := 0) hq (by norm_num) le_rfl
      (by norm_num) le_rfl one_pos with
    reg := diffP_regular hK hq
    mreg := fixedL_reg (diffP_regular hK hq) (by norm_num [diffP, restP, twinP, scarceP, ordP])
    top := fixedL_top (diffP_regular hK hq) (by norm_num [diffP, restP, twinP, scarceP, ordP])
    β_lt_one := fun j => by
      show (diffP K q).β j < 1
      fin_cases j <;> norm_num [diffP, diffQ]
    able := fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)
    x0_nonneg := fun j => by
      show 0 ≤ (![1, 0] : Fin 2 → ℝ) j
      fin_cases j <;> norm_num
    x0_sum := by show ∑ j, (![1, 0] : Fin 2 → ℝ) j = 1; rw [Fin.sum_univ_two]; simp }

theorem diffW_ok (K q : ℝ) : InfOK (diffW K q) (1 / 50) 0 where
  lam_nonneg := fun n => by
    show (0 : ℝ) ≤ diffLam n
    unfold diffLam
    split_ifs <;> norm_num
  lam_le := fun n => by
    show diffLam n ≤ 1 / 50
    unfold diffLam
    split_ifs <;> norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [diffW]
  pr_pos := fun n => by show 0 < (1 / 2 : ℝ) ^ n.1; positivity
  pr_root := fun _ => rfl
  pr_sum := fun n => by
    show (∑ t : Bool, (1 / 2 : ℝ) ^ (ich n t).1) = (1 / 2) ^ n.1
    rw [Fintype.sum_bool]
    show (1 / 2 : ℝ) ^ (n.1 + 1) + (1 / 2) ^ (n.1 + 1) = (1 / 2) ^ n.1
    rw [pow_succ]
    ring

/-- Capital, capacity, split and share that do not move. The split is a half. -/
noncomputable def diffZ (K C : ℝ) : Plan (IHist Bool) := fun _ => ![K, C, 1 / 2, 0]

/-- Prices, incomes and ballots of the differing-return economy at rest. The
return is `25/24 - diffLam n * Y / (2K)`, so it is `25/24` after the good shock
at the second date, lower after the bad shock, and `41177/39600` at every other
node. Wages are `(62/100 - diffLam n / 2) * Y`. -/
theorem diff_facts {K q : ℝ} (hK : 0 < K) (hq : 0 < q)
    (hD : (fixedL (restP K q)).D K = q)
    (hR : 24 / 25 * (33 / 100 * (fixedL (restP K q)).Y q K / K + 23 / 25) = 1) :
    let z := diffZ K (capTot (diffW K q).P)
    let Y := (fixedL (restP K q)).Y q K
    (∀ n, kN ((diffW K q).full q) plain z n = K)
      ∧ (∀ n, (diffW K q).r q z n = 25 / 24 - diffLam n * Y / (2 * K))
      ∧ (∀ j n, (diffW K q).y q z j n = diffLab j n * (62 / 100 - diffLam n / 2) * Y)
      ∧ (∀ n, capOut ((diffW K q).full q) plain z n = capTot (diffW K q).P)
      ∧ ∀ (a : Fin 2 → IHist Bool → ℝ) n θ,
          yInv ((diffW K q).full q) plain z a n θ = (diffW K q).y q z := by
  intro z Y
  have hb := diffW_base hK hq
  have hcq : capTot (diffW K q).P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : ((diffW K q).full q).prod.α = 33 / 100 := by
    show (diffP K q).α = 33 / 100
    norm_num [diffP, restP, twinP, scarceP, ordP]
  have eδ : ((diffW K q).full q).P.δ = 2 / 25 := by
    show (diffP K q).δ = 2 / 25
    norm_num [diffP, restP, twinP, scarceP, ordP]
  have eω : ((diffW K q).full q).prod.ω = 62 / 100 := by
    show 1 - (diffP K q).α - (diffP K q).γ = 62 / 100
    norm_num [diffP, restP, twinP, scarceP, ordP]
  have hY : ((diffW K q).full q).prod.Y q K = (fixedL (restP K q)).Y q K := rfl
  have hD' : (diffW K q).prod.D K ≤ capTot (diffP K q) := by
    show (fixedL (diffP K q)).D K ≤ capTot (diffP K q)
    rw [show capTot (diffP K q) = q from hcq]
    have h1 : (fixedL (diffP K q)).D K = (fixedL (restP K q)).D K := rfl
    rw [h1, hD]
  have eK : ∀ n, kN ((diffW K q).full q) plain z n = K := fun n => by
    unfold kN
    rcases ((diffW K q).full q).tr.par n with _ | m <;> rfl
  have eC : ∀ n, cap ((diffW K q).full q) z n = capTot (diffW K q).P := fun n => by
    unfold cap
    rcases ((diffW K q).full q).tr.par n with _ | m <;> rfl
  have ern : ∀ n, rnN ((diffW K q).full q) plain z n = 0 := fun n => by
    unfold rnN
    rw [eK, eC]
    have hC : 0 < capTot (diffP K q) := by
      rw [show capTot (diffP K q) = q from hcq]
      exact hq
    show (diffW K q).prod.rn (capTot (diffP K q)) K = 0
    have hnn : 0 ≤ (diffW K q).prod.rn (capTot (diffP K q)) K :=
      hb.mreg.rn_nonneg hC hK
    have hiff : 0 < (diffW K q).prod.rn (capTot (diffP K q)) K
        ↔ capTot (diffP K q) < (diffW K q).prod.D K :=
      hb.mreg.rn_pos_iff hC hK
    refine le_antisymm (not_lt.1 fun h' => ?_) hnn
    linarith [hiff.1 h', hD']
  have ebase : ∀ n, baseN ((diffW K q).full q) z n = 0 := fun n => by
    unfold baseN
    rw [eC, show ((diffW K q).full q).dc = 0 from rfl,
      show ((diffW K q).full q).cl n = q from rfl, hcq]
    simp
  have etop : ∀ n, topN ((diffW K q).full q) plain z n = 0 := fun n => by
    unfold topN
    rw [ern]
    exact min_eq_left (mul_nonneg hb.bc_pos.le (le_max_left _ _))
  have esp : ∀ n θ, spN ((diffW K q).full q) plain z n θ = 0 := fun n θ => by
    unfold spN
    rw [ebase, etop]
    split_ifs <;> ring
  have ei : ∀ n, iN ((diffW K q).full q) plain z n = 0 := fun n => esp n _
  refine ⟨eK, fun n => ?_, fun j n => ?_, fun n => ?_, fun a n θ => ?_⟩
  · show capI ((diffW K q).full q) plain z n / kN ((diffW K q).full q) plain z n
      = 25 / 24 - diffLam n * Y / (2 * K)
    unfold capI yN
    rw [ern, ei, eK, eC, hcq, show z n 2 = 1 / 2 from rfl,
      show ((diffW K q).full q).lam n = diffLam n from rfl, eα, eδ, hY]
    have hK' : K ≠ 0 := hK.ne'
    have hR2 : 33 / 100 * Y + 23 / 25 * K = 25 / 24 * K := by
      have h1 := congrArg (· * K) hR
      field_simp at h1
      linarith [h1]
    field_simp
    linarith [hR2]
  · show diffLab j n * wgN ((diffW K q).full q) plain z n
      = diffLab j n * (62 / 100 - diffLam n / 2) * Y
    rw [show diffLab j n * (62 / 100 - diffLam n / 2) * Y
        = diffLab j n * ((62 / 100 - diffLam n / 2) * Y) by ring]
    congr 1
    unfold wgN yN
    rw [eK, eC, hcq, show z n 2 = 1 / 2 from rfl,
      show ((diffW K q).full q).lam n = diffLam n from rfl, eω, hY]
    ring
  · unfold capOut
    rw [ite_eq_left (inner_full n), ei, eC]
    show (1 - ((diffW K q).full q).dc) * capTot (diffW K q).P + 0 / ((diffW K q).full q).bc
      = capTot (diffW K q).P
    rw [show ((diffW K q).full q).dc = 0 from rfl]
    simp
  · funext i m
    unfold yInv
    have e1 : capTh ((diffW K q).full q) plain z n θ
        = capTh ((diffW K q).full q) plain z n (z n 3) := by
      unfold capTh
      rw [esp, esp]
    rw [ei, esp, e1, sub_self, sub_self, mul_zero, ite_self, ite_self, add_zero, add_zero]
    rfl

set_option maxHeartbeats 1600000 in
/-- **Witness: somebody owes at a fixed interest, and the return differs by
shock (PROVED).** Yearly numbers. The levy is `0` after the good shock at the
second date, `1/50` after the bad shock and `1/100` at every other node, and
the split is fixed at a half, so the return on claims is `25/24` after the good
shock, `2569/2475` after the bad shock and `41177/39600` at every other node.
Patience is `39600/41177`, the reciprocal of that last return, against `17/20`.
At the fixed price `39600/41177` the worker owes at every node and is at its
borrower limit there, with a safe unit worth less than the price to it; the
amount due after the first date is the same whichever shock comes. The lender
holds all the claims, lends at every node, eats the same meal at every node,
and a safe unit is worth exactly the price to it. The worker's meal at the
second date is `Y/100` above its meal at every other node after the good shock
and `Y/100` below it after the bad shock, paid for by its pay there. This is a
vote equilibrium with no last date. The votes are quiet. Existence in general
from differing patience alone remains OPEN. A return that differs at every
date is `fixed_repeated_shocks_witness` below. -/
theorem fixed_differing_return_witness :
    ∃ (K q c Y X0 X1 : ℝ) (z : Plan (IHist Bool)) (a d s : Fin 2 → IHist Bool → ℝ),
      0 < K ∧ 0 < Y ∧ 0 < X0 ∧ X0 < X1 ∧
      VoteBase (diffW K q).toVData (1 / 50) ∧ InfOK (diffW K q) (1 / 50) 0 ∧
      (diffW K q).P.β 0 = diffQ ∧ (diffW K q).P.β 1 = 17 / 20 ∧
      VoteEqX (diffW K q) s c (fun _ => diffQ) z a d ∧
      (∀ n, d 1 n < 0 ∧ 0 < d 0 n) ∧
      (diffW K q).r c z (ich ⟨0, Fin.elim0⟩ true) = 25 / 24 ∧
      (diffW K q).r c z (ich ⟨0, Fin.elim0⟩ false) = 2569 / 2475 ∧
      (diffW K q).r c z (ich ⟨0, Fin.elim0⟩ true)
        ≠ (diffW K q).r c z (ich ⟨0, Fin.elim0⟩ false) ∧
      (diffW K q).y c z 1 (ich ⟨0, Fin.elim0⟩ true) = 31 * Y / 100 ∧
      (diffW K q).y c z 1 (ich ⟨0, Fin.elim0⟩ false) = 29 * Y / 100 ∧
      (∀ n, worthX (diffW K q) c (fun _ => diffQ) z a d 0 n = diffQ) ∧
      ∀ n, worthX (diffW K q) c (fun _ => diffQ) z a d 1 n ≤ diffQ
        ∧ diffQ * d 1 n = -s 1 n := by
  obtain ⟨K, q, hK, hq, hDcap, hR⟩ := rest_level
  have hb := diffW_base hK hq
  have ho := diffW_ok K q
  have hcq : capTot (diffW K q).P = q := by show ∑ _j : Fin 1, q = q; simp
  set Y : ℝ := (fixedL (restP K q)).Y q K with hY_def
  have hY : 0 < Y := hb.mreg.Y_pos (by rw [← hcq]; exact capTot_pos hb.reg) hK
  have hYK : Y = 73 * K / 198 := by
    have h1 := congrArg (· * K) hR
    field_simp at h1
    linarith [h1]
  set z : Plan (IHist Bool) := diffZ K (capTot (diffW K q).P) with hz_def
  obtain ⟨eK, er, ey, eco, eiv⟩ := diff_facts hK hq hDcap hR
  rw [← hz_def] at eK er ey eco eiv
  rw [← hY_def] at er ey
  have hq0 : 0 < diffQ := by norm_num [diffQ]
  have hq1 : diffQ < 1 := by norm_num [diffQ]
  have hqlo : 24 / 25 < diffQ := by norm_num [diffQ]
  have hβ0 : (diffW K q).P.β 0 = diffQ := rfl
  have hβ1 : (diffW K q).P.β 1 = 17 / 20 := rfl
  have hrest : diffQ * (25 / 24 - Y / (200 * K)) = 1 := by
    rw [hYK]
    unfold diffQ
    field_simp
    norm_num
  -- amounts due on the fixed loan, and the two meals
  set X1 : ℝ := (123 / 800 + 3 * diffQ / 400) * Y with hX1_def
  set X0 : ℝ := X1 - 3 * Y / 400 with hX0_def
  have hX1pos : 0 < X1 := by rw [hX1_def]; positivity
  have hX1le : X1 ≤ 129 * Y / 800 := by
    rw [hX1_def]
    have h1 : (123 / 800 + 3 * diffQ / 400) * Y ≤ (123 / 800 + 3 / 400) * Y :=
      mul_le_mul_of_nonneg_right (by linarith) hY.le
    linarith [h1]
  have hX1ge : 123 * Y / 800 ≤ X1 := by
    rw [hX1_def]
    have h1 : (123 / 800 : ℝ) * Y ≤ (123 / 800 + 3 * diffQ / 400) * Y :=
      mul_le_mul_of_nonneg_right (by linarith [hq0.le]) hY.le
    linarith [h1]
  have hX0pos : 0 < X0 := by rw [hX0_def]; linarith [hX1ge, hY]
  have hX0lt : X0 < X1 := by rw [hX0_def]; linarith [hY]
  set Lval : ℝ := K / 24 + 121 * Y / 400 + (1 - diffQ) * X1 with hL_def
  set Mval : ℝ := 123 * Y / 400 - (1 - diffQ) * X1 with hM_def
  have hM_low : 3 * Y / 10 ≤ Mval := by
    rw [hM_def]
    have h1 : (1 - diffQ) * X1 ≤ (1 / 25) * (129 * Y / 800) :=
      mul_le_mul (by linarith) hX1le hX1pos.le (by norm_num)
    linarith [h1, hY]
  have hM_high : Mval ≤ 123 * Y / 400 := by
    rw [hM_def]
    have h1 : 0 ≤ (1 - diffQ) * X1 := mul_nonneg (by linarith) hX1pos.le
    linarith [h1]
  have hL_low : K / 24 + 121 * Y / 400 ≤ Lval := by
    rw [hL_def]
    have h1 : 0 ≤ (1 - diffQ) * X1 := mul_nonneg (by linarith) hX1pos.le
    linarith [h1]
  -- claims, loans and limits
  set a : Fin 2 → IHist Bool → ℝ := fun j _ => ![K, 0] j with ha_def
  set due : IHist Bool → ℝ := fun n => if n.1 = 0 then X0 else X1 with hdue_def
  set d : Fin 2 → IHist Bool → ℝ := fun j n => if j = 1 then -due n else due n with hd_def
  set s : Fin 2 → IHist Bool → ℝ := fun j n => if j = 1 then diffQ * due n else 0 with hs_def
  have ha0 : ∀ n, a 0 n = K := fun n => rfl
  have ha1 : ∀ n, a 1 n = 0 := fun n => rfl
  have hd0 : ∀ n, d 0 n = due n := fun n => rfl
  have hd1 : ∀ n, d 1 n = -due n := fun n => rfl
  have hs0 : ∀ n, s 0 n = 0 := fun n => rfl
  have hs1 : ∀ n, s 1 n = diffQ * due n := fun n => rfl
  have hdue_pos : ∀ n, 0 < due n := by
    intro n
    rw [hdue_def]
    show 0 < if n.1 = 0 then X0 else X1
    split_ifs
    · exact hX0pos
    · exact hX1pos
  have hdue_le : ∀ n, due n ≤ X1 := by
    intro n
    rw [hdue_def]
    show (if n.1 = 0 then X0 else X1) ≤ X1
    split_ifs
    · exact hX0lt.le
    · exact le_rfl
  have hlam_nonneg : ∀ n, 0 ≤ diffLam n := by
    intro n
    unfold diffLam
    split_ifs <;> norm_num
  have hlam_le : ∀ n, diffLam n ≤ 1 / 50 := by
    intro n
    unfold diffLam
    split_ifs <;> norm_num
  have hlab0_low : ∀ n, 1 / 2 ≤ diffLab 0 n := by
    intro n
    unfold diffLab
    split_ifs <;> norm_num
  have hlab1_low : ∀ n, 1 / 4 ≤ diffLab 1 n := by
    intro n
    unfold diffLab
    split_ifs <;> norm_num
  have hlab1_child : ∀ n t, 29 / 61 ≤ diffLab 1 (ich n t) := by
    intro n t
    unfold diffLab
    by_cases hn : n.1 = 0
    · have h1 : (ich n t).1 = 1 := by show n.1 + 1 = 1; omega
      rw [ite_eq_right (by omega : (ich n t).1 ≠ 0), ite_eq_left h1, good_ich,
        ite_eq_left hn]
      cases t <;> norm_num
    · rw [ite_eq_right (by show n.1 + 1 ≠ 0; omega),
        ite_eq_right (by show n.1 + 1 ≠ 1; omega)]
      norm_num
  have hwg_low : ∀ n, 61 / 100 ≤ 62 / 100 - diffLam n / 2 := fun n => by
    have := hlam_le n
    linarith
  have hy0_low : ∀ n, 61 * Y / 200 ≤ (diffW K q).y q z 0 n := by
    intro n
    rw [ey]
    calc 61 * Y / 200 = (1 / 2) * (61 / 100) * Y := by ring
      _ ≤ diffLab 0 n * (62 / 100 - diffLam n / 2) * Y :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hlab0_low n) (hwg_low n) (by norm_num)
              (by linarith [hlab0_low n])) hY.le
  have hy1_nonneg : ∀ n, 0 ≤ (diffW K q).y q z 1 n := by
    intro n
    rw [ey]
    refine mul_nonneg (mul_nonneg (by linarith [hlab1_low n]) ?_) hY.le
    have := hwg_low n
    linarith
  have hrK : ∀ n, (diffW K q).r q z n * K = 25 * K / 24 - diffLam n * Y / 2 := by
    intro n
    rw [er]
    field_simp
  -- meals with the loans in force
  set mv : Fin 2 → IHist Bool → ℝ := fun j n =>
    if j = 0 then Lval
    else if n.1 = 1 then if good n then Mval + Y / 100 else Mval - Y / 100
    else Mval with hmv_def
  have hmv_low : ∀ j n, Y / 4 ≤ mv j n := by
    intro j n
    rw [hmv_def]
    show Y / 4 ≤ if j = 0 then Lval
      else if n.1 = 1 then if good n then Mval + Y / 100 else Mval - Y / 100
      else Mval
    split_ifs <;> linarith [hL_low, hM_low, hK, hY]
  have hmv_pos : ∀ j n, 0 < mv j n := fun j n => by
    have := hmv_low j n
    linarith [hY]
  have hain_val : ∀ j n, ain ((diffW K q).house q) j (a j) n = ![K, 0] j := by
    intro j n
    unfold ain
    rcases hpar : ((diffW K q).house q).tr.par n with _ | m
    · show (diffW K q).x0 j * K = ![K, 0] j
      fin_cases j <;> norm_num [diffW]
    · rfl
  have hmeal : ∀ j n, cN ((diffW K q).house q) ((diffW K q).r q z)
      (yF (fun _ => diffQ) d ((diffW K q).y q z)) j (a j) n = mv j n := by
    intro j n
    by_cases h0 : n.1 = 0
    · have hbef : bef (itree Bool) d j n = 0 := by
        unfold bef
        have hp : (itree Bool).par n = none := by
          obtain ⟨t, v⟩ := n
          cases t with
          | zero => rfl
          | succ t => simp at h0
        rw [hp]
      have hdue : due n = X0 := by rw [hdue_def]; exact ite_eq_left h0
      have hlam : diffLam n = 1 / 100 := by
        unfold diffLam
        rw [ite_eq_right (by omega : n.1 ≠ 1)]
      have hlab : diffLab j n = ![3 / 4, 1 / 4] j := by
        unfold diffLab
        rw [ite_eq_left h0]
      have hr := hrK n
      rw [hlam] at hr
      rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl <;>
        unfold cN yF <;>
        rw [hain_val, ey, hbef] <;>
        simp [hd0, hd1, ha0, ha1, hdue, hlam, hlab, hmv_def, h0, hr] <;>
        simp only [hL_def, hM_def, hX0_def, hX1_def] <;> ring
    · obtain ⟨m, t, rfl⟩ := exists_ich (Nat.pos_of_ne_zero h0)
      have hbef : bef (itree Bool) d j (ich m t) = d j m := by
        unfold bef
        rw [show (itree Bool).par (ich m t) = some m from ipar_ich m t]
      have hdue_child : due (ich m t) = X1 := by
        rw [hdue_def]
        exact ite_eq_right (by show m.1 + 1 ≠ 0; omega)
      by_cases hm : m.1 = 0
      · have hdepth1 : (ich m t).1 = 1 := by show m.1 + 1 = 1; omega
        have hgood : good (ich m t) = t := by rw [good_ich, ite_eq_left hm]
        have hdue_parent : due m = X0 := by rw [hdue_def]; exact ite_eq_left hm
        have hlam : diffLam (ich m t) = if t then 0 else 1 / 50 := by
          unfold diffLam
          rw [ite_eq_left hdepth1, hgood]
        have hlab : diffLab j (ich m t)
            = if t then ![1 / 2, 1 / 2] j else ![32 / 61, 29 / 61] j := by
          unfold diffLab
          rw [ite_eq_right (by omega : (ich m t).1 ≠ 0), ite_eq_left hdepth1, hgood]
        have hr := hrK (ich m t)
        rw [hlam] at hr
        rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl <;>
          cases t <;>
          unfold cN yF <;>
          rw [hain_val, ey, hbef] <;>
          simp [hd0, hd1, ha0, ha1, hdue_child, hdue_parent, hlam, hlab, hmv_def,
            hdepth1, hgood, hr] <;>
          simp only [hL_def, hM_def, hX0_def, hX1_def] <;> ring
      · have hdepth2 : (ich m t).1 ≠ 1 := by show m.1 + 1 ≠ 1; omega
        have hdue_parent : due m = X1 := by rw [hdue_def]; exact ite_eq_right hm
        have hlam : diffLam (ich m t) = 1 / 100 := by
          unfold diffLam
          rw [ite_eq_right hdepth2]
        have hlab : diffLab j (ich m t) = 1 / 2 := by
          unfold diffLab
          rw [ite_eq_right (by show m.1 + 1 ≠ 0; omega), ite_eq_right hdepth2]
        have hr := hrK (ich m t)
        rw [hlam] at hr
        rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl <;>
          unfold cN yF <;>
          rw [hain_val, ey, hbef] <;>
          simp [hd0, hd1, ha0, ha1, hdue_child, hdue_parent, hlam, hlab, hmv_def,
            hdepth2, hr] <;>
          simp only [hL_def, hM_def, hX1_def] <;> ring
  have hpos : ∀ j n, 0 < cN ((diffW K q).house q) ((diffW K q).r q z)
      (yF (fun _ => diffQ) d ((diffW K q).y q z)) j (a j) n := by
    intro j n
    rw [hmeal]
    exact hmv_pos j n
  -- marginal weights, worths and brackets
  have hβpos : ∀ j, 0 < (diffW K q).P.β j := by
    intro j
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hβ0]; exact hq0
    · rw [hβ1]; norm_num
  have hβlt : ∀ j, (diffW K q).P.β j < 1 := by
    intro j
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hβ0]; exact hq1
    · rw [hβ1]; norm_num
  have hmu : ∀ j n, muX (diffW K q) q (fun _ => diffQ) z a d j n
      = (diffW K q).P.β j ^ n.1 * (1 / 2 : ℝ) ^ n.1 * mv j n ^ (-2 : ℝ) := by
    intro j n
    unfold muX
    rw [hmeal]
    rfl
  have hmu_pos : ∀ j n, 0 < muX (diffW K q) q (fun _ => diffQ) z a d j n := by
    intro j n
    rw [hmu]
    refine mul_pos (mul_pos (pow_pos (hβpos j) _) (by positivity)) ?_
    exact Real.rpow_pos_of_pos (hmv_pos j n) _
  have he2 : ∀ x : ℝ, 0 < x → x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := fun x hx => by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
      Real.rpow_natCast]
  have hworth_factor : ∀ j n, worthX (diffW K q) q (fun _ => diffQ) z a d j n
      = (diffW K q).P.β j * (mv j n) ^ 2
        * ((mv j (ich n false)) ^ (-2 : ℝ) + (mv j (ich n true)) ^ (-2 : ℝ)) / 2 := by
    intro j n
    unfold worthX
    rw [Fintype.sum_bool, hmu, hmu, hmu, he2 _ (hmv_pos j n),
      he2 _ (hmv_pos j (ich n false)), he2 _ (hmv_pos j (ich n true))]
    show ((diffW K q).P.β j ^ (n.1 + 1) * (1 / 2 : ℝ) ^ (n.1 + 1)
          * (mv j (ich n true) ^ 2)⁻¹
        + (diffW K q).P.β j ^ (n.1 + 1) * (1 / 2 : ℝ) ^ (n.1 + 1)
          * (mv j (ich n false) ^ 2)⁻¹)
        / ((diffW K q).P.β j ^ n.1 * (1 / 2 : ℝ) ^ n.1 * (mv j n ^ 2)⁻¹)
      = (diffW K q).P.β j * mv j n ^ 2
        * ((mv j (ich n false) ^ 2)⁻¹ + (mv j (ich n true) ^ 2)⁻¹) / 2
    rw [pow_succ, pow_succ]
    field_simp [(hβpos j).ne', (hmv_pos j n).ne']
    ring
  have hbracket_factor : ∀ j n,
      (∑ t, muX (diffW K q) q (fun _ => diffQ) z a d j (ich n t)
          * (diffW K q).r q z (ich n t))
        - muX (diffW K q) q (fun _ => diffQ) z a d j n
      = muX (diffW K q) q (fun _ => diffQ) z a d j n
        * ((diffW K q).P.β j * (mv j n) ^ 2
          * ((mv j (ich n false)) ^ (-2 : ℝ) * (diffW K q).r q z (ich n false)
            + (mv j (ich n true)) ^ (-2 : ℝ) * (diffW K q).r q z (ich n true)) / 2 - 1) := by
    intro j n
    rw [Fintype.sum_bool, hmu, hmu, hmu, he2 _ (hmv_pos j n),
      he2 _ (hmv_pos j (ich n false)), he2 _ (hmv_pos j (ich n true))]
    show (diffW K q).P.β j ^ (n.1 + 1) * (1 / 2 : ℝ) ^ (n.1 + 1)
          * (mv j (ich n true) ^ 2)⁻¹ * (diffW K q).r q z (ich n true)
        + (diffW K q).P.β j ^ (n.1 + 1) * (1 / 2 : ℝ) ^ (n.1 + 1)
          * (mv j (ich n false) ^ 2)⁻¹ * (diffW K q).r q z (ich n false)
        - (diffW K q).P.β j ^ n.1 * (1 / 2 : ℝ) ^ n.1 * (mv j n ^ 2)⁻¹
      = (diffW K q).P.β j ^ n.1 * (1 / 2 : ℝ) ^ n.1 * (mv j n ^ 2)⁻¹
        * ((diffW K q).P.β j * mv j n ^ 2
          * ((mv j (ich n false) ^ 2)⁻¹ * (diffW K q).r q z (ich n false)
            + (mv j (ich n true) ^ 2)⁻¹ * (diffW K q).r q z (ich n true)) / 2 - 1)
    rw [pow_succ, pow_succ]
    field_simp [(hmv_pos j n).ne']
    ring
  have hmv_lender : ∀ n, mv 0 n = Lval := fun n => rfl
  have hmv_worker_child : ∀ n t, n.1 ≠ 0 → mv 1 (ich n t) = Mval := by
    intro n t hn
    rw [hmv_def]
    simp only [show (1 : Fin 2) ≠ 0 by norm_num, ite_false,
      show (ich n t).1 ≠ 1 by show n.1 + 1 ≠ 1; omega, ite_false]
  have hr_child : ∀ n t, n.1 ≠ 0 →
      (diffW K q).r q z (ich n t) = 25 / 24 - Y / (200 * K) := by
    intro n t hn
    rw [er]
    have hlam : diffLam (ich n t) = 1 / 100 := by
      unfold diffLam
      rw [ite_eq_right (by show n.1 + 1 ≠ 1; omega)]
    rw [hlam]
    ring
  have hr_le : ∀ n, (diffW K q).r q z n ≤ 25 / 24 := by
    intro n
    rw [er]
    have h1 : 0 ≤ diffLam n * Y / (2 * K) :=
      div_nonneg (mul_nonneg (hlam_nonneg n) hY.le) (by linarith [hK])
    linarith [h1]
  -- ratio bounds for the worker's meal
  have hMpos : 0 < Mval := by linarith [hM_low, hY]
  have hratio1 : (Mval / (Mval - Y / 100)) ^ 2 ≤ 961 / 841 := by
    have h1 : Mval / (Mval - Y / 100) ≤ 31 / 29 := by
      rw [div_le_iff₀ (by linarith [hM_low, hY])]
      linarith [hM_low, hY]
    calc (Mval / (Mval - Y / 100)) ^ 2 ≤ (31 / 29 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hMpos.le (by linarith [hM_low, hY])) h1 2
      _ = 961 / 841 := by norm_num
  have hratio2 : (Mval / (Mval + Y / 100)) ^ 2 ≤ 1 := by
    have h1 : Mval / (Mval + Y / 100) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [hY]) (by linarith [hMpos, hY])
    calc (Mval / (Mval + Y / 100)) ^ 2 ≤ (1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hMpos.le (by linarith [hMpos, hY])) h1 2
      _ = 1 := by norm_num
  have hratio3 : ((Mval + Y / 100) / Mval) ^ 2 ≤ 16129 / 14400 := by
    have h1 : (Mval + Y / 100) / Mval ≤ 127 / 120 := by
      rw [div_le_iff₀ hMpos]
      linarith [hM_low, hY]
    calc ((Mval + Y / 100) / Mval) ^ 2 ≤ (127 / 120 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (by linarith [hMpos, hY]) hMpos.le) h1 2
      _ = 16129 / 14400 := by norm_num
  have hratio4 : ((Mval - Y / 100) / Mval) ^ 2 ≤ 1 := by
    have h1 : (Mval - Y / 100) / Mval ≤ 1 :=
      div_le_one_of_le₀ (by linarith [hY]) hMpos.le
    calc ((Mval - Y / 100) / Mval) ^ 2 ≤ (1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (by linarith [hM_low, hY]) hMpos.le) h1 2
      _ = 1 := by norm_num
  have hfactor_eq : ∀ {β x u v : ℝ}, 0 < x → 0 < u → 0 < v →
      β * x ^ 2 * (u ^ (-2 : ℝ) + v ^ (-2 : ℝ)) / 2
        = β * ((x / u) ^ 2 + (x / v) ^ 2) / 2 := by
    intro β x u v hx hu hv
    have e1 : (x / u) ^ 2 = x ^ 2 * (u ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    have e2 : (x / v) ^ 2 = x ^ 2 * (v ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    rw [he2 u hu, he2 v hv, e1, e2]
    ring
  have hfactor_eq_r : ∀ {β x u v r₁ r₂ : ℝ}, 0 < x → 0 < u → 0 < v →
      β * x ^ 2 * (u ^ (-2 : ℝ) * r₁ + v ^ (-2 : ℝ) * r₂) / 2
        = β * ((x / u) ^ 2 * r₁ + (x / v) ^ 2 * r₂) / 2 := by
    intro β x u v r₁ r₂ hx hu hv
    have e1 : (x / u) ^ 2 = x ^ 2 * (u ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    have e2 : (x / v) ^ 2 = x ^ 2 * (v ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    rw [he2 u hu, he2 v hv, e1, e2]
    ring
  have hLpos : 0 < Lval := by linarith [hL_low, hK, hY]
  have hmv_worker_root : ∀ n, n.1 = 0 → mv 1 n = Mval := by
    intro n hn
    rw [hmv_def]
    simp only [show (1 : Fin 2) ≠ 0 by norm_num, ite_false,
      show n.1 ≠ 1 by omega, ite_false]
  have hmv_worker_one : ∀ n, n.1 = 1 →
      mv 1 n = if good n then Mval + Y / 100 else Mval - Y / 100 := by
    intro n hn
    rw [hmv_def]
    simp only [show (1 : Fin 2) ≠ 0 by norm_num, ite_false, hn, ite_true]
  have hmv_worker_deep : ∀ n, n.1 ≠ 0 → n.1 ≠ 1 → mv 1 n = Mval := by
    intro n _ hn
    rw [hmv_def]
    dsimp only
    rw [ite_eq_right hn, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  have hmv_worker_root_child : ∀ n t, n.1 = 0 →
      mv 1 (ich n t) = if t then Mval + Y / 100 else Mval - Y / 100 := by
    intro n t hn
    have h1 : (ich n t).1 = 1 := by show n.1 + 1 = 1; omega
    rw [hmv_worker_one _ h1, good_ich, ite_eq_left hn]
  have hr_root_child : ∀ n t, n.1 = 0 →
      (diffW K q).r q z (ich n t)
        = if t then 25 / 24 else 25 / 24 - Y / (100 * K) := by
    intro n t hn
    have h1 : (ich n t).1 = 1 := by show n.1 + 1 = 1; omega
    rw [er]
    have hlam : diffLam (ich n t) = if t then 0 else 1 / 50 := by
      unfold diffLam
      rw [ite_eq_left h1, good_ich, ite_eq_left hn]
    rw [hlam]
    cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring
  have hr_nonneg : ∀ n, 0 ≤ (diffW K q).r q z n := by
    intro n
    rw [er, hYK]
    have h1 : diffLam n * (73 * K / 198) / (2 * K) = diffLam n * 73 / 396 := by
      field_simp
      ring
    rw [h1]
    have h2 := hlam_le n
    linarith [h2]
  have hworth_lender : ∀ n, worthX (diffW K q) q (fun _ => diffQ) z a d 0 n = diffQ := by
    intro n
    rw [hworth_factor, hβ0, hmv_lender, hmv_lender, hmv_lender,
      hfactor_eq (β := diffQ) (x := Lval) (u := Lval) (v := Lval) hLpos hLpos hLpos,
      div_self hLpos.ne']
    norm_num
  have hworth_worker : ∀ n, worthX (diffW K q) q (fun _ => diffQ) z a d 1 n ≤ diffQ := by
    intro n
    by_cases h0 : n.1 = 0
    · rw [hworth_factor, hβ1, hmv_worker_root n h0,
        hmv_worker_root_child n false h0, hmv_worker_root_child n true h0]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [hfactor_eq (β := 17 / 20) (x := Mval) (u := Mval - Y / 100) (v := Mval + Y / 100)
        hMpos (by linarith [hM_low, hY]) (by linarith [hMpos, hY])]
      linarith [hratio1, hratio2, hqlo]
    · by_cases h1 : n.1 = 1
      · rw [hworth_factor, hβ1, hmv_worker_one n h1, hmv_worker_child n false h0,
          hmv_worker_child n true h0]
        by_cases hg : good n
        · rw [ite_eq_left hg, hfactor_eq (β := 17 / 20) (x := Mval + Y / 100) (u := Mval)
          (v := Mval) (by linarith [hMpos, hY]) hMpos hMpos]
          linarith [hratio3, hqlo]
        · rw [ite_eq_right hg, hfactor_eq (β := 17 / 20) (x := Mval - Y / 100) (u := Mval)
          (v := Mval) (by linarith [hM_low, hY]) hMpos hMpos]
          linarith [hratio4, hqlo]
      · rw [hworth_factor, hβ1, hmv_worker_deep n h0 h1, hmv_worker_child n false h0,
          hmv_worker_child n true h0,
          hfactor_eq (β := 17 / 20) (x := Mval) (u := Mval) (v := Mval) hMpos hMpos hMpos,
          div_self hMpos.ne']
        linarith [hqlo]
  have hbracket_lender : ∀ n,
      (∑ t, muX (diffW K q) q (fun _ => diffQ) z a d 0 (ich n t)
          * (diffW K q).r q z (ich n t))
        - muX (diffW K q) q (fun _ => diffQ) z a d 0 n = 0 := by
    intro n
    rw [hbracket_factor, hβ0, hmv_lender, hmv_lender, hmv_lender,
      hfactor_eq_r (β := diffQ) (x := Lval) (u := Lval) (v := Lval) hLpos hLpos hLpos,
      div_self hLpos.ne']
    by_cases h0 : n.1 = 0
    · rw [hr_root_child n false h0, hr_root_child n true h0]
      simp only [Bool.false_eq_true, ite_false, ite_true, one_pow, one_mul]
      have h1 : diffQ * ((25 / 24 - Y / (100 * K)) + 25 / 24) / 2 = 1 := by
        have h2 : (25 / 24 - Y / (100 * K) + 25 / 24) / 2 = 25 / 24 - Y / (200 * K) := by
          field_simp
          ring
        calc diffQ * ((25 / 24 - Y / (100 * K)) + 25 / 24) / 2
            = diffQ * (25 / 24 - Y / (200 * K)) := by rw [← h2]; ring
          _ = 1 := hrest
      rw [h1]
      simp
    · rw [hr_child n false h0, hr_child n true h0]
      simp only [one_pow, one_mul]
      have h1 : diffQ * ((25 / 24 - Y / (200 * K)) + (25 / 24 - Y / (200 * K))) / 2 = 1 := by
        calc diffQ * ((25 / 24 - Y / (200 * K)) + (25 / 24 - Y / (200 * K))) / 2
            = diffQ * (25 / 24 - Y / (200 * K)) := by ring
          _ = 1 := hrest
      rw [h1]
      simp
  have hYKb1 : Y / (100 * K) ≤ 25 / 24 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 100 * K)]
    linarith [hYK, hK]
  have hYKb2 : Y / (200 * K) ≤ 25 / 24 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 200 * K)]
    linarith [hYK, hK]
  have hbracket_worker : ∀ n,
      (∑ t, muX (diffW K q) q (fun _ => diffQ) z a d 1 (ich n t)
          * (diffW K q).r q z (ich n t))
        - muX (diffW K q) q (fun _ => diffQ) z a d 1 n ≤ 0 := by
    intro n
    rw [hbracket_factor, hβ1]
    refine mul_nonpos_of_nonneg_of_nonpos (hmu_pos 1 n).le ?_
    by_cases h0 : n.1 = 0
    · rw [hmv_worker_root n h0, hmv_worker_root_child n false h0,
        hmv_worker_root_child n true h0, hr_root_child n false h0,
        hr_root_child n true h0]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [hfactor_eq_r (β := 17 / 20) (x := Mval) (u := Mval - Y / 100)
        (v := Mval + Y / 100) hMpos (by linarith [hM_low, hY])
        (by linarith [hMpos, hY])]
      have ht1 : (Mval / (Mval - Y / 100)) ^ 2 * (25 / 24 - Y / (100 * K))
          ≤ (961 / 841) * (25 / 24) :=
        mul_le_mul hratio1 (by
          have h1 : 0 ≤ Y / (100 * K) := by positivity
          linarith [h1]) (by
          have h1 : 0 ≤ Y / (100 * K) := by positivity
          linarith [hYKb1]) (by norm_num)
      have ht2 : (Mval / (Mval + Y / 100)) ^ 2 * (25 / 24 : ℝ) ≤ 25 / 24 := by
        have h1 := mul_le_mul_of_nonneg_right hratio2 (by norm_num : (0:ℝ) ≤ 25 / 24)
        linarith [h1]
      linarith [ht1, ht2]
    · by_cases h1 : n.1 = 1
      · rw [hmv_worker_one n h1, hmv_worker_child n false h0, hmv_worker_child n true h0,
          hr_child n false h0, hr_child n true h0]
        by_cases hg : good n
        · rw [ite_eq_left hg, hfactor_eq_r (β := 17 / 20) (x := Mval + Y / 100)
          (u := Mval) (v := Mval) (by linarith [hMpos, hY]) hMpos hMpos]
          have ht : ((Mval + Y / 100) / Mval) ^ 2 * (25 / 24 - Y / (200 * K))
              ≤ (16129 / 14400) * (25 / 24) :=
            mul_le_mul hratio3 (by
              have h2 : 0 ≤ Y / (200 * K) := by positivity
              linarith [h2]) (by
              have h2 : 0 ≤ Y / (200 * K) := by positivity
              linarith [hYKb2]) (by norm_num)
          linarith [ht]
        · rw [ite_eq_right hg, hfactor_eq_r (β := 17 / 20) (x := Mval - Y / 100)
          (u := Mval) (v := Mval) (by linarith [hM_low, hY]) hMpos hMpos]
          have ht : ((Mval - Y / 100) / Mval) ^ 2 * (25 / 24 - Y / (200 * K))
              ≤ 25 / 24 := by
            have h2 : ((Mval - Y / 100) / Mval) ^ 2 * (25 / 24 - Y / (200 * K))
                ≤ 1 * (25 / 24) :=
              mul_le_mul hratio4 (by
                have h3 : 0 ≤ Y / (200 * K) := by positivity
                linarith [h3]) (by
                have h3 : 0 ≤ Y / (200 * K) := by positivity
                linarith [hYKb2]) (by norm_num)
            linarith [h2]
          linarith [ht]
      · rw [hmv_worker_deep n h0 h1, hmv_worker_child n false h0,
          hmv_worker_child n true h0, hr_child n false h0, hr_child n true h0,
          hfactor_eq_r (β := 17 / 20) (x := Mval) (u := Mval) (v := Mval)
          hMpos hMpos hMpos, div_self hMpos.ne']
        have h2 : 0 ≤ Y / (200 * K) := by positivity
        simp only [one_pow, one_mul]
        linarith [h2]
  have heuler : ∀ j n (b : ℝ), 0 ≤ b →
      ((∑ t, muX (diffW K q) q (fun _ => diffQ) z a d j (ich n t)
          * (diffW K q).r q z (ich n t))
        - muX (diffW K q) q (fun _ => diffQ) z a d j n) * (b - a j n) ≤ 0 := by
    intro j n b hbnd
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hbracket_lender n, zero_mul]
    · simp only [ha1, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (hbracket_worker n) hbnd
  have hterm : ∀ j, Tendsto (fun N => dat N fun n =>
      muX (diffW K q) q (fun _ => diffQ) z a d j n * a j n) atTop (𝓝 0) := by
    intro j
    have h1 := dat_tendsto_zero_of_meal_bound (β := (diffW K q).P.β j) (m := Y / 4)
      (C := K) (meal := mv j) (hold := a j) (hβpos j).le (hβlt j) (by linarith [hY])
      hK.le (hmv_low j) (fun n => by
        rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
        · simp only [ha0]; exact ⟨hK.le, le_rfl⟩
        · simp only [ha1]; exact ⟨le_rfl, hK.le⟩)
    simpa only [hmu] using h1
  have hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => ((diffW K q).house q).π j n
      * cN ((diffW K q).house q) ((diffW K q).r q z)
          (yF (fun _ => diffQ) d ((diffW K q).y q z)) j (a j) n
        ^ (1 - (diffW K q).σ j)) atTop (𝓝 Q) := by
    intro j
    obtain ⟨Q, hQj⟩ := dsum_tendsto_of_meal_bound (β := (diffW K q).P.β j) (m := Y / 4)
      (meal := mv j) (hβpos j).le (hβlt j) (by linarith [hY]) (hmv_low j)
    refine ⟨Q, hQj.congr fun N => ?_⟩
    refine dsum_congr fun n _ => ?_
    rw [hmeal]
    show (diffW K q).P.β j ^ n.1 * (1 / 2 : ℝ) ^ n.1 * mv j n ^ (-1 : ℝ)
      = (diffW K q).P.β j ^ n.1 * (1 / 2 : ℝ) ^ n.1 * mv j n ^ (1 - (2 : ℝ))
    rw [show (1 : ℝ) - 2 = -1 by norm_num]
  have hsafe : Safe (diffW K q) s q (fun _ => diffQ) z := by
    intro j n t
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hs0, zero_div]
      have := hy0_low (ich n t)
      linarith [this, hY, hK]
    · rw [hs1, mul_div_cancel_left₀ _ hq0.ne', ey]
      have h1 : 29 * Y / 100 ≤ diffLab 1 (ich n t)
          * (62 / 100 - diffLam (ich n t) / 2) * Y := by
        calc 29 * Y / 100 = (29 / 61) * (61 / 100) * Y := by ring
          _ ≤ diffLab 1 (ich n t) * (62 / 100 - diffLam (ich n t) / 2) * Y :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hlab1_child n t) (hwg_low (ich n t)) (by norm_num)
                  (by linarith [hlab1_child n t])) hY.le
      have h2 := hdue_le n
      linarith [h1, h2, hX1le, hY]
  have hsafeD : SafeD (diffW K q) s q (fun _ => diffQ) z d := by
    intro j n
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · have hbef : bef (itree Bool) (fun i m => s i m / (fun _ => diffQ) m) 0 n = 0 := by
        unfold bef
        rcases (itree Bool).par n with _ | m
        · rfl
        · simp [hs0]
      rw [hd0, hbef, add_zero]
      have h1 : diffQ * due n ≤ X1 := by
        calc diffQ * due n ≤ 1 * due n :=
              mul_le_mul_of_nonneg_right hq1.le (hdue_pos n).le
          _ ≤ X1 := by simpa using hdue_le n
      have h2 := hy0_low n
      linarith [h1, h2, hX1le, hY]
    · by_cases h0 : n.1 = 0
      · have hbef : bef (itree Bool) (fun i m => s i m / (fun _ => diffQ) m) 1 n = 0 := by
          unfold bef
          have hp : (itree Bool).par n = none := by
            obtain ⟨t, v⟩ := n
            cases t with
            | zero => rfl
            | succ t => simp at h0
          rw [hp]
        rw [hd1, hbef, add_zero]
        have h1 : diffQ * (-due n) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hq0.le (by linarith [hdue_pos n])
        linarith [h1, hy1_nonneg n]
      · obtain ⟨m, t, rfl⟩ := exists_ich (Nat.pos_of_ne_zero h0)
        have hbef : bef (itree Bool) (fun i m => s i m / (fun _ => diffQ) m) 1 (ich m t)
            = due m := by
          unfold bef
          rw [show (itree Bool).par (ich m t) = some m from ipar_ich m t]
          show s 1 m / diffQ = due m
          rw [hs1, mul_div_cancel_left₀ _ hq0.ne']
        rw [hd1, hbef]
        have hdue_child : due (ich m t) = X1 := by
          rw [hdue_def]
          exact ite_eq_right (by show m.1 + 1 ≠ 0; omega)
        rw [hdue_child]
        have h1 : diffQ * (-X1) + due m ≤ X1 := by
          have h2 := hdue_le m
          have h3 : diffQ * (-X1) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hq0.le (by linarith [hX1pos])
          linarith [h2, h3]
        have h2 : 29 * Y / 100 ≤ (diffW K q).y q z 1 (ich m t) := by
          rw [ey]
          calc 29 * Y / 100 = (29 / 61) * (61 / 100) * Y := by ring
            _ ≤ diffLab 1 (ich m t) * (62 / 100 - diffLam (ich m t) / 2) * Y :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (hlab1_child m t) (hwg_low (ich m t)) (by norm_num)
                    (by linarith [hlab1_child m t])) hY.le
        linarith [h1, h2, hX1le, hY]
  have hyD : ∀ j n, 0 ≤ yF (fun _ => diffQ) d ((diffW K q).y q z) j n := by
    intro j n
    have h := hmeal j n
    unfold cN at h
    rw [hain_val] at h
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · simp only [ha0, Matrix.cons_val_zero] at h
      have h1 := hrK n
      have h2 := hmv_lender n
      have h3 := hlam_nonneg n
      have h4 : 0 ≤ diffLam n * Y := mul_nonneg h3 hY.le
      linarith [h, h1, h2, hL_low, h4, hY]
    · simp only [ha1, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_add,
        sub_zero] at h
      rw [h]
      exact (hmv_pos 1 n).le
  have hlim : ∀ j, Limits ((diffW K q).house q) j (a j) := by
    intro j n
    refine ⟨?_, fun hκ => absurd hκ one_ne_zero⟩
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · simp only [ha0]; exact hK.le
    · simp only [ha1]; exact le_rfl
  have hloans : ∀ j, LoanPlan (diffW K q) s (fun _ => diffQ) d j := by
    intro j n
    refine ⟨?_, fun hκ => absurd hκ one_ne_zero⟩
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hs0, hd0, neg_zero]
      exact mul_nonneg hq0.le (hdue_pos n).le
    · rw [hs1, hd1]
      ring_nf
      exact le_rfl
  have hworth : ∀ j n, (diffW K q).kap n ≠ 0 →
      (worthX (diffW K q) q (fun _ => diffQ) z a d j n ≤ diffQ
        ∧ diffQ * d j n = -s j n)
        ∨ worthX (diffW K q) q (fun _ => diffQ) z a d j n = diffQ := by
    intro j n _
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · exact Or.inr (hworth_lender n)
    · refine Or.inl ⟨hworth_worker n, ?_⟩
      rw [hd1, hs1]
      ring
  have hVote : VoteEqX (diffW K q) s q (fun _ => diffQ) z a d := by
    refine trade_supports_quiet_of_euler_varying hb ho (fun n => hK) (fun _ => hq0)
      hsafe hsafeD hlim hloans hpos hyD hr_nonneg heuler hterm hQ hworth
      (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n => ?_)
      (fun n τ hτ => ?_) (fun n θ _ => eiv a n θ)
    · show K = ∑ j, a j n
      simp only [Fin.sum_univ_two, ha0, ha1, add_zero]
    · rw [Fin.sum_univ_two, hd0, hd1, add_neg_cancel]
    · rw [eco n]
      rfl
    · exact ⟨le_rfl, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · have hτ' : τ = z n 2 := le_antisymm hτ.2 hτ.1
      funext i m
      unfold ySplit VInf.y
      rw [hτ', sub_self, zero_mul, zero_mul, ite_self, add_zero]
  have hr_good : (diffW K q).r q z (ich ⟨0, Fin.elim0⟩ true) = 25 / 24 := by
    rw [hr_root_child _ true rfl]
    simp
  have hr_bad : (diffW K q).r q z (ich ⟨0, Fin.elim0⟩ false) = 2569 / 2475 := by
    rw [hr_root_child _ false rfl]
    simp only [Bool.false_eq_true, ite_false]
    rw [hYK]
    field_simp
    norm_num
  have hy_good : (diffW K q).y q z 1 (ich ⟨0, Fin.elim0⟩ true) = 31 * Y / 100 := by
    rw [ey]
    have hlam : diffLam (ich ⟨0, Fin.elim0⟩ true) = 0 := by
      unfold diffLam
      rw [ite_eq_left (show (ich ⟨0, Fin.elim0⟩ true).1 = 1 from rfl), good_ich,
        ite_eq_left (show (⟨0, Fin.elim0⟩ : IHist Bool).1 = 0 from rfl)]
      rfl
    have hlab : diffLab 1 (ich ⟨0, Fin.elim0⟩ true) = 1 / 2 := by
      unfold diffLab
      rw [ite_eq_right (by decide : (ich ⟨0, Fin.elim0⟩ true).1 ≠ 0),
        ite_eq_left (show (ich ⟨0, Fin.elim0⟩ true).1 = 1 from rfl), good_ich,
        ite_eq_left (show (⟨0, Fin.elim0⟩ : IHist Bool).1 = 0 from rfl)]
      rfl
    rw [hlam, hlab]
    ring
  have hy_bad : (diffW K q).y q z 1 (ich ⟨0, Fin.elim0⟩ false) = 29 * Y / 100 := by
    rw [ey]
    have hlam : diffLam (ich ⟨0, Fin.elim0⟩ false) = 1 / 50 := by
      unfold diffLam
      rw [ite_eq_left (show (ich ⟨0, Fin.elim0⟩ false).1 = 1 from rfl), good_ich,
        ite_eq_left (show (⟨0, Fin.elim0⟩ : IHist Bool).1 = 0 from rfl)]
      rfl
    have hlab : diffLab 1 (ich ⟨0, Fin.elim0⟩ false) = 29 / 61 := by
      unfold diffLab
      rw [ite_eq_right (by decide : (ich ⟨0, Fin.elim0⟩ false).1 ≠ 0),
        ite_eq_left (show (ich ⟨0, Fin.elim0⟩ false).1 = 1 from rfl), good_ich,
        ite_eq_left (show (⟨0, Fin.elim0⟩ : IHist Bool).1 = 0 from rfl)]
      rfl
    rw [hlam, hlab]
    ring
  refine ⟨K, q, q, Y, X0, X1, z, a, d, s, hK, hY, hX0pos, hX0lt, hb, ho, hβ0, hβ1,
    hVote, fun n => ⟨?_, ?_⟩, hr_good, hr_bad, ?_, hy_good, hy_bad, hworth_lender,
    fun n => ⟨hworth_worker n, ?_⟩⟩
  · rw [hd1]
    linarith [hdue_pos n]
  · rw [hd0]
    exact hdue_pos n
  · rw [hr_good, hr_bad]
    norm_num
  · rw [hd1, hs1]
    ring

end Differing


/-! ## The yearly economy in which the shock repeats at every date -/

section Repeated

/-- The most recent shock in a history, `false` at the root. -/
def lastShock (n : IHist Bool) : Bool :=
  if h : 0 < n.1 then n.2 ⟨n.1 - 1, by omega⟩ else false

theorem lastShock_ich (n : IHist Bool) (t : Bool) : lastShock (ich n t) = t := by
  unfold lastShock ich
  rw [dite_eq_left (by omega : 0 < n.1 + 1)]
  exact Fin.snoc_last (α := fun _ => Bool) t n.2

/-- The levy, at every date. Nothing after a good shock, `1/50` after a bad
shock, and `1/100` at the first date. This is what makes the return differ
between the two shocks at every date, not only the second. -/
noncomputable def repLam (n : IHist Bool) : ℝ :=
  if n.1 = 0 then 1 / 100 else if lastShock n then 0 else 1 / 50

/-- Labour parts, at every date. A quarter for the worker at the first date,
a half after a good shock and `29/61` after a bad shock at every later date.
These parts make the lender's income the same after either shock at every
date: its part is a half of wages `62Y/100` after a good shock, and `32/61`
of wages `61Y/100` after a bad shock, and both are `31Y/100` before the
return on capital brought in. The worker's pay is `31Y/100` after a good
shock and `29Y/100` after a bad shock, at every date. -/
noncomputable def repLab (j : Fin 2) (n : IHist Bool) : ℝ :=
  if n.1 = 0 then ![3 / 4, 1 / 4] j
  else if lastShock n then ![1 / 2, 1 / 2] j else ![32 / 61, 29 / 61] j

/-- The yearly primitives, with patience `diffQ` and `17/20`. -/
noncomputable def repP (K q : ℝ) : CanonicalPrimitives (Fin 2) (Fin 1) (Fin 1) :=
  { restP K q with β := ![diffQ, 17 / 20] }

/-- The yearly economy on the shock tree. The split of the levy on the ballot
runs from a half to one, and a half is the split in force in the witness
below, so a ballot can only raise the split. Financing is open, each shock
has chance a half, and the first household holds all first claims. -/
noncomputable def repW (K q : ℝ) : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { twinD q (1 / 2) 1 0 with
    P := repP K q, prod := fixedL (repP K q), x0 := ![1, 0]
    lam := repLam, kap := fun _ => 1, pr := fun n => (1 / 2) ^ n.1
    lq := 1 / 2, lab := repLab
    keep :=
      { lq_pos := by norm_num
        lq_le := by norm_num
        lab_low := fun j n => by
          show 1 / 2 * (1 / 2 : ℝ) ≤ repLab j n
          unfold repLab
          split_ifs <;> fin_cases j <;> norm_num
        lab_sum := fun _ n => by
          unfold repLab
          split_ifs <;> norm_num [Fin.sum_univ_two]
        lab_shut := fun _ _ _ h0 _ => absurd h0 one_ne_zero
        lo_ge := fun _ => le_rfl
        lo_le := fun h _ => h
        hi_le := fun _ => le_rfl
        quota := fun h _ => h
        cont := fun h _ j => h j } }

theorem repP_regular {K q : ℝ} (hK : 0 < K) (hq : 0 < q) : Regular (repP K q) :=
  { restP_regular hK hq with
    β_pos := fun j => by fin_cases j <;> norm_num [repP, diffQ] }

theorem repW_base {K q : ℝ} (hK : 0 < K) (hq : 0 < q) :
    VoteBase (repW K q).toVData (1 / 50) :=
  { twinD_base (q := q) (lo := 1 / 2) (hi := 1) (d := 0) hq (by norm_num)
      (by norm_num) le_rfl le_rfl one_pos with
    reg := repP_regular hK hq
    mreg := fixedL_reg (repP_regular hK hq) (by norm_num [repP, restP, twinP, scarceP, ordP])
    top := fixedL_top (repP_regular hK hq) (by norm_num [repP, restP, twinP, scarceP, ordP])
    β_lt_one := fun j => by
      show (repP K q).β j < 1
      fin_cases j <;> norm_num [repP, diffQ]
    able := fun _ => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)
    x0_nonneg := fun j => by
      show 0 ≤ (![1, 0] : Fin 2 → ℝ) j
      fin_cases j <;> norm_num
    x0_sum := by show ∑ j, (![1, 0] : Fin 2 → ℝ) j = 1; rw [Fin.sum_univ_two]; simp }

theorem repW_ok (K q : ℝ) : InfOK (repW K q) (1 / 50) 0 where
  lam_nonneg := fun n => by
    show (0 : ℝ) ≤ repLam n
    unfold repLam
    split_ifs <;> norm_num
  lam_le := fun n => by
    show repLam n ≤ 1 / 50
    unfold repLam
    split_ifs <;> norm_num
  open_or := fun _ => Or.inr rfl
  rows := fun n => by rw [row_eq]; simp [repW]
  pr_pos := fun n => by show 0 < (1 / 2 : ℝ) ^ n.1; positivity
  pr_root := fun _ => rfl
  pr_sum := fun n => by
    show (∑ t : Bool, (1 / 2 : ℝ) ^ (ich n t).1) = (1 / 2) ^ n.1
    rw [Fintype.sum_bool]
    show (1 / 2 : ℝ) ^ (n.1 + 1) + (1 / 2) ^ (n.1 + 1) = (1 / 2) ^ n.1
    rw [pow_succ]
    ring

/-- Capital, capacity, split and share that do not move. The split is a half. -/
noncomputable def repZ (K C : ℝ) : Plan (IHist Bool) := fun _ => ![K, C, 1 / 2, 0]

/-- Prices, incomes and ballots of the differing-return economy at rest. The
return is `25/24 - repLam n * Y / (2K)`, so it is `25/24` after a good shock
at every date, `2569/2475` after a bad shock at every date, and `41177/39600`
at the first date. Wages are `(62/100 - repLam n / 2) * Y`. -/
theorem rep_facts {K q : ℝ} (hK : 0 < K) (hq : 0 < q)
    (hD : (fixedL (restP K q)).D K = q)
    (hR : 24 / 25 * (33 / 100 * (fixedL (restP K q)).Y q K / K + 23 / 25) = 1) :
    let z := repZ K (capTot (repW K q).P)
    let Y := (fixedL (restP K q)).Y q K
    (∀ n, kN ((repW K q).full q) plain z n = K)
      ∧ (∀ n, (repW K q).r q z n = 25 / 24 - repLam n * Y / (2 * K))
      ∧ (∀ j n, (repW K q).y q z j n = repLab j n * (62 / 100 - repLam n / 2) * Y)
      ∧ (∀ n, capOut ((repW K q).full q) plain z n = capTot (repW K q).P)
      ∧ ∀ (a : Fin 2 → IHist Bool → ℝ) n θ,
          yInv ((repW K q).full q) plain z a n θ = (repW K q).y q z := by
  intro z Y
  have hb := repW_base hK hq
  have hcq : capTot (repW K q).P = q := by show ∑ _j : Fin 1, q = q; simp
  have eα : ((repW K q).full q).prod.α = 33 / 100 := by
    show (repP K q).α = 33 / 100
    norm_num [repP, restP, twinP, scarceP, ordP]
  have eδ : ((repW K q).full q).P.δ = 2 / 25 := by
    show (repP K q).δ = 2 / 25
    norm_num [repP, restP, twinP, scarceP, ordP]
  have eω : ((repW K q).full q).prod.ω = 62 / 100 := by
    show 1 - (repP K q).α - (repP K q).γ = 62 / 100
    norm_num [repP, restP, twinP, scarceP, ordP]
  have hY : ((repW K q).full q).prod.Y q K = (fixedL (restP K q)).Y q K := rfl
  have hD' : (repW K q).prod.D K ≤ capTot (repP K q) := by
    show (fixedL (repP K q)).D K ≤ capTot (repP K q)
    rw [show capTot (repP K q) = q from hcq]
    have h1 : (fixedL (repP K q)).D K = (fixedL (restP K q)).D K := rfl
    rw [h1, hD]
  have eK : ∀ n, kN ((repW K q).full q) plain z n = K := fun n => by
    unfold kN
    rcases ((repW K q).full q).tr.par n with _ | m <;> rfl
  have eC : ∀ n, cap ((repW K q).full q) z n = capTot (repW K q).P := fun n => by
    unfold cap
    rcases ((repW K q).full q).tr.par n with _ | m <;> rfl
  have ern : ∀ n, rnN ((repW K q).full q) plain z n = 0 := fun n => by
    unfold rnN
    rw [eK, eC]
    have hC : 0 < capTot (repP K q) := by
      rw [show capTot (repP K q) = q from hcq]
      exact hq
    show (repW K q).prod.rn (capTot (repP K q)) K = 0
    have hnn : 0 ≤ (repW K q).prod.rn (capTot (repP K q)) K :=
      hb.mreg.rn_nonneg hC hK
    have hiff : 0 < (repW K q).prod.rn (capTot (repP K q)) K
        ↔ capTot (repP K q) < (repW K q).prod.D K :=
      hb.mreg.rn_pos_iff hC hK
    refine le_antisymm (not_lt.1 fun h' => ?_) hnn
    linarith [hiff.1 h', hD']
  have ebase : ∀ n, baseN ((repW K q).full q) z n = 0 := fun n => by
    unfold baseN
    rw [eC, show ((repW K q).full q).dc = 0 from rfl,
      show ((repW K q).full q).cl n = q from rfl, hcq]
    simp
  have etop : ∀ n, topN ((repW K q).full q) plain z n = 0 := fun n => by
    unfold topN
    rw [ern]
    exact min_eq_left (mul_nonneg hb.bc_pos.le (le_max_left _ _))
  have esp : ∀ n θ, spN ((repW K q).full q) plain z n θ = 0 := fun n θ => by
    unfold spN
    rw [ebase, etop]
    split_ifs <;> ring
  have ei : ∀ n, iN ((repW K q).full q) plain z n = 0 := fun n => esp n _
  refine ⟨eK, fun n => ?_, fun j n => ?_, fun n => ?_, fun a n θ => ?_⟩
  · show capI ((repW K q).full q) plain z n / kN ((repW K q).full q) plain z n
      = 25 / 24 - repLam n * Y / (2 * K)
    unfold capI yN
    rw [ern, ei, eK, eC, hcq, show z n 2 = 1 / 2 from rfl,
      show ((repW K q).full q).lam n = repLam n from rfl, eα, eδ, hY]
    have hK' : K ≠ 0 := hK.ne'
    have hR2 : 33 / 100 * Y + 23 / 25 * K = 25 / 24 * K := by
      have h1 := congrArg (· * K) hR
      field_simp at h1
      linarith [h1]
    field_simp
    linarith [hR2]
  · show repLab j n * wgN ((repW K q).full q) plain z n
      = repLab j n * (62 / 100 - repLam n / 2) * Y
    rw [show repLab j n * (62 / 100 - repLam n / 2) * Y
        = repLab j n * ((62 / 100 - repLam n / 2) * Y) by ring]
    congr 1
    unfold wgN yN
    rw [eK, eC, hcq, show z n 2 = 1 / 2 from rfl,
      show ((repW K q).full q).lam n = repLam n from rfl, eω, hY]
    ring
  · unfold capOut
    rw [ite_eq_left (inner_full n), ei, eC]
    show (1 - ((repW K q).full q).dc) * capTot (repW K q).P + 0 / ((repW K q).full q).bc
      = capTot (repW K q).P
    rw [show ((repW K q).full q).dc = 0 from rfl]
    simp
  · funext i m
    unfold yInv
    have e1 : capTh ((repW K q).full q) plain z n θ
        = capTh ((repW K q).full q) plain z n (z n 3) := by
      unfold capTh
      rw [esp, esp]
    rw [ei, esp, e1, sub_self, sub_self, mul_zero, ite_self, ite_self, add_zero, add_zero]
    rfl

set_option maxHeartbeats 1600000 in
/-- **Witness: somebody owes at a fixed interest, and the return differs by
shock at every date (PROVED).** Yearly numbers, repeated shocks. The levy is
`0` after a good shock and `1/50` after a bad shock at every date after the
first, `1/100` at the first date, and the split in force is a half, so the
return on claims is `25/24` after a good shock and `2569/2475` after a bad
shock at every date. Patience is `39600/41177`, the reciprocal of the average
return `41177/39600`, against `17/20`. At the fixed price `39600/41177` the
worker owes the same amount `X = 117Y/800` due at every node, whichever
shock comes, and is at its borrower limit there, with a safe unit worth less
than the price to it. The lender holds all the claims, lends at every node,
eats the same meal at every node, and a safe unit is worth exactly the price
to it: its higher capital income after a good shock is cancelled by its
lower pay for work there, at every date. The worker's meal is `Y/100` above
its first-date meal after a good shock and `Y/100` below it after a bad
shock, at every date, paid for by its pay there. At every node no one fixed
payment is a loan in claims at both shocks (`return_differ_NEGATIVE`): the
fixed loan and the claims are held side by side, and the varying-return
bracket is what makes the claims plan best. This is a vote equilibrium with
no last date, and the split ballot moves incomes. The ballot runs from a
half to one and a half is in force, so it can only raise the split. Raising
it at a node moves income from the lender, who holds all the claims and
whose part of labour is below one, to the worker, who holds no claims: the
exact changes are the last conjuncts below, and at the first date a ballot
of one moves `Y/800` to the worker. The worker would gain income and has no
votes. Every decisive coalition contains the lender, and the lender's
weighted income change is never positive, so by
`trade_supports_moving_of_euler_varying` no decisive coalition gains. The
investment ballot is still quiet, since there is compute to spare. Below a
half the sign flips and the lender's income would rise
(`split_below_NEGATIVE`), so the lower bound of the ballot is essential.
Existence in general from differing patience alone remains OPEN, as does
existence with a ballot that can move both ways from an interior split, or
with no household in every decisive coalition. -/
theorem fixed_repeated_shocks_witness :
    ∃ (K q c Y X : ℝ) (z : Plan (IHist Bool)) (a d s : Fin 2 → IHist Bool → ℝ),
      0 < K ∧ 0 < Y ∧ 0 < X ∧ X = 117 * Y / 800 ∧
      VoteBase (repW K q).toVData (1 / 50) ∧ InfOK (repW K q) (1 / 50) 0 ∧
      (repW K q).P.β 0 = diffQ ∧ (repW K q).P.β 1 = 17 / 20 ∧
      VoteEqX (repW K q) s c (fun _ => diffQ) z a d ∧
      (∀ n, d 1 n = -X ∧ d 0 n = X) ∧
      (∀ n, (repW K q).r c z (ich n true) = 25 / 24
        ∧ (repW K q).r c z (ich n false) = 2569 / 2475
        ∧ (repW K q).r c z (ich n true) ≠ (repW K q).r c z (ich n false)) ∧
      (∀ n (x : ℝ), x ≠ 0 → ¬ ∃ p : ℝ,
        p = (repW K q).r c z (ich n true) * x
          ∧ p = (repW K q).r c z (ich n false) * x) ∧
      (∀ n, (repW K q).y c z 1 (ich n true) = 31 * Y / 100
        ∧ (repW K q).y c z 1 (ich n false) = 29 * Y / 100) ∧
      (∀ n, worthX (repW K q) c (fun _ => diffQ) z a d 0 n = diffQ) ∧
      (∀ n, worthX (repW K q) c (fun _ => diffQ) z a d 1 n ≤ diffQ
        ∧ diffQ * d 1 n = -s 1 n) ∧
      (∀ n, (repW K q).lo n = 1 / 2 ∧ (repW K q).hi n = 1 ∧ z n 2 = 1 / 2) ∧
      (∀ n (τ : ℝ),
        ySplit ((repW K q).full c) plain z a n τ 1 n - (repW K q).y c z 1 n
          = (τ - 1 / 2) * (repLam n * Y) * repLab 1 n
        ∧ ySplit ((repW K q).full c) plain z a n τ 0 n - (repW K q).y c z 0 n
          = (τ - 1 / 2) * (repLam n * Y) * (repLab 0 n - 1)) ∧
      ∀ n (τ : ℝ), τ < 1 / 2 → 0 < repLam n →
        (repW K q).y c z 0 n
          < ySplit ((repW K q).full c) plain z a n τ 0 n := by
  obtain ⟨K, q, hK, hq, hDcap, hR⟩ := rest_level
  have hb := repW_base hK hq
  have ho := repW_ok K q
  have hcq : capTot (repW K q).P = q := by show ∑ _j : Fin 1, q = q; simp
  set Y : ℝ := (fixedL (restP K q)).Y q K with hY_def
  have hY : 0 < Y := hb.mreg.Y_pos (by rw [← hcq]; exact capTot_pos hb.reg) hK
  have hYK : Y = 73 * K / 198 := by
    have h1 := congrArg (· * K) hR
    field_simp at h1
    linarith [h1]
  set z : Plan (IHist Bool) := repZ K (capTot (repW K q).P) with hz_def
  obtain ⟨eK, er, ey, eco, eiv⟩ := rep_facts hK hq hDcap hR
  rw [← hz_def] at eK er ey eco eiv
  rw [← hY_def] at er ey
  have hq0 : 0 < diffQ := by norm_num [diffQ]
  have hq1 : diffQ < 1 := by norm_num [diffQ]
  have hqlo : 24 / 25 < diffQ := by norm_num [diffQ]
  have hβ0 : (repW K q).P.β 0 = diffQ := rfl
  have hβ1 : (repW K q).P.β 1 = 17 / 20 := rfl
  have hrest : diffQ * (25 / 24 - Y / (200 * K)) = 1 := by
    rw [hYK]
    unfold diffQ
    field_simp
    norm_num
  -- The amount due is the same at every node. `117Y/800` is the difference
  -- between the lender's first-date income before loans and its income after
  -- either shock, so its meal is the same at every node. The worker's meal
  -- is then `Mval` at the first date and `Mval ± Y/100` by the latest shock.
  set X : ℝ := 117 * Y / 800 with hX_def
  have hXpos : 0 < X := by rw [hX_def]; positivity
  have hXle : X ≤ 29 * Y / 100 := by rw [hX_def]; linarith [hY]
  set Lval : ℝ := K / 24 + 31 * Y / 100 + (1 - diffQ) * X with hL_def
  set Mval : ℝ := 123 * Y / 800 + diffQ * X with hM_def
  have hM_low : 29 * Y / 100 ≤ Mval := by
    rw [hM_def, hX_def]
    have h1 : (24 / 25) * (117 * Y / 800) ≤ diffQ * (117 * Y / 800) :=
      mul_le_mul_of_nonneg_right hqlo.le (by positivity)
    linarith [h1, hY]
  have hM_high : Mval ≤ 3 * Y / 10 := by
    rw [hM_def, hX_def]
    have h1 : diffQ * (117 * Y / 800) ≤ 1 * (117 * Y / 800) :=
      mul_le_mul_of_nonneg_right hq1.le (by positivity)
    linarith [h1, hY]
  have hL_low : K / 24 + 31 * Y / 100 ≤ Lval := by
    rw [hL_def]
    have h1 : 0 ≤ (1 - diffQ) * X := mul_nonneg (by linarith) hXpos.le
    linarith [h1]
  -- claims, loans and limits
  set a : Fin 2 → IHist Bool → ℝ := fun j _ => ![K, 0] j with ha_def
  set due : IHist Bool → ℝ := fun _ => X with hdue_def
  set d : Fin 2 → IHist Bool → ℝ := fun j n => if j = 1 then -due n else due n with hd_def
  set s : Fin 2 → IHist Bool → ℝ := fun j n => if j = 1 then diffQ * due n else 0 with hs_def
  have ha0 : ∀ n, a 0 n = K := fun n => rfl
  have ha1 : ∀ n, a 1 n = 0 := fun n => rfl
  have hd0 : ∀ n, d 0 n = due n := fun n => rfl
  have hd1 : ∀ n, d 1 n = -due n := fun n => rfl
  have hs0 : ∀ n, s 0 n = 0 := fun n => rfl
  have hs1 : ∀ n, s 1 n = diffQ * due n := fun n => rfl
  have hdue_pos : ∀ n, 0 < due n := fun _ => hXpos
  have hdue_le : ∀ n, due n ≤ X := fun _ => le_rfl
  have hlam_nonneg : ∀ n, 0 ≤ repLam n := by
    intro n
    unfold repLam
    split_ifs <;> norm_num
  have hlam_le : ∀ n, repLam n ≤ 1 / 50 := by
    intro n
    unfold repLam
    split_ifs <;> norm_num
  have hlab0_low : ∀ n, 1 / 2 ≤ repLab 0 n := by
    intro n
    unfold repLab
    split_ifs <;> norm_num
  have hlab1_low : ∀ n, 1 / 4 ≤ repLab 1 n := by
    intro n
    unfold repLab
    split_ifs <;> norm_num
  have hlab1_child : ∀ n t, 29 / 61 ≤ repLab 1 (ich n t) := by
    intro n t
    unfold repLab
    rw [ite_eq_right (by show n.1 + 1 ≠ 0; omega), lastShock_ich]
    cases t <;> norm_num
  have hwg_low : ∀ n, 61 / 100 ≤ 62 / 100 - repLam n / 2 := fun n => by
    have := hlam_le n
    linarith
  have hy0_low : ∀ n, 61 * Y / 200 ≤ (repW K q).y q z 0 n := by
    intro n
    rw [ey]
    calc 61 * Y / 200 = (1 / 2) * (61 / 100) * Y := by ring
      _ ≤ repLab 0 n * (62 / 100 - repLam n / 2) * Y :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hlab0_low n) (hwg_low n) (by norm_num)
              (by linarith [hlab0_low n])) hY.le
  have hy1_nonneg : ∀ n, 0 ≤ (repW K q).y q z 1 n := by
    intro n
    rw [ey]
    refine mul_nonneg (mul_nonneg (by linarith [hlab1_low n]) ?_) hY.le
    have := hwg_low n
    linarith
  have hrK : ∀ n, (repW K q).r q z n * K = 25 * K / 24 - repLam n * Y / 2 := by
    intro n
    rw [er]
    field_simp
  -- meals with the loans in force
  set mv : Fin 2 → IHist Bool → ℝ := fun j n =>
    if j = 0 then Lval
    else if n.1 = 0 then Mval
    else if lastShock n then Mval + Y / 100 else Mval - Y / 100 with hmv_def
  have hmv_low : ∀ j n, Y / 4 ≤ mv j n := by
    intro j n
    rw [hmv_def]
    show Y / 4 ≤ if j = 0 then Lval
      else if n.1 = 0 then Mval
      else if lastShock n then Mval + Y / 100 else Mval - Y / 100
    split_ifs <;> linarith [hL_low, hM_low, hK, hY]
  have hmv_pos : ∀ j n, 0 < mv j n := fun j n => by
    have := hmv_low j n
    linarith [hY]
  have hain_val : ∀ j n, ain ((repW K q).house q) j (a j) n = ![K, 0] j := by
    intro j n
    unfold ain
    rcases hpar : ((repW K q).house q).tr.par n with _ | m
    · show (repW K q).x0 j * K = ![K, 0] j
      fin_cases j <;> norm_num [repW]
    · rfl
  have hmeal : ∀ j n, cN ((repW K q).house q) ((repW K q).r q z)
      (yF (fun _ => diffQ) d ((repW K q).y q z)) j (a j) n = mv j n := by
    intro j n
    by_cases h0 : n.1 = 0
    · have hbef : bef (itree Bool) d j n = 0 := by
        unfold bef
        have hp : (itree Bool).par n = none := by
          obtain ⟨t, v⟩ := n
          cases t with
          | zero => rfl
          | succ t => simp at h0
        rw [hp]
      have hdue : due n = X := rfl
      have hlam : repLam n = 1 / 100 := by
        unfold repLam
        rw [ite_eq_left h0]
      have hlab : repLab j n = ![3 / 4, 1 / 4] j := by
        unfold repLab
        rw [ite_eq_left h0]
      have hr := hrK n
      rw [hlam] at hr
      rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl <;>
        unfold cN yF <;>
        rw [hain_val, ey, hbef] <;>
        simp [hd0, hd1, ha0, ha1, hdue, hlam, hlab, hmv_def, h0, hr] <;>
        simp only [hL_def, hM_def, hX_def] <;> ring
    · obtain ⟨m, t, rfl⟩ := exists_ich (Nat.pos_of_ne_zero h0)
      have hbef : bef (itree Bool) d j (ich m t) = d j m := by
        unfold bef
        rw [show (itree Bool).par (ich m t) = some m from ipar_ich m t]
      have hdue_child : due (ich m t) = X := rfl
      have hdue_parent : due m = X := rfl
      have hdepth : (ich m t).1 ≠ 0 := by show m.1 + 1 ≠ 0; omega
      have hlast : lastShock (ich m t) = t := lastShock_ich m t
      have hlam : repLam (ich m t) = if t then 0 else 1 / 50 := by
        unfold repLam
        rw [ite_eq_right hdepth, hlast]
      have hlab : repLab j (ich m t)
          = if t then ![1 / 2, 1 / 2] j else ![32 / 61, 29 / 61] j := by
        unfold repLab
        rw [ite_eq_right hdepth, hlast]
      have hr := hrK (ich m t)
      rw [hlam] at hr
      rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl <;>
        cases t <;>
        unfold cN yF <;>
        rw [hain_val, ey, hbef] <;>
        simp [hd0, hd1, ha0, ha1, hdue_child, hdue_parent, hlam, hlab, hmv_def,
          hdepth, hlast, hr] <;>
        simp only [hL_def, hM_def, hX_def] <;> ring
  have hpos : ∀ j n, 0 < cN ((repW K q).house q) ((repW K q).r q z)
      (yF (fun _ => diffQ) d ((repW K q).y q z)) j (a j) n := by
    intro j n
    rw [hmeal]
    exact hmv_pos j n
  -- marginal weights, worths and brackets
  have hβpos : ∀ j, 0 < (repW K q).P.β j := by
    intro j
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hβ0]; exact hq0
    · rw [hβ1]; norm_num
  have hβlt : ∀ j, (repW K q).P.β j < 1 := by
    intro j
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hβ0]; exact hq1
    · rw [hβ1]; norm_num
  have hmu : ∀ j n, muX (repW K q) q (fun _ => diffQ) z a d j n
      = (repW K q).P.β j ^ n.1 * (1 / 2 : ℝ) ^ n.1 * mv j n ^ (-2 : ℝ) := by
    intro j n
    unfold muX
    rw [hmeal]
    rfl
  have hmu_pos : ∀ j n, 0 < muX (repW K q) q (fun _ => diffQ) z a d j n := by
    intro j n
    rw [hmu]
    refine mul_pos (mul_pos (pow_pos (hβpos j) _) (by positivity)) ?_
    exact Real.rpow_pos_of_pos (hmv_pos j n) _
  have he2 : ∀ x : ℝ, 0 < x → x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := fun x hx => by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
      Real.rpow_natCast]
  have hworth_factor : ∀ j n, worthX (repW K q) q (fun _ => diffQ) z a d j n
      = (repW K q).P.β j * (mv j n) ^ 2
        * ((mv j (ich n false)) ^ (-2 : ℝ) + (mv j (ich n true)) ^ (-2 : ℝ)) / 2 := by
    intro j n
    unfold worthX
    rw [Fintype.sum_bool, hmu, hmu, hmu, he2 _ (hmv_pos j n),
      he2 _ (hmv_pos j (ich n false)), he2 _ (hmv_pos j (ich n true))]
    show ((repW K q).P.β j ^ (n.1 + 1) * (1 / 2 : ℝ) ^ (n.1 + 1)
          * (mv j (ich n true) ^ 2)⁻¹
        + (repW K q).P.β j ^ (n.1 + 1) * (1 / 2 : ℝ) ^ (n.1 + 1)
          * (mv j (ich n false) ^ 2)⁻¹)
        / ((repW K q).P.β j ^ n.1 * (1 / 2 : ℝ) ^ n.1 * (mv j n ^ 2)⁻¹)
      = (repW K q).P.β j * mv j n ^ 2
        * ((mv j (ich n false) ^ 2)⁻¹ + (mv j (ich n true) ^ 2)⁻¹) / 2
    rw [pow_succ, pow_succ]
    field_simp [(hβpos j).ne', (hmv_pos j n).ne']
    ring
  have hbracket_factor : ∀ j n,
      (∑ t, muX (repW K q) q (fun _ => diffQ) z a d j (ich n t)
          * (repW K q).r q z (ich n t))
        - muX (repW K q) q (fun _ => diffQ) z a d j n
      = muX (repW K q) q (fun _ => diffQ) z a d j n
        * ((repW K q).P.β j * (mv j n) ^ 2
          * ((mv j (ich n false)) ^ (-2 : ℝ) * (repW K q).r q z (ich n false)
            + (mv j (ich n true)) ^ (-2 : ℝ) * (repW K q).r q z (ich n true)) / 2 - 1) := by
    intro j n
    rw [Fintype.sum_bool, hmu, hmu, hmu, he2 _ (hmv_pos j n),
      he2 _ (hmv_pos j (ich n false)), he2 _ (hmv_pos j (ich n true))]
    show (repW K q).P.β j ^ (n.1 + 1) * (1 / 2 : ℝ) ^ (n.1 + 1)
          * (mv j (ich n true) ^ 2)⁻¹ * (repW K q).r q z (ich n true)
        + (repW K q).P.β j ^ (n.1 + 1) * (1 / 2 : ℝ) ^ (n.1 + 1)
          * (mv j (ich n false) ^ 2)⁻¹ * (repW K q).r q z (ich n false)
        - (repW K q).P.β j ^ n.1 * (1 / 2 : ℝ) ^ n.1 * (mv j n ^ 2)⁻¹
      = (repW K q).P.β j ^ n.1 * (1 / 2 : ℝ) ^ n.1 * (mv j n ^ 2)⁻¹
        * ((repW K q).P.β j * mv j n ^ 2
          * ((mv j (ich n false) ^ 2)⁻¹ * (repW K q).r q z (ich n false)
            + (mv j (ich n true) ^ 2)⁻¹ * (repW K q).r q z (ich n true)) / 2 - 1)
    rw [pow_succ, pow_succ]
    field_simp [(hmv_pos j n).ne']
    ring
  have hmv_lender : ∀ n, mv 0 n = Lval := fun n => rfl
  have hmv_worker_child : ∀ n t,
      mv 1 (ich n t) = if t then Mval + Y / 100 else Mval - Y / 100 := by
    intro n t
    rw [hmv_def]
    simp only [show (1 : Fin 2) ≠ 0 by norm_num, ite_false,
      show (ich n t).1 ≠ 0 by show n.1 + 1 ≠ 0; omega, ite_false, lastShock_ich]
  have hr_child : ∀ n t,
      (repW K q).r q z (ich n t)
        = if t then 25 / 24 else 25 / 24 - Y / (100 * K) := by
    intro n t
    rw [er]
    have hlam : repLam (ich n t) = if t then 0 else 1 / 50 := by
      unfold repLam
      rw [ite_eq_right (by show n.1 + 1 ≠ 0; omega), lastShock_ich]
    rw [hlam]
    cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring
  have hr_le : ∀ n, (repW K q).r q z n ≤ 25 / 24 := by
    intro n
    rw [er]
    have h1 : 0 ≤ repLam n * Y / (2 * K) :=
      div_nonneg (mul_nonneg (hlam_nonneg n) hY.le) (by linarith [hK])
    linarith [h1]
  -- ratio bounds for the worker's meal
  have hMpos : 0 < Mval := by linarith [hM_low, hY]
  have hratio1 : (Mval / (Mval - Y / 100)) ^ 2 ≤ 961 / 841 := by
    have h1 : Mval / (Mval - Y / 100) ≤ 31 / 29 := by
      rw [div_le_iff₀ (by linarith [hM_low, hY])]
      linarith [hM_low, hY]
    calc (Mval / (Mval - Y / 100)) ^ 2 ≤ (31 / 29 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hMpos.le (by linarith [hM_low, hY])) h1 2
      _ = 961 / 841 := by norm_num
  have hratio2 : (Mval / (Mval + Y / 100)) ^ 2 ≤ 1 := by
    have h1 : Mval / (Mval + Y / 100) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [hY]) (by linarith [hMpos, hY])
    calc (Mval / (Mval + Y / 100)) ^ 2 ≤ (1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hMpos.le (by linarith [hMpos, hY])) h1 2
      _ = 1 := by norm_num
  have hratio5 : ((Mval + Y / 100) / (Mval - Y / 100)) ^ 2 ≤ 225 / 196 := by
    have h1 : (Mval + Y / 100) / (Mval - Y / 100) ≤ 15 / 14 := by
      rw [div_le_iff₀ (by linarith [hM_low, hY])]
      linarith [hM_low, hY]
    calc ((Mval + Y / 100) / (Mval - Y / 100)) ^ 2 ≤ (15 / 14 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (by linarith [hMpos, hY])
            (by linarith [hM_low, hY])) h1 2
      _ = 225 / 196 := by norm_num
  have hratio6 : ((Mval - Y / 100) / (Mval + Y / 100)) ^ 2 ≤ 1 := by
    have h1 : (Mval - Y / 100) / (Mval + Y / 100) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [hY]) (by linarith [hMpos, hY])
    calc ((Mval - Y / 100) / (Mval + Y / 100)) ^ 2 ≤ (1 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (by linarith [hM_low, hY])
            (by linarith [hMpos, hY])) h1 2
      _ = 1 := by norm_num
  have hfactor_eq : ∀ {β x u v : ℝ}, 0 < x → 0 < u → 0 < v →
      β * x ^ 2 * (u ^ (-2 : ℝ) + v ^ (-2 : ℝ)) / 2
        = β * ((x / u) ^ 2 + (x / v) ^ 2) / 2 := by
    intro β x u v hx hu hv
    have e1 : (x / u) ^ 2 = x ^ 2 * (u ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    have e2 : (x / v) ^ 2 = x ^ 2 * (v ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    rw [he2 u hu, he2 v hv, e1, e2]
    ring
  have hfactor_eq_r : ∀ {β x u v r₁ r₂ : ℝ}, 0 < x → 0 < u → 0 < v →
      β * x ^ 2 * (u ^ (-2 : ℝ) * r₁ + v ^ (-2 : ℝ) * r₂) / 2
        = β * ((x / u) ^ 2 * r₁ + (x / v) ^ 2 * r₂) / 2 := by
    intro β x u v r₁ r₂ hx hu hv
    have e1 : (x / u) ^ 2 = x ^ 2 * (u ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    have e2 : (x / v) ^ 2 = x ^ 2 * (v ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
    rw [he2 u hu, he2 v hv, e1, e2]
    ring
  have hLpos : 0 < Lval := by linarith [hL_low, hK, hY]
  have hmv_worker_root : ∀ n, n.1 = 0 → mv 1 n = Mval := by
    intro n hn
    rw [hmv_def]
    simp only [show (1 : Fin 2) ≠ 0 by norm_num, ite_false, hn, ite_true]
  have hmv_worker_nonroot : ∀ n, n.1 ≠ 0 →
      mv 1 n = if lastShock n then Mval + Y / 100 else Mval - Y / 100 := by
    intro n hn
    rw [hmv_def]
    simp only [show (1 : Fin 2) ≠ 0 by norm_num, ite_false, hn, ite_false]
  have hr_nonneg : ∀ n, 0 ≤ (repW K q).r q z n := by
    intro n
    rw [er, hYK]
    have h1 : repLam n * (73 * K / 198) / (2 * K) = repLam n * 73 / 396 := by
      field_simp
      ring
    rw [h1]
    have h2 := hlam_le n
    linarith [h2]
  have hworth_lender : ∀ n, worthX (repW K q) q (fun _ => diffQ) z a d 0 n = diffQ := by
    intro n
    rw [hworth_factor, hβ0, hmv_lender, hmv_lender, hmv_lender,
      hfactor_eq (β := diffQ) (x := Lval) (u := Lval) (v := Lval) hLpos hLpos hLpos,
      div_self hLpos.ne']
    norm_num
  have hworth_worker : ∀ n, worthX (repW K q) q (fun _ => diffQ) z a d 1 n ≤ diffQ := by
    intro n
    by_cases h0 : n.1 = 0
    · rw [hworth_factor, hβ1, hmv_worker_root n h0,
        hmv_worker_child n false, hmv_worker_child n true]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [hfactor_eq (β := 17 / 20) (x := Mval) (u := Mval - Y / 100) (v := Mval + Y / 100)
        hMpos (by linarith [hM_low, hY]) (by linarith [hMpos, hY])]
      linarith [hratio1, hratio2, hqlo]
    · rw [hworth_factor, hβ1, hmv_worker_nonroot n h0,
        hmv_worker_child n false, hmv_worker_child n true]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      by_cases hg : lastShock n
      · rw [ite_eq_left hg, hfactor_eq (β := 17 / 20) (x := Mval + Y / 100)
          (u := Mval - Y / 100) (v := Mval + Y / 100)
          (by linarith [hMpos, hY]) (by linarith [hM_low, hY])
          (by linarith [hMpos, hY]),
          div_self (by linarith [hMpos, hY] : Mval + Y / 100 ≠ 0)]
        linarith [hratio5, hqlo]
      · rw [ite_eq_right hg, hfactor_eq (β := 17 / 20) (x := Mval - Y / 100)
          (u := Mval - Y / 100) (v := Mval + Y / 100)
          (by linarith [hM_low, hY]) (by linarith [hM_low, hY])
          (by linarith [hMpos, hY]),
          div_self (by linarith [hM_low, hY] : Mval - Y / 100 ≠ 0)]
        linarith [hratio6, hqlo]
  have hbracket_lender : ∀ n,
      (∑ t, muX (repW K q) q (fun _ => diffQ) z a d 0 (ich n t)
          * (repW K q).r q z (ich n t))
        - muX (repW K q) q (fun _ => diffQ) z a d 0 n = 0 := by
    intro n
    rw [hbracket_factor, hβ0, hmv_lender, hmv_lender, hmv_lender,
      hfactor_eq_r (β := diffQ) (x := Lval) (u := Lval) (v := Lval) hLpos hLpos hLpos,
      div_self hLpos.ne', hr_child n false, hr_child n true]
    simp only [Bool.false_eq_true, ite_false, ite_true, one_pow, one_mul]
    have h1 : diffQ * ((25 / 24 - Y / (100 * K)) + 25 / 24) / 2 = 1 := by
      have h2 : (25 / 24 - Y / (100 * K) + 25 / 24) / 2 = 25 / 24 - Y / (200 * K) := by
        field_simp
        ring
      calc diffQ * ((25 / 24 - Y / (100 * K)) + 25 / 24) / 2
          = diffQ * (25 / 24 - Y / (200 * K)) := by rw [← h2]; ring
        _ = 1 := hrest
    rw [h1]
    simp
  have hYKb1 : Y / (100 * K) ≤ 25 / 24 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 100 * K)]
    linarith [hYK, hK]
  have hYKb2 : Y / (200 * K) ≤ 25 / 24 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 200 * K)]
    linarith [hYK, hK]
  have hbracket_worker : ∀ n,
      (∑ t, muX (repW K q) q (fun _ => diffQ) z a d 1 (ich n t)
          * (repW K q).r q z (ich n t))
        - muX (repW K q) q (fun _ => diffQ) z a d 1 n ≤ 0 := by
    intro n
    rw [hbracket_factor, hβ1]
    refine mul_nonpos_of_nonneg_of_nonpos (hmu_pos 1 n).le ?_
    by_cases h0 : n.1 = 0
    · rw [hmv_worker_root n h0, hmv_worker_child n false, hmv_worker_child n true,
        hr_child n false, hr_child n true]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [hfactor_eq_r (β := 17 / 20) (x := Mval) (u := Mval - Y / 100)
        (v := Mval + Y / 100) hMpos (by linarith [hM_low, hY])
        (by linarith [hMpos, hY])]
      have ht1 : (Mval / (Mval - Y / 100)) ^ 2 * (25 / 24 - Y / (100 * K))
          ≤ (961 / 841) * (25 / 24) :=
        mul_le_mul hratio1 (by
          have h1 : 0 ≤ Y / (100 * K) := by positivity
          linarith [h1]) (by
          have h1 : 0 ≤ Y / (100 * K) := by positivity
          linarith [hYKb1]) (by norm_num)
      have ht2 : (Mval / (Mval + Y / 100)) ^ 2 * (25 / 24 : ℝ) ≤ 25 / 24 := by
        have h1 := mul_le_mul_of_nonneg_right hratio2 (by norm_num : (0:ℝ) ≤ 25 / 24)
        linarith [h1]
      linarith [ht1, ht2]
    · rw [hmv_worker_nonroot n h0, hmv_worker_child n false, hmv_worker_child n true,
        hr_child n false, hr_child n true]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      by_cases hg : lastShock n
      · rw [ite_eq_left hg, hfactor_eq_r (β := 17 / 20) (x := Mval + Y / 100)
          (u := Mval - Y / 100) (v := Mval + Y / 100)
          (by linarith [hMpos, hY]) (by linarith [hM_low, hY])
          (by linarith [hMpos, hY]),
          div_self (by linarith [hMpos, hY] : Mval + Y / 100 ≠ 0)]
        have ht1 : ((Mval + Y / 100) / (Mval - Y / 100)) ^ 2
            * (25 / 24 - Y / (100 * K)) ≤ (225 / 196) * (25 / 24) :=
          mul_le_mul hratio5 (by
            have h1 : 0 ≤ Y / (100 * K) := by positivity
            linarith [h1]) (by
            have h1 : 0 ≤ Y / (100 * K) := by positivity
            linarith [hYKb1]) (by norm_num)
        simp only [one_pow, one_mul]
        linarith [ht1]
      · rw [ite_eq_right hg, hfactor_eq_r (β := 17 / 20) (x := Mval - Y / 100)
          (u := Mval - Y / 100) (v := Mval + Y / 100)
          (by linarith [hM_low, hY]) (by linarith [hM_low, hY])
          (by linarith [hMpos, hY]),
          div_self (by linarith [hM_low, hY] : Mval - Y / 100 ≠ 0)]
        have ht2 : ((Mval - Y / 100) / (Mval + Y / 100)) ^ 2 * (25 / 24 : ℝ)
            ≤ 25 / 24 := by
          have h1 := mul_le_mul_of_nonneg_right hratio6 (by norm_num : (0:ℝ) ≤ 25 / 24)
          linarith [h1]
        have ht1 : (1 : ℝ) ^ 2 * (25 / 24 - Y / (100 * K)) ≤ 25 / 24 := by
          have h1 : 0 ≤ Y / (100 * K) := by positivity
          simp only [one_pow, one_mul]
          linarith [h1]
        linarith [ht1, ht2]
  have heuler : ∀ j n (b : ℝ), 0 ≤ b →
      ((∑ t, muX (repW K q) q (fun _ => diffQ) z a d j (ich n t)
          * (repW K q).r q z (ich n t))
        - muX (repW K q) q (fun _ => diffQ) z a d j n) * (b - a j n) ≤ 0 := by
    intro j n b hbnd
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hbracket_lender n, zero_mul]
    · simp only [ha1, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (hbracket_worker n) hbnd
  have hterm : ∀ j, Tendsto (fun N => dat N fun n =>
      muX (repW K q) q (fun _ => diffQ) z a d j n * a j n) atTop (𝓝 0) := by
    intro j
    have h1 := dat_tendsto_zero_of_meal_bound (β := (repW K q).P.β j) (m := Y / 4)
      (C := K) (meal := mv j) (hold := a j) (hβpos j).le (hβlt j) (by linarith [hY])
      hK.le (hmv_low j) (fun n => by
        rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
        · simp only [ha0]; exact ⟨hK.le, le_rfl⟩
        · simp only [ha1]; exact ⟨le_rfl, hK.le⟩)
    simpa only [hmu] using h1
  have hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => ((repW K q).house q).π j n
      * cN ((repW K q).house q) ((repW K q).r q z)
          (yF (fun _ => diffQ) d ((repW K q).y q z)) j (a j) n
        ^ (1 - (repW K q).σ j)) atTop (𝓝 Q) := by
    intro j
    obtain ⟨Q, hQj⟩ := dsum_tendsto_of_meal_bound (β := (repW K q).P.β j) (m := Y / 4)
      (meal := mv j) (hβpos j).le (hβlt j) (by linarith [hY]) (hmv_low j)
    refine ⟨Q, hQj.congr fun N => ?_⟩
    refine dsum_congr fun n _ => ?_
    rw [hmeal]
    show (repW K q).P.β j ^ n.1 * (1 / 2 : ℝ) ^ n.1 * mv j n ^ (-1 : ℝ)
      = (repW K q).P.β j ^ n.1 * (1 / 2 : ℝ) ^ n.1 * mv j n ^ (1 - (2 : ℝ))
    rw [show (1 : ℝ) - 2 = -1 by norm_num]
  have hsafe : Safe (repW K q) s q (fun _ => diffQ) z := by
    intro j n t
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hs0 n, zero_div]
      have := hy0_low (ich n t)
      linarith [this, hY, hK]
    · rw [hs1 n, mul_div_cancel_left₀ _ hq0.ne', ey 1 (ich n t)]
      have h1 : 29 * Y / 100 ≤ repLab 1 (ich n t)
          * (62 / 100 - repLam (ich n t) / 2) * Y := by
        calc 29 * Y / 100 = (29 / 61) * (61 / 100) * Y := by ring
          _ ≤ repLab 1 (ich n t) * (62 / 100 - repLam (ich n t) / 2) * Y :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hlab1_child n t) (hwg_low (ich n t)) (by norm_num)
                  (by linarith [hlab1_child n t])) hY.le
      linarith [h1, hdue_le n, hXle]
  have hsafeD : SafeD (repW K q) s q (fun _ => diffQ) z d := by
    intro j n
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · have hbef : bef (itree Bool) (fun i m => s i m / (fun _ => diffQ) m) 0 n = 0 := by
        unfold bef
        rcases (itree Bool).par n with _ | m
        · rfl
        · simp [hs0]
      rw [hd0 n, hbef, add_zero]
      have h1 : diffQ * due n ≤ X := by
        calc diffQ * due n ≤ 1 * due n :=
              mul_le_mul_of_nonneg_right hq1.le (hdue_pos n).le
          _ ≤ X := by simpa using hdue_le n
      have h2 := hy0_low n
      linarith [h1, h2, hXle, hY]
    · by_cases h0 : n.1 = 0
      · have hbef : bef (itree Bool) (fun i m => s i m / (fun _ => diffQ) m) 1 n = 0 := by
          unfold bef
          have hp : (itree Bool).par n = none := by
            obtain ⟨t, v⟩ := n
            cases t with
            | zero => rfl
            | succ t => simp at h0
          rw [hp]
        rw [hd1 n, hbef, add_zero]
        have h1 : diffQ * (-due n) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hq0.le (by linarith [hdue_pos n])
        linarith [h1, hy1_nonneg n]
      · obtain ⟨m, t, rfl⟩ := exists_ich (Nat.pos_of_ne_zero h0)
        have hbef : bef (itree Bool) (fun i m => s i m / (fun _ => diffQ) m) 1 (ich m t)
            = due m := by
          unfold bef
          rw [show (itree Bool).par (ich m t) = some m from ipar_ich m t]
          show s 1 m / diffQ = due m
          rw [hs1 m, mul_div_cancel_left₀ _ hq0.ne']
        rw [hd1 (ich m t), hbef]
        have hdue_child : due (ich m t) = X := rfl
        rw [hdue_child]
        have h1 : diffQ * (-X) + due m ≤ X := by
          have h2 := hdue_le m
          have h3 : diffQ * (-X) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hq0.le (by linarith [hXpos])
          linarith [h2, h3]
        have h2 : 29 * Y / 100 ≤ (repW K q).y q z 1 (ich m t) := by
          rw [ey]
          calc 29 * Y / 100 = (29 / 61) * (61 / 100) * Y := by ring
            _ ≤ repLab 1 (ich m t) * (62 / 100 - repLam (ich m t) / 2) * Y :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (hlab1_child m t) (hwg_low (ich m t)) (by norm_num)
                    (by linarith [hlab1_child m t])) hY.le
        linarith [h1, h2, hXle, hY]
  have hyD : ∀ j n, 0 ≤ yF (fun _ => diffQ) d ((repW K q).y q z) j n := by
    intro j n
    have h := hmeal j n
    unfold cN at h
    rw [hain_val] at h
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · simp only [ha0, Matrix.cons_val_zero] at h
      have h1 := hrK n
      have h2 := hmv_lender n
      have h3 := hlam_nonneg n
      have h4 : 0 ≤ repLam n * Y := mul_nonneg h3 hY.le
      linarith [h, h1, h2, hL_low, h4, hlam_le n, hY]
    · simp only [ha1, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_add,
        sub_zero] at h
      rw [h]
      exact (hmv_pos 1 n).le
  have hlim : ∀ j, Limits ((repW K q).house q) j (a j) := by
    intro j n
    refine ⟨?_, fun hκ => absurd hκ one_ne_zero⟩
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · simp only [ha0]; exact hK.le
    · simp only [ha1]; exact le_rfl
  have hloans : ∀ j, LoanPlan (repW K q) s (fun _ => diffQ) d j := by
    intro j n
    refine ⟨?_, fun hκ => absurd hκ one_ne_zero⟩
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · rw [hs0 n, hd0 n, neg_zero]
      exact mul_nonneg hq0.le (hdue_pos n).le
    · rw [hs1 n, hd1 n]
      ring_nf
      exact le_rfl
  have hworth : ∀ j n, (repW K q).kap n ≠ 0 →
      (worthX (repW K q) q (fun _ => diffQ) z a d j n ≤ diffQ
        ∧ diffQ * d j n = -s j n)
        ∨ worthX (repW K q) q (fun _ => diffQ) z a d j n = diffQ := by
    intro j n _
    rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> simp) with rfl | rfl
    · exact Or.inr (hworth_lender n)
    · refine Or.inl ⟨hworth_worker n, ?_⟩
      rw [hd1 n, hs1 n]
      ring
  -- votes: the split ballot moves incomes, and the lender blocks it
  have hxN : ∀ n, xN ((repW K q).full q) plain z a n 0 = 1
      ∧ xN ((repW K q).full q) plain z a n 1 = 0 := by
    intro n
    have hain0 : ain (frame ((repW K q).full q)
        fun j => crraUtility (((repW K q).full q).σ j)) 0 (a 0) n = K := by
      unfold ain
      rcases hpar : (frame ((repW K q).full q)
          fun j => crraUtility (((repW K q).full q).σ j)).tr.par n with _ | m
      · show (repW K q).x0 0 * K = K
        norm_num [repW]
      · exact ha0 m
    have hain1 : ain (frame ((repW K q).full q)
        fun j => crraUtility (((repW K q).full q).σ j)) 1 (a 1) n = 0 := by
      unfold ain
      rcases hpar : (frame ((repW K q).full q)
          fun j => crraUtility (((repW K q).full q).σ j)).tr.par n with _ | m
      · show (repW K q).x0 1 * K = 0
        norm_num [repW]
      · exact ha1 m
    unfold xN
    rw [hain0, hain1, eK n]
    exact ⟨div_self hK.ne', zero_div K⟩
  have hyNval : ∀ n, yN ((repW K q).full q) plain z n = Y := by
    intro n
    have hcap : cap ((repW K q).full q) z n = q := by
      unfold cap
      rcases ((repW K q).full q).tr.par n with _ | m
      · exact hcq
      · show z m 1 = q
        rw [hz_def]
        exact hcq
    unfold yN
    rw [eK n, hcap, hY_def]
    rfl
  have hlab0_high : ∀ n, repLab 0 n ≤ 3 / 4 := by
    intro n
    unfold repLab
    split_ifs <;> norm_num
  have hsplit_diff : ∀ n (τ : ℝ),
      ySplit ((repW K q).full q) plain z a n τ 1 n - (repW K q).y q z 1 n
        = (τ - 1 / 2) * (repLam n * Y) * repLab 1 n
      ∧ ySplit ((repW K q).full q) plain z a n τ 0 n - (repW K q).y q z 0 n
        = (τ - 1 / 2) * (repLam n * Y) * (repLab 0 n - 1) := by
    intro n τ
    have hz2 : z n 2 = 1 / 2 := rfl
    constructor
    · have h := ySplit_sub (W := repW K q) (c := q) (z := z) (a := a) 1 n τ
      have hlam_eq : ((repW K q).full q).lam n = repLam n := rfl
      have hlab_eq : ((repW K q).full q).lab 1 n = repLab 1 n := rfl
      rw [hyNval n, (hxN n).2, hz2, hlam_eq, hlab_eq] at h
      simpa using h
    · have h := ySplit_sub (W := repW K q) (c := q) (z := z) (a := a) 0 n τ
      have hlam_eq : ((repW K q).full q).lam n = repLam n := rfl
      have hlab_eq : ((repW K q).full q).lab 0 n = repLab 0 n := rfl
      rw [hyNval n, (hxN n).1, hz2, hlam_eq, hlab_eq] at h
      exact h
  have hblock : ∀ n (G : Finset (Fin 2)),
      VotingPower.Decisive
        (((repW K q).rl n).weights (xN ((repW K q).full q) plain z a n))
        ((repW K q).rl n).quota G → (0 : Fin 2) ∈ G := by
    intro n G hG
    by_contra h0
    have hdec : (1 / 2 : ℝ)
        * VotingPower.weight (xN ((repW K q).full q) plain z a n) Finset.univ
        < VotingPower.weight (xN ((repW K q).full q) plain z a n) G := hG
    have hGsum : ∑ i ∈ G, xN ((repW K q).full q) plain z a n i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      fin_cases i
      · exact absurd hi h0
      · exact (hxN n).2
    unfold VotingPower.weight at hdec
    rw [Fin.sum_univ_two, (hxN n).1, (hxN n).2, hGsum] at hdec
    norm_num at hdec
  have hsplit_weighted : ∀ n, ∀ τ ∈ Set.Icc ((repW K q).lo n) ((repW K q).hi n),
      ∀ ε > 0, ∀ᶠ N in atTop, dsum N (fun m =>
        muX (repW K q) q (fun _ => diffQ) z a d 0 m
          * (ySplit ((repW K q).full q) plain z a n τ 0 m
            - (repW K q).y q z 0 m)) ≤ ε := by
    intro n τ hτ ε hε
    have hτ' : (1 / 2 : ℝ) ≤ τ := hτ.1
    apply Filter.Eventually.of_forall
    intro N
    have hterm : ∀ m, muX (repW K q) q (fun _ => diffQ) z a d 0 m
        * (ySplit ((repW K q).full q) plain z a n τ 0 m
          - (repW K q).y q z 0 m) ≤ 0 := by
      intro m
      by_cases hm : m = n
      · rw [hm, (hsplit_diff n τ).2]
        refine mul_nonpos_of_nonneg_of_nonpos (hmu_pos 0 n).le ?_
        refine mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (by linarith) (mul_nonneg (hlam_nonneg n) hY.le)) ?_
        have h1 := hlab0_high n
        linarith
      · rw [ySplit_sub_of_ne hm]
        simp
    calc dsum N (fun m => muX (repW K q) q (fun _ => diffQ) z a d 0 m
            * (ySplit ((repW K q).full q) plain z a n τ 0 m
              - (repW K q).y q z 0 m)) ≤ 0 := by
          unfold dsum
          apply Finset.sum_nonpos
          intro t _
          apply Finset.sum_nonpos
          intro h _
          exact hterm ⟨t, h⟩
      _ ≤ ε := hε.le
  have hinv_weighted : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ∀ ε > 0, ∀ᶠ N in atTop, dsum N (fun m =>
        muX (repW K q) q (fun _ => diffQ) z a d 0 m
          * (yInv ((repW K q).full q) plain z a n θ 0 m
            - (repW K q).y q z 0 m)) ≤ ε := by
    intro n θ _ ε hε
    apply Filter.Eventually.of_forall
    intro N
    have hzero : dsum N (fun m => muX (repW K q) q (fun _ => diffQ) z a d 0 m
        * (yInv ((repW K q).full q) plain z a n θ 0 m
          - (repW K q).y q z 0 m)) = 0 := by
      rw [eiv a n θ]
      simp [dsum]
    rw [hzero]
    exact hε.le
  have hVote : VoteEqX (repW K q) s q (fun _ => diffQ) z a d := by
    refine trade_supports_moving_of_euler_varying hb ho (fun _ => hq0)
      hsafe hsafeD hlim hloans hpos hyD hr_nonneg heuler hterm hQ hworth
      (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n => ?_)
      hblock hsplit_weighted hinv_weighted
    · show K = ∑ j, a j n
      simp only [Fin.sum_univ_two, ha0, ha1, add_zero]
    · rw [Fin.sum_univ_two, hd0 n, hd1 n, add_neg_cancel]
    · rw [eco n]
      rfl
    · exact ⟨le_rfl, by show (1 / 2 : ℝ) ≤ 1; norm_num⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hr_vals : ∀ n, (repW K q).r q z (ich n true) = 25 / 24
      ∧ (repW K q).r q z (ich n false) = 2569 / 2475
      ∧ (repW K q).r q z (ich n true) ≠ (repW K q).r q z (ich n false) := by
    intro n
    have hgood : (repW K q).r q z (ich n true) = 25 / 24 := by
      rw [hr_child n true]
      simp
    have hbad : (repW K q).r q z (ich n false) = 2569 / 2475 := by
      rw [hr_child n false]
      simp only [Bool.false_eq_true, ite_false]
      rw [hYK]
      field_simp
      norm_num
    exact ⟨hgood, hbad, by rw [hgood, hbad]; norm_num⟩
  have hy_vals : ∀ n, (repW K q).y q z 1 (ich n true) = 31 * Y / 100
      ∧ (repW K q).y q z 1 (ich n false) = 29 * Y / 100 := by
    intro n
    constructor
    · rw [ey]
      have hlam : repLam (ich n true) = 0 := by
        unfold repLam
        rw [ite_eq_right (by show n.1 + 1 ≠ 0; omega), lastShock_ich]
        rfl
      have hlab : repLab 1 (ich n true) = 1 / 2 := by
        unfold repLab
        rw [ite_eq_right (by show n.1 + 1 ≠ 0; omega), lastShock_ich]
        rfl
      rw [hlam, hlab]
      ring
    · rw [ey]
      have hlam : repLam (ich n false) = 1 / 50 := by
        unfold repLam
        rw [ite_eq_right (by show n.1 + 1 ≠ 0; omega), lastShock_ich]
        rfl
      have hlab : repLab 1 (ich n false) = 29 / 61 := by
        unfold repLab
        rw [ite_eq_right (by show n.1 + 1 ≠ 0; omega), lastShock_ich]
        rfl
      rw [hlam, hlab]
      ring
  refine ⟨K, q, q, Y, X, z, a, d, s, hK, hY, hXpos, hX_def, hb, ho, hβ0, hβ1,
    hVote, fun n => ⟨?_, ?_⟩, hr_vals,
    fun n x hx => return_differ_NEGATIVE (hr_vals n).2.2 hx, hy_vals, hworth_lender,
    fun n => ⟨hworth_worker n, ?_⟩, fun n => ⟨rfl, rfl, rfl⟩, hsplit_diff,
    fun n τ hτ hlam => ?_⟩
  · exact hd1 n
  · exact hd0 n
  · rw [hd1 n, hs1 n]
    ring
  · refine split_below_NEGATIVE (W := repW K q) (c := q) (z := z) (a := a)
      (j := 0) (n := n) (τ := τ) hτ hlam ?_ ?_
    · rw [hyNval n]
      exact hY
    · rw [(hxN n).1]
      show repLab 0 n < 1
      have h1 := hlab0_high n
      linarith

end Repeated

/-! ## General existence: what is necessary, what is sufficient, what is open -/

section GeneralExistence

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable [Fintype S] {W : VInf S I κ J} {s : I → IHist S → ℝ} {c : ℝ}
  {q : IHist S → ℝ} {z : Plan (IHist S)} {a d : I → IHist S → ℝ}

/-- **Somebody owing means somebody else lending (PROVED).** Loans add up to
zero at the node (`AllocX.loans_clear`), so a negative loan is paid for by a
positive loan of another household at the same node. CANCELS, at that node:
no goods are created by the pair. -/
theorem exists_lender_of_owe (h : AllocX W s c q z a d) {j : I} {n : IHist S}
    (hj : d j n < 0) : ∃ i, i ≠ j ∧ 0 < d i n := by
  by_contra hcon
  push Not at hcon
  have herase : ∑ i ∈ Finset.univ.erase j, d i n ≤ 0 :=
    Finset.sum_nonpos fun i hi =>
      hcon i (Finset.ne_of_mem_erase hi)
  have hsum := Finset.add_sum_erase Finset.univ (fun i => d i n) (Finset.mem_univ j)
  rw [h.loans_clear n] at hsum
  linarith

/-- **Somebody lending means somebody else owing (PROVED).** The same
clearing sum, the other way round. -/
theorem exists_borrower_of_lend (h : AllocX W s c q z a d) {j : I} {n : IHist S}
    (hj : 0 < d j n) : ∃ i, i ≠ j ∧ d i n < 0 := by
  by_contra hcon
  push Not at hcon
  have herase : 0 ≤ ∑ i ∈ Finset.univ.erase j, d i n :=
    Finset.sum_nonneg fun i hi =>
      hcon i (Finset.ne_of_mem_erase hi)
  have hsum := Finset.add_sum_erase Finset.univ (fun i => d i n) (Finset.mem_univ j)
  rw [h.loans_clear n] at hsum
  linarith

/-- **Exact necessary conditions for somebody to owe (PROVED).** In any
allocation with fixed loans, at a node where `j` owes: another household
lends there, the borrower limit of `j` at that node is positive, financing
is open at that node, and what is due at the next date is at most the pay
of `j` at every shock. The due is PAID by that pay at each shock, by
safety (`AllocX.safe`) and the limit (`LoanPlan`); the goods lent and
borrowed at the node CANCEL by `exists_lender_of_owe`. These conditions
are necessary, not sufficient: finding a price and allocation meeting
them together with the worth, bracket, clearing and terminal conditions,
from primitives alone, remains OPEN. -/
theorem owe_necessary (h : AllocX W s c q z a d) {j : I} {n : IHist S}
    (hj : d j n < 0) :
    (∃ i, i ≠ j ∧ 0 < d i n) ∧ 0 < s j n ∧ W.kap n ≠ 0
      ∧ ∀ t, -d j n ≤ W.y c z j (ich n t) := by
  have hlim := (h.loans j n).1
  have hq := h.price n
  refine ⟨exists_lender_of_owe h hj, ?_, ?_, fun t => ?_⟩
  · have hprod : q n * d j n < 0 := mul_neg_of_pos_of_neg hq hj
    linarith
  · intro hk
    rw [(h.loans j n).2 hk] at hj
    exact lt_irrefl 0 hj
  · have hdue : -d j n ≤ s j n / q n := by
      rw [le_div_iff₀ hq]
      have hcomm : -d j n * q n = -(q n * d j n) := by ring
      rw [hcomm]
      linarith
    exact hdue.trans (h.safe j n t)

/-- **Exact necessary conditions for somebody to lend (PROVED).** Another
household owes at that node, with a positive borrower limit there, and
financing is open at that node. -/
theorem lend_necessary (h : AllocX W s c q z a d) {j : I} {n : IHist S}
    (hj : 0 < d j n) :
    (∃ i, i ≠ j ∧ d i n < 0 ∧ 0 < s i n) ∧ W.kap n ≠ 0 := by
  obtain ⟨i, hi, hid⟩ := exists_borrower_of_lend h hj
  exact ⟨⟨i, hi, hid, (owe_necessary h hid).2.1⟩,
    (owe_necessary h hid).2.2.1⟩

/-- **NEGATIVE: one household never owes or lends (PROVED).** Drop only
that there is another household to take the other side. With a single
household nobody trades at a fixed interest, however positive its safe
limit and however open financing is, since loans must add up to zero
(`exists_lender_of_owe`, `exists_borrower_of_lend`). So at least two
households is part of what general existence from primitives has to
supply, beside a positive safe limit
(`differing_patience_no_owe_NEGATIVE`). -/
theorem single_no_owe_NEGATIVE [Unique I] (h : AllocX W s c q z a d) :
    d = fun _ _ => 0 := by
  funext j n
  rcases lt_trichotomy (d j n) 0 with hlt | heq | hgt
  · obtain ⟨i, hi, -⟩ := exists_lender_of_owe h hlt
    exact absurd (Subsingleton.elim i j) hi
  · exact heq
  · obtain ⟨i, hi, -⟩ := exists_borrower_of_lend h hgt
    exact absurd (Subsingleton.elim i j) hi

/-- **NEGATIVE: financing shut everywhere, nobody owes (PROVED).** Drop
only that financing is open somewhere. If `W.kap n = 0` at every node, no
loan is made at any node (`LoanPlan`), however much patience differs and
however positive the limits are. An open node is part of what general
existence from primitives has to supply. -/
theorem shut_no_owe_NEGATIVE (hkap : ∀ n, W.kap n = 0)
    (h : AllocX W s c q z a d) : d = fun _ _ => 0 := by
  funext j n
  exact (h.loans j n).2 (hkap n)

/-- **Support data is sufficient for somebody to owe (PROVED).** The
hypotheses of `trade_supports_moving_of_inv_finite_blocker_set`, with one
loan negative, give a vote equilibrium with fixed loans in which that
household owes at that node. This is the sufficient side of the general
existence question, stated as an existence claim: the allocation, price,
blocking set and signs are still given, not found from primitives alone.
That search remains OPEN, and `owe_necessary` says any answer to it must
have another household lending, a positive limit, an open node, and the
due paid by pay at every shock. -/
theorem exists_owe_of_support [Nonempty S] [DecidableEq S] {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hq : ∀ n, 0 < q n) (hsafe : Safe W s c q z) (hsafeD : SafeD W s c q z d)
    (hlim : ∀ j, Limits (W.house c) j (a j)) (hloans : ∀ j, LoanPlan W s q d j)
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)
    (hyD : ∀ j n, 0 ≤ yF q d (W.y c z) j n)
    (hr0 : ∀ n, 0 ≤ W.r c z n)
    (heuler : ∀ j n (b : ℝ), 0 ≤ b →
      ((∑ t, muX W c q z a d j (ich n t) * W.r c z (ich n t)) - muX W c q z a d j n)
        * (b - a j n) ≤ 0)
    (hterm : ∀ j, Tendsto (fun N => dat N fun n => muX W c q z a d j n * a j n)
      atTop (𝓝 0))
    (hQ : ∀ j, ∃ Q, Tendsto (fun N => dsum N fun n => (W.house c).π j n
      * cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n ^ (1 - W.σ j))
      atTop (𝓝 Q))
    (hworth : ∀ j n, W.kap n ≠ 0 →
      (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
        ∨ worthX W c q z a d j n = q n)
    (hclear : ∀ n, z n 0 = ∑ j, a j n) (hloans_clear : ∀ n, ∑ j, d j n = 0)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (hsplit : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n))
    (hshare : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1)
    {B : Finset I}
    (hblock : ∀ n (G : Finset I),
      VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n))
        (W.rl n).quota G → ∃ j ∈ B, j ∈ G)
    (hsplit_weighted : ∀ j ∈ B, ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
      ∀ ε > 0, ∀ᶠ N in atTop, dsum N (fun m => muX W c q z a d j m
        * (ySplit (W.full c) plain z a n τ j m - W.y c z j m)) ≤ ε)
    (hinv_finite : ∀ j ∈ B, ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      invWeighted (W := W) (c := c) (q := q) (z := z) (a := a) (d := d)
        j n θ ≤ 0)
    {j0 : I} {n0 : IHist S} (howe : d j0 n0 < 0) :
    ∃ (q' : IHist S → ℝ) (z' : Plan (IHist S)) (a' d' : I → IHist S → ℝ),
      VoteEqX W s c q' z' a' d' ∧ d' j0 n0 < 0 :=
  ⟨q, z, a, d,
    trade_supports_moving_of_inv_finite_blocker_set hb ho hq hsafe hsafeD hlim
      hloans hpos hyD hr0 heuler hterm hQ hworth hclear hloans_clear hbuild
      hsplit hshare hblock hsplit_weighted hinv_finite,
    howe⟩

/-- **The necessary conditions are sharp (PROVED).** In the repeated-shocks
witness patience differs, the worker owes at every node, and every
necessary condition of `owe_necessary` holds there at every node: the
lender lends, the worker limit is positive, financing is open, and the
due is at most the worker pay after either shock. So none of those
conditions can be strengthened away in general; what remains OPEN is
finding such an allocation from primitives alone, outside tuned
economies. -/
theorem necessary_conditions_sharp_witness :
    ∃ (K q c : ℝ) (z : Plan (IHist Bool)) (a d s : Fin 2 → IHist Bool → ℝ),
      VoteEqX (repW K q) s c (fun _ => diffQ) z a d
        ∧ (repW K q).P.β 0 ≠ (repW K q).P.β 1
        ∧ ∀ n, d 1 n < 0 ∧ (∃ i, i ≠ 1 ∧ 0 < d i n) ∧ 0 < s 1 n
          ∧ (repW K q).kap n ≠ 0
          ∧ ∀ t, -d 1 n ≤ (repW K q).y c z 1 (ich n t) := by
  obtain ⟨K, q, c, _Y, _X, z, a, d, s, -, -, hX, -, -, -, hβ0, hβ1, hVote, hd,
    -, -, -, -, -, -, -, -⟩ := fixed_repeated_shocks_witness
  refine ⟨K, q, c, z, a, d, s, hVote, ?_, fun n => ?_⟩
  · rw [hβ0, hβ1]
    norm_num [diffQ]
  · have hlt : d 1 n < 0 := by
      rw [(hd n).1]
      linarith
    exact ⟨hlt, owe_necessary hVote.toAllocX hlt⟩

/-- **Under support, the price is the lender worth and at least the
borrower worth (PROVED).** At a node where financing is open, limits are
nonnegative, and the worth condition of `trade_supports_alloc` holds for
every household: a household that lends values a safe unit at exactly
the price, since lending puts it off its borrower limit, and a household
that owes values it at no more than the price. So worths are dispersed
the right way round, lender at least borrower, with the price between
them. This is a property of support data, not of every allocation: the
worth condition is given here, and deriving it from best plans in
general, or finding data meeting it from primitives alone, remains
OPEN. -/
theorem worth_dispersion_of_support {n : IHist S} (hq : 0 < q n)
    (hs : ∀ j, 0 ≤ s j n)
    (hworth : ∀ j, (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
      ∨ worthX W c q z a d j n = q n)
    {i j : I} (hi : 0 < d i n) (_hj : d j n < 0) :
    worthX W c q z a d i n = q n ∧ worthX W c q z a d j n ≤ q n
      ∧ worthX W c q z a d j n ≤ worthX W c q z a d i n := by
  have hlend : worthX W c q z a d i n = q n := by
    rcases hworth i with ⟨-, hlim⟩ | heq
    · have hprod : 0 < q n * d i n := mul_pos hq hi
      rw [hlim] at hprod
      have := hs i
      linarith
    · exact heq
  have hborrow : worthX W c q z a d j n ≤ q n := by
    rcases hworth j with ⟨hle, -⟩ | heq
    · exact hle
    · exact heq.le
  exact ⟨hlend, hborrow, by rw [hlend]; exact hborrow⟩

/-- **Off the borrower limit, worth is the price (PROVED).** Under the
worth condition at a household, if it is not at its borrower limit then
a safe unit is worth exactly the price to it, whether it lends, owes or
does neither. The only household that can value a safe unit below the
price under support is a borrower at its limit. -/
theorem worth_eq_of_not_at_limit {j : I} {n : IHist S}
    (hworth : (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
      ∨ worthX W c q z a d j n = q n)
    (hlim : q n * d j n ≠ -s j n) : worthX W c q z a d j n = q n := by
  rcases hworth with ⟨-, hlim'⟩ | heq
  · exact absurd hlim' hlim
  · exact heq

/-- **NEGATIVE: a negative limit breaks the lender worth conclusion
(PROVED).** Drop only that limits are nonnegative in
`worth_dispersion_of_support`. Numbers with a positive price, a positive
loan, the at-limit half of the worth condition, and worth below the
price then exist: the at-limit case no longer rules out lending. So the
nonnegative limit is doing real work in that theorem. This is the
arithmetic boundary of the implication, not an economy. -/
theorem worth_lender_drop_nonneg_NEGATIVE :
    ∃ (q s worth d : ℝ), 0 < q ∧ 0 < d ∧ s < 0
      ∧ (worth ≤ q ∧ q * d = -s) ∧ worth ≠ q :=
  ⟨1, -1, 0, 1, by norm_num⟩

/-- **The worth dispersion is sharp (PROVED).** In the repeated-shocks
witness patience differs, the lender lends and values a safe unit at
exactly the price at every node, and the worker owes at its limit and
values it at no more than the price at every node. So the lender half
of `worth_dispersion_of_support` cannot be weakened to an inequality
that never binds, and the borrower half is met at the limit in a real
economy of this file. Finding such dispersion from primitives alone,
outside tuned economies, remains OPEN. -/
theorem worth_dispersion_sharp_witness :
    ∃ (K q c : ℝ) (z : Plan (IHist Bool)) (a d s : Fin 2 → IHist Bool → ℝ),
      VoteEqX (repW K q) s c (fun _ => diffQ) z a d
        ∧ (repW K q).P.β 0 ≠ (repW K q).P.β 1
        ∧ ∀ n, 0 < d 0 n ∧ d 1 n < 0
          ∧ worthX (repW K q) c (fun _ => diffQ) z a d 0 n = diffQ
          ∧ worthX (repW K q) c (fun _ => diffQ) z a d 1 n ≤ diffQ
          ∧ diffQ * d 1 n = -s 1 n := by
  obtain ⟨K, q, c, _Y, _X, z, a, d, s, -, -, hX, -, -, -, hβ0, hβ1, hVote, hd,
    -, -, -, hw0, hw1, -, -, -⟩ := fixed_repeated_shocks_witness
  refine ⟨K, q, c, z, a, d, s, hVote, ?_, fun n => ?_⟩
  · rw [hβ0, hβ1]
    norm_num [diffQ]
  · refine ⟨?_, ?_, hw0 n, (hw1 n).1, (hw1 n).2⟩
    · rw [(hd n).2]; exact hX
    · rw [(hd n).1]; linarith

open Classical in
/-- **One household lends a little more, or owes a little more, at one node.**
`loanPerturb d j n δ t` is the loan plan `d` with the loan of `j` at `n`
moved by `δ * t`, and no other loan moved. At the node the household pays
`q n * (δ * t)` more goods now; at each child node it receives `δ * t` more
goods, whichever shock comes. That is the safe unit of `worthX`, bought or
sold in a small amount. The goods are PAID at the node and received at the
child that occurs; no goods are created by the perturbation, which is a
rival plan of one household at the given price, not a new allocation. -/
noncomputable def loanPerturb (d : I → IHist S → ℝ) (j : I) (n : IHist S)
    (δ t : ℝ) : I → IHist S → ℝ :=
  fun i m => if i = j ∧ m = n then d j n + δ * t else d i m

/-- **A best plan does not gain from a small move in its loan (PROVED).**
In any allocation with fixed loans, if the loan of `j` at `n` can be moved
by `δ * t` for every small positive `t`, staying inside the borrower limit
and the financing rule, then `δ * (worthX - q n) ≤ 0`: moving the loan in
that direction does not pay at the margin. The proof is the slope at zero
of the finite sum that the move changes, the meal at `n` and the meals at
its children and nowhere else, against `AllocX.best` applied to the moved
plan with the same claims plan. This derives the worth condition of the
support theorems from best plans; it was given there. Finding an
allocation meeting it together with the bracket, clearing and blocker
conditions, from primitives alone, remains OPEN. -/
theorem worth_slope_nonpos_of_best {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {j : I} {n : IHist S} {δ B : ℝ} (hB : 0 < B)
    (hloan : ∀ t, 0 < t → t < B → LoanPlan W s q (loanPerturb d j n δ t) j) :
    δ * (worthX W c q z a d j n - q n) ≤ 0 := by
  classical
  have hπpos : ∀ m, 0 < (W.house c).π j m := fun m =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (ho.pr_pos m)
  have hmu : ∀ m, 0 < muX W c q z a d j m := fun m =>
    mul_pos (hπpos m) (Real.rpow_pos_of_pos (h.pos j m) _)
  have hparn : ipar n ≠ some n := fun e => by
    have hrank := (itree S).rank_par n n e
    omega
  have hich_ne : ∀ t : S, ich n t ≠ n := fun t e => by
    have h1 := congrArg Sigma.fst e
    simp [ich] at h1
  -- what the move does to the meals of `j`: at `n`, at its children, nowhere else
  have hmeal : ∀ t m,
      cN (W.house c) (W.r c z) (yF q (loanPerturb d j n δ t) (W.y c z)) j (a j) m
        = cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m
          + (if m = n then -q n * (δ * t)
             else if ipar m = some n then δ * t else 0) := by
    intro t m
    have he : loanPerturb d j n δ t j m
        = d j m + (if m = n then δ * t else 0) := by
      by_cases hm : m = n <;> simp [loanPerturb, hm]
    have hbef : bef (itree S) (loanPerturb d j n δ t) j m
        = bef (itree S) d j m + (if ipar m = some n then δ * t else 0) := by
      unfold bef
      rcases hp : (itree S).par m with _ | p
      · simp [show ipar m = none from hp]
      · by_cases hpn : p = n
        · rw [hpn] at hp
          rw [hpn]
          simp [loanPerturb, show ipar m = some n from hp]
        · have hpar : ipar m ≠ some n := fun e =>
            hpn (Option.some.inj (hp.symm.trans e))
          simp [loanPerturb, hpn, hpar]
    unfold cN yF
    rw [he, hbef]
    by_cases hm : m = n
    · rw [hm]
      simp [hparn]
      ring
    · by_cases hpar : ipar m = some n <;> simp [hm, hpar]; ring
  have hmeal_node : ∀ t,
      cN (W.house c) (W.r c z) (yF q (loanPerturb d j n δ t) (W.y c z)) j (a j) n
        = cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n - q n * (δ * t) :=
    fun t => by rw [hmeal t n]; simp [sub_eq_add_neg]
  have hmeal_child : ∀ t (u : S),
      cN (W.house c) (W.r c z) (yF q (loanPerturb d j n δ t) (W.y c z)) j (a j)
          (ich n u)
        = cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u) + δ * t :=
    fun t u => by rw [hmeal t (ich n u)]; simp [hich_ne u, ipar_ich]
  -- the meals stay positive for a small move
  have htend_node : Tendsto
      (fun t : ℝ => cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
        - q n * (δ * t)) (𝓝 0)
      (𝓝 (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)) := by
    have htend : Tendsto
        (fun t : ℝ => cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
          - q n * (δ * t)) (𝓝 0)
        (𝓝 (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
          - q n * (δ * 0))) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_id.const_mul δ))
    simpa using htend
  have htend_child : ∀ u : S, Tendsto
      (fun t : ℝ => cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u)
        + δ * t) (𝓝 0)
      (𝓝 (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u))) := by
    intro u
    have htend : Tendsto
        (fun t : ℝ => cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u)
          + δ * t) (𝓝 0)
        (𝓝 (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u)
          + δ * 0)) :=
      tendsto_const_nhds.add (tendsto_id.const_mul δ)
    simpa using htend
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ m,
      0 < cN (W.house c) (W.r c z) (yF q (loanPerturb d j n δ t) (W.y c z))
        j (a j) m := by
    have hnode_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
          - q n * (δ * t) :=
      (htend_node.eventually (Ioi_mem_nhds (h.pos j n))).filter_mono
        nhdsWithin_le_nhds
    have hchild_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u : S,
        0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u)
          + δ * t :=
      eventually_all.mpr fun u =>
        ((htend_child u).eventually (Ioi_mem_nhds (h.pos j (ich n u)))).filter_mono
          nhdsWithin_le_nhds
    filter_upwards [hnode_ev, hchild_ev] with t ht htc m
    by_cases hm : m = n
    · rw [hm, hmeal_node t]
      exact ht
    · by_cases hpar : ipar m = some n
      · obtain ⟨u, rfl⟩ := ich_of_par hpar
        rw [hmeal_child t u]
        exact htc u
      · rw [hmeal t m]
        simp [hm, hpar]
        exact h.pos j m
  -- the finite sum the move changes
  set G : ℝ → ℝ := fun t =>
    (W.house c).π j n * crraUtility (W.σ j)
        (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n - q n * (δ * t))
      + ∑ u, (W.house c).π j (ich n u) * crraUtility (W.σ j)
          (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u) + δ * t)
    with hG_def
  have hGle : ∀ᶠ t in 𝓝[>] (0 : ℝ), G t ≤ G 0 := by
    filter_upwards [Ioo_mem_nhdsGT hB, hpos_ev] with t ht htpos
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hbestN, hN⟩ :=
      ((h.best j (a j) (loanPerturb d j n δ t) (h.limits j)
        (hloan t ht.1 ht.2) htpos ε hε).and
        (eventually_ge_atTop (n.1 + 2))).exists
    rw [val_eq_dsum j htpos, val_eq_dsum j (h.pos j)] at hbestN
    have hdiff :
        dsum N (fun m => (W.house c).π j m * crraUtility (W.σ j)
            (cN (W.house c) (W.r c z)
              (yF q (loanPerturb d j n δ t) (W.y c z)) j (a j) m))
          - dsum N (fun m => (W.house c).π j m * crraUtility (W.σ j)
              (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m))
          = G t - G 0 := by
      rw [← dsum_sub, dsum_two (by omega : n.1 + 1 < N) _
        (fun m hm hpar => by rw [hmeal t m]; simp [hm, hpar])]
      rw [hmeal_node t]
      simp only [hG_def, hmeal_child t, sum_sub_distrib, mul_zero, sub_zero,
        add_zero]
      ring
    linarith
  -- its slope at zero is the worth gap, weighed
  have hσ : W.σ j ≠ 1 := (hb.σ_gt_one j).ne'
  have hnode_der : HasDerivAt
      (fun t : ℝ => (W.house c).π j n * crraUtility (W.σ j)
        (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n - q n * (δ * t)))
      ((W.house c).π j n
        * ((cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n) ^ (-W.σ j)
          * (-(q n * δ)))) 0 := by
    have g1 : HasDerivAt
        (fun t : ℝ => cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
          - q n * (δ * t)) (-(q n * δ)) 0 := by
      have g0 := (((hasDerivAt_id (0 : ℝ)).const_mul δ).const_mul
        (q n)).const_sub
        (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)
      exact g0.congr_deriv (by ring)
    have g2 := (HasDerivAt.comp (0 : ℝ)
      (by simpa using crra_deriv hσ (h.pos j n)) g1).const_mul
      ((W.house c).π j n)
    exact g2.congr_deriv (by ring)
  have hchild_der : ∀ u : S, HasDerivAt
      (fun t : ℝ => (W.house c).π j (ich n u) * crraUtility (W.σ j)
        (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u) + δ * t))
      ((W.house c).π j (ich n u)
        * ((cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u))
            ^ (-W.σ j) * δ)) 0 := by
    intro u
    have g1 : HasDerivAt
        (fun t : ℝ => cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j)
          (ich n u) + δ * t) δ 0 := by
      have g0 := ((hasDerivAt_id (0 : ℝ)).const_mul δ).const_add
        (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u))
      exact g0.congr_deriv (by ring)
    have g2 := (HasDerivAt.comp (0 : ℝ)
      (by simpa using crra_deriv hσ (h.pos j (ich n u))) g1).const_mul
      ((W.house c).π j (ich n u))
    exact g2.congr_deriv (by ring)
  have hGder : HasDerivAt G
      (δ * ((∑ u, muX W c q z a d j (ich n u)) - q n * muX W c q z a d j n)) 0 := by
    refine (hnode_der.add
      (HasDerivAt.fun_sum fun u _ => hchild_der u)).congr_deriv ?_
    have hsum_eq :
        (∑ u, (W.house c).π j (ich n u)
          * ((cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u))
              ^ (-W.σ j) * δ))
          = δ * ∑ u, muX W c q z a d j (ich n u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold muX
      ring
    rw [hsum_eq]
    unfold muX
    ring
  have hslope := slope_nonpos hGder hGle
  have hsum_mu : (∑ u, muX W c q z a d j (ich n u))
      = worthX W c q z a d j n * muX W c q z a d j n := by
    unfold worthX
    rw [div_mul_cancel₀ _ (hmu n).ne']
  rw [hsum_mu] at hslope
  have hid : δ * (worthX W c q z a d j n * muX W c q z a d j n
        - q n * muX W c q z a d j n)
      = muX W c q z a d j n * (δ * (worthX W c q z a d j n - q n)) := by ring
  rw [hid] at hslope
  by_contra hcon
  push Not at hcon
  exact not_lt.mpr hslope (mul_pos (hmu n) hcon)

/-- **At an open node a safe unit is worth no more than the price (PROVED).**
Lending a little more, or owing a little less, is always inside the
borrower limit, so `worth_slope_nonpos_of_best` with `δ = 1` applies to
every household in any allocation with fixed loans, borrower at its limit
included. The worth condition of the support theorems is therefore
necessary, not an extra assumption on an allocation. -/
theorem worth_le_of_best {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {j : I} {n : IHist S} (hkap : W.kap n ≠ 0) :
    worthX W c q z a d j n ≤ q n := by
  have hloan : ∀ t, 0 < t → t < 1 →
      LoanPlan W s q (loanPerturb d j n 1 t) j := by
    intro t ht _ m
    refine ⟨?_, fun hk => ?_⟩
    · by_cases hm : m = n
      · rw [hm]
        have hlim := (h.loans j n).1
        have hqt : 0 ≤ q n * t := mul_nonneg (h.price n).le ht.le
        rw [show loanPerturb d j n 1 t j n = d j n + 1 * t from by
          simp [loanPerturb], mul_add]
        simp
        linarith
      · simp only [loanPerturb]
        rw [ite_eq_right (fun hcon => hm hcon.2)]
        exact (h.loans j m).1
    · by_cases hm : m = n
      · rw [hm] at hk
        exact absurd hk hkap
      · simp only [loanPerturb]
        rw [ite_eq_right (fun hcon => hm hcon.2)]
        exact (h.loans j m).2 hk
  have hslope := worth_slope_nonpos_of_best hb ho h (δ := 1) (B := 1)
    one_pos hloan
  simpa using hslope

/-- **Off its borrower limit a safe unit is worth exactly the price
(PROVED).** Owing a little more is also inside the limit when the household
is not at it, so the slope the other way, `δ = -1`, gives the reverse
inequality to `worth_le_of_best`. A lender with a nonnegative limit is off
its limit, and so is a borrower who owes less than it may. The only
household that can value a safe unit below the price in an allocation is a
borrower at its limit. -/
theorem worth_eq_of_best_of_not_at_limit {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {j : I} {n : IHist S} (hkap : W.kap n ≠ 0)
    (hlim : -s j n < q n * d j n) :
    worthX W c q z a d j n = q n := by
  have hB : 0 < (q n * d j n + s j n) / q n :=
    div_pos (by linarith) (h.price n)
  have hloan : ∀ t, 0 < t → t < (q n * d j n + s j n) / q n →
      LoanPlan W s q (loanPerturb d j n (-1) t) j := by
    intro t ht htB m
    refine ⟨?_, fun hk => ?_⟩
    · by_cases hm : m = n
      · rw [hm]
        have hqt : q n * t < q n * d j n + s j n := by
          rw [lt_div_iff₀ (h.price n)] at htB
          linarith
        rw [show loanPerturb d j n (-1) t j n = d j n + -1 * t from by
          simp [loanPerturb], mul_add]
        simp
        linarith
      · simp only [loanPerturb]
        rw [ite_eq_right (fun hcon => hm hcon.2)]
        exact (h.loans j m).1
    · by_cases hm : m = n
      · rw [hm] at hk
        exact absurd hk hkap
      · simp only [loanPerturb]
        rw [ite_eq_right (fun hcon => hm hcon.2)]
        exact (h.loans j m).2 hk
  have hslope := worth_slope_nonpos_of_best hb ho h (δ := -1)
    (B := (q n * d j n + s j n) / q n) hB hloan
  have hle := worth_le_of_best hb ho h hkap (j := j) (n := n)
  simp at hslope
  linarith

/-- **The worth condition of support is necessary (PROVED).** At an open
node, in any allocation with fixed loans, every household either values a
safe unit at exactly the price, or is at its borrower limit and values it
at no more than the price. That is exactly the `hworth` hypothesis of
`trade_supports_alloc` and of `exists_owe_of_support`, now derived from
`AllocX.best` instead of given. The sufficient side and the necessary side
therefore agree on the worth condition. What remains OPEN is finding, from
primitives alone, an allocation and price meeting it together with the
claims bracket, safety, clearing, terminal and blocker conditions. -/
theorem worth_condition_of_best {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {j : I} {n : IHist S} (hkap : W.kap n ≠ 0) :
    (worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
      ∨ worthX W c q z a d j n = q n := by
  by_cases hlim : q n * d j n = -s j n
  · exact Or.inl ⟨worth_le_of_best hb ho h hkap, hlim⟩
  · refine Or.inr (worth_eq_of_best_of_not_at_limit hb ho h hkap ?_)
    have hge := (h.loans j n).1
    rcases eq_or_lt_of_le hge with heq | hlt
    · exact absurd heq.symm hlim
    · exact hlt

/-- **Worths are dispersed in any allocation, not only under support
(PROVED).** At an open node where a household with a nonnegative limit
lends and another owes, the lender values a safe unit at exactly the price
and the borrower at no more, so the price lies between borrower and lender
worths. This is `worth_dispersion_of_support` with its given worth
condition replaced by `worth_condition_of_best`, derived from best plans.
Finding such an allocation from primitives alone remains OPEN. -/
theorem worth_dispersion_of_alloc {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {n : IHist S} (hkap : W.kap n ≠ 0)
    {i j : I} (hi : 0 < d i n) (_hj : d j n < 0) (hsi : 0 ≤ s i n) :
    worthX W c q z a d i n = q n ∧ worthX W c q z a d j n ≤ q n
      ∧ worthX W c q z a d j n ≤ worthX W c q z a d i n := by
  have hlend : worthX W c q z a d i n = q n :=
    worth_eq_of_best_of_not_at_limit hb ho h hkap (by
      have hprod : 0 < q n * d i n := mul_pos (h.price n) hi
      linarith)
  have hborrow : worthX W c q z a d j n ≤ q n :=
    worth_le_of_best hb ho h hkap
  exact ⟨hlend, hborrow, by rw [hlend]; exact hborrow⟩

/-- **Where somebody lends, the price is the most anybody values a safe
unit (PROVED).** At an open node, every household values a safe unit at no
more than the price (`worth_le_of_best`), and a lender with a nonnegative
limit values it at exactly the price, so the price is the maximum worth
over all households. The price is therefore read off the allocation where
trade occurs; it is not a free number there. Where nobody lends, every
household may be at its limit and the price need not be that maximum.
Finding the allocation, and with it that maximum, from primitives alone
remains OPEN. -/
theorem price_eq_sup_worth_of_lend [Nonempty I] {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {n : IHist S} (hkap : W.kap n ≠ 0)
    {i : I} (hi : 0 < d i n) (hsi : 0 ≤ s i n) :
    q n = Finset.univ.sup' Finset.univ_nonempty
      (fun j => worthX W c q z a d j n) := by
  have hlend : worthX W c q z a d i n = q n :=
    worth_eq_of_best_of_not_at_limit hb ho h hkap (by
      have hprod : 0 < q n * d i n := mul_pos (h.price n) hi
      linarith)
  refine le_antisymm ?_ ?_
  · have hle := Finset.le_sup' (fun j => worthX W c q z a d j n)
      (Finset.mem_univ i)
    rw [hlend] at hle
    exact hle
  · exact (Finset.sup'_le_iff Finset.univ_nonempty
      (fun j => worthX W c q z a d j n)).2
      (fun j _ => worth_le_of_best hb ho h hkap)

/-- **Exact necessary conditions for somebody to owe, with worths (PROVED).**
`owe_necessary` together with `worth_dispersion_of_alloc`: where `j` owes,
another household lends there and values a safe unit at exactly the price
when its limit is nonnegative, `j` values it at no more than the price,
the limit of `j` there is positive, financing is open there, and what is
due is at most the pay of `j` at every shock. The goods lent and borrowed
CANCEL at the node and the due is PAID by that pay, as in `owe_necessary`.
These conditions are necessary, not sufficient: an allocation meeting them
together with the bracket, clearing and blocker conditions, found from
primitives alone, remains OPEN. -/
theorem owe_worth_necessary {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {j : I} {n : IHist S} (hj : d j n < 0)
    (hs : ∀ i, 0 ≤ s i n) :
    (∃ i, i ≠ j ∧ 0 < d i n ∧ worthX W c q z a d i n = q n)
      ∧ worthX W c q z a d j n ≤ q n ∧ 0 < s j n ∧ W.kap n ≠ 0
      ∧ ∀ t, -d j n ≤ W.y c z j (ich n t) := by
  obtain ⟨⟨i, hi, hid⟩, hsj, hkap, hdue⟩ := owe_necessary h hj
  obtain ⟨hlend, hborrow, -⟩ :=
    worth_dispersion_of_alloc hb ho h hkap hid hj (hs i)
  exact ⟨⟨i, hi, hid, hlend⟩, hborrow, hsj, hkap, hdue⟩

/-- **NEGATIVE: at the borrower limit, worth need not be the price
(PROVED).** Drop only that the household is off its borrower limit in
`worth_eq_of_best_of_not_at_limit`. Numbers with a positive price, a
positive limit, a loan at the limit and worth strictly below the price
then exist, and they meet the worth condition of
`worth_condition_of_best` through its at-limit half. So that half cannot
be strengthened to equality in general. This is the arithmetic boundary
of the implication, not an economy; the repeated-shocks witness meets the
at-limit half at every node (`worth_dispersion_sharp_witness`). -/
theorem worth_eq_drop_not_at_limit_NEGATIVE :
    ∃ (q s worth d : ℝ), 0 < q ∧ 0 < s ∧ d < 0
      ∧ (worth ≤ q ∧ q * d = -s) ∧ worth < q :=
  ⟨1, 1, 0, -1, by norm_num⟩

/-- **The price is the maximum worth in the repeated-shocks witness
(PROVED).** Patience differs, the lender lends and the worker owes at
every node, and at every node the fixed price is the maximum over the two
households of what a safe unit is worth to them, by
`worth_le_of_best` for both households and the lender worth in the
witness. So `price_eq_sup_worth_of_lend` is not vacuous, and its
conclusion is met where the return differs by shock at every date.
Finding such an allocation from primitives alone, outside tuned
economies, remains OPEN. -/
theorem price_eq_sup_worth_sharp_witness :
    ∃ (K q c : ℝ) (z : Plan (IHist Bool)) (a d s : Fin 2 → IHist Bool → ℝ),
      VoteEqX (repW K q) s c (fun _ => diffQ) z a d
        ∧ (repW K q).P.β 0 ≠ (repW K q).P.β 1
        ∧ ∀ n, 0 < d 0 n ∧ d 1 n < 0
          ∧ diffQ = Finset.univ.sup' Finset.univ_nonempty
              (fun j => worthX (repW K q) c (fun _ => diffQ) z a d j n) := by
  obtain ⟨K, q, c, _Y, _X, z, a, d, s, -, -, hX, -, hb, ho, hβ0, hβ1, hVote,
    hd, -, -, -, hw0, -, -, -, -⟩ := fixed_repeated_shocks_witness
  refine ⟨K, q, c, z, a, d, s, hVote, ?_, fun n => ?_⟩
  · rw [hβ0, hβ1]
    norm_num [diffQ]
  · have hd0 : 0 < d 0 n := by
      rw [(hd n).2]
      exact hX
    have hd1 : d 1 n < 0 := by
      rw [(hd n).1]
      linarith
    have hkap : (repW K q).kap n ≠ 0 :=
      (owe_necessary hVote.toAllocX hd1).2.2.1
    refine ⟨hd0, hd1, le_antisymm ?_ ?_⟩
    · have hle := Finset.le_sup'
        (fun j => worthX (repW K q) c (fun _ => diffQ) z a d j n)
        (Finset.mem_univ 0)
      rw [hw0 n] at hle
      exact hle
    · exact (Finset.sup'_le_iff Finset.univ_nonempty
        (fun j => worthX (repW K q) c (fun _ => diffQ) z a d j n)).2
        (fun j _ => worth_le_of_best hb ho hVote.toAllocX hkap)

/-- The Euler bracket of the claims plan in force, at the meals eaten with
the loans in force: what a unit of claims carried out of `n` brings back,
weighed at marginal utility at each child node at that child's return,
less what it costs at `n`. This is the bracket of
`claims_best_of_euler_varying` at the income after the loans in force,
where `muY` is `muX` (`muY_yF`). -/
noncomputable def bracketX (W : VInf S I κ J) (c : ℝ) (q : IHist S → ℝ)
    (z : Plan (IHist S)) (a d : I → IHist S → ℝ) (j : I) (n : IHist S) : ℝ :=
  (∑ t, muX W c q z a d j (ich n t) * W.r c z (ich n t))
    - muX W c q z a d j n

open Classical in
/-- **One household carries a little more, or a little less, in claims at
one node.** `claimsPerturb b n δ t` is the claims plan `b` with the claims
carried out of `n` moved by `δ * t`, and no other claims moved. At `n` the
household pays `δ * t` more goods now; at each child node it receives
`W.r c z (ich n t) * (δ * t)` more goods, at that child's return. The goods
are PAID at `n` and received at the child that occurs; no goods are created
by the perturbation, which is a rival plan of one household, not a new
allocation. A child receipt with no payment at `n` is NOWHERE in this
file. -/
noncomputable def claimsPerturb (b : IHist S → ℝ) (n : IHist S)
    (δ t : ℝ) : IHist S → ℝ :=
  fun m => if m = n then b n + δ * t else b m

open Classical in
omit [Fintype S] s q d in
/-- Claims brought in move only at the children of `n`, by the move at
`n`. -/
theorem ain_claimsPerturb (j : I) (n m : IHist S) (δ t : ℝ) :
    ain (W.house c) j (claimsPerturb (a j) n δ t) m
      = ain (W.house c) j (a j) m
        + (if ipar m = some n then δ * t else 0) := by
  classical
  unfold ain
  rw [show (W.house c).tr.par m = (itree S).par m from rfl]
  rcases hp : (itree S).par m with _ | p
  · rw [show ipar m = none from hp]
    simp
  · by_cases hpn : p = n
    · subst hpn
      rw [show ipar m = some p from hp]
      simp [claimsPerturb]
    · have hpar : ipar m ≠ some n := fun e =>
        hpn (Option.some.inj (hp.symm.trans e))
      rw [ite_eq_right hpar]
      simp [claimsPerturb, hpn]

/-- **A best plan does not gain from a small move in its claims
(PROVED).** In any allocation with fixed loans, if the claims `j` carries
out of `n` can be moved by `δ * t` for every small positive `t`, staying
inside the limits on a claims plan, then `δ * bracketX ≤ 0`: moving the
claims in that direction does not pay at the margin. The proof is the
slope at zero of the finite sum that the move changes, the meal at `n`
and the meals at its children and nowhere else, against `AllocX.best`
applied to the moved claims plan with the loans in force. This derives
the bracket condition of the support theorems from best plans; it was
given there. Finding an allocation meeting it together with the worth,
clearing, terminal and blocker conditions, from primitives alone,
remains OPEN. -/
theorem bracket_slope_nonpos_of_best {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (_ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {j : I} {n : IHist S} {δ : ℝ}
    (hlim : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Limits (W.house c) j (claimsPerturb (a j) n δ t)) :
    δ * bracketX W c q z a d j n ≤ 0 := by
  classical
  have hparn : ipar n ≠ some n := fun e => by
    have hrank := (itree S).rank_par n n e
    omega
  have hich_ne : ∀ t : S, ich n t ≠ n := fun t e => by
    have h1 := congrArg Sigma.fst e
    simp [ich] at h1
  -- what the move does to the meals of `j`: at `n`, at its children, nowhere else
  have hmeal : ∀ t m,
      cN (W.house c) (W.r c z) (yF q d (W.y c z)) j
          (claimsPerturb (a j) n δ t) m
        = cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m
          + (if m = n then -(δ * t)
             else if ipar m = some n then W.r c z m * (δ * t) else 0) := by
    intro t m
    have he : claimsPerturb (a j) n δ t m
        = a j m + (if m = n then δ * t else 0) := by
      by_cases hm : m = n <;> simp [claimsPerturb, hm]
    unfold cN
    rw [he, ain_claimsPerturb]
    by_cases hm : m = n
    · rw [hm]
      simp [hparn]
      ring
    · by_cases hpar : ipar m = some n <;> simp [hm, hpar]; ring
  have hmeal_node : ∀ t,
      cN (W.house c) (W.r c z) (yF q d (W.y c z)) j
          (claimsPerturb (a j) n δ t) n
        = cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n - δ * t :=
    fun t => by rw [hmeal t n]; simp [sub_eq_add_neg]
  have hmeal_child : ∀ t (u : S),
      cN (W.house c) (W.r c z) (yF q d (W.y c z)) j
          (claimsPerturb (a j) n δ t) (ich n u)
        = cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u)
          + W.r c z (ich n u) * (δ * t) :=
    fun t u => by rw [hmeal t (ich n u)]; simp [hich_ne u, ipar_ich]
  -- the meals stay positive for a small move
  have htend_node : Tendsto
      (fun t : ℝ => cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
        - δ * t) (𝓝 0)
      (𝓝 (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)) := by
    have htend : Tendsto
        (fun t : ℝ => cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
          - δ * t) (𝓝 0)
        (𝓝 (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
          - δ * 0)) :=
      tendsto_const_nhds.sub (tendsto_id.const_mul δ)
    simpa using htend
  have htend_child : ∀ u : S, Tendsto
      (fun t : ℝ => cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j)
          (ich n u) + W.r c z (ich n u) * (δ * t)) (𝓝 0)
      (𝓝 (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u))) := by
    intro u
    have htend : Tendsto
        (fun t : ℝ => cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j)
            (ich n u) + W.r c z (ich n u) * (δ * t)) (𝓝 0)
        (𝓝 (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u)
          + W.r c z (ich n u) * (δ * 0))) :=
      tendsto_const_nhds.add
        ((tendsto_id.const_mul δ).const_mul (W.r c z (ich n u)))
    simpa using htend
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ m,
      0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j
        (claimsPerturb (a j) n δ t) m := by
    have hnode_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n - δ * t :=
      (htend_node.eventually (Ioi_mem_nhds (h.pos j n))).filter_mono
        nhdsWithin_le_nhds
    have hchild_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u : S,
        0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u)
          + W.r c z (ich n u) * (δ * t) :=
      eventually_all.mpr fun u =>
        ((htend_child u).eventually
          (Ioi_mem_nhds (h.pos j (ich n u)))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hnode_ev, hchild_ev] with t ht htc m
    by_cases hm : m = n
    · rw [hm, hmeal_node t]
      exact ht
    · by_cases hpar : ipar m = some n
      · obtain ⟨u, rfl⟩ := ich_of_par hpar
        rw [hmeal_child t u]
        exact htc u
      · rw [hmeal t m]
        simp [hm, hpar]
        exact h.pos j m
  -- the finite sum the move changes
  set G : ℝ → ℝ := fun t =>
    (W.house c).π j n * crraUtility (W.σ j)
        (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n - δ * t)
      + ∑ u, (W.house c).π j (ich n u) * crraUtility (W.σ j)
          (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u)
            + W.r c z (ich n u) * (δ * t))
    with hG_def
  have hGle : ∀ᶠ t in 𝓝[>] (0 : ℝ), G t ≤ G 0 := by
    filter_upwards [hlim, hpos_ev] with t htlim htpos
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hbestN, hN⟩ :=
      ((h.best j (claimsPerturb (a j) n δ t) d htlim (h.loans j)
        htpos ε hε).and
        (eventually_ge_atTop (n.1 + 2))).exists
    rw [val_eq_dsum j htpos, val_eq_dsum j (h.pos j)] at hbestN
    have hdiff :
        dsum N (fun m => (W.house c).π j m * crraUtility (W.σ j)
            (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j
              (claimsPerturb (a j) n δ t) m))
          - dsum N (fun m => (W.house c).π j m * crraUtility (W.σ j)
              (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m))
          = G t - G 0 := by
      rw [← dsum_sub, dsum_two (by omega : n.1 + 1 < N) _
        (fun m hm hpar => by rw [hmeal t m]; simp [hm, hpar])]
      rw [hmeal_node t]
      simp only [hG_def, hmeal_child t, sum_sub_distrib, mul_zero, sub_zero,
        add_zero]
      ring
    linarith
  -- its slope at zero is the bracket, weighed
  have hσ : W.σ j ≠ 1 := (hb.σ_gt_one j).ne'
  have hnode_der : HasDerivAt
      (fun t : ℝ => (W.house c).π j n * crraUtility (W.σ j)
        (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n - δ * t))
      ((W.house c).π j n
        * ((cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n) ^ (-W.σ j)
          * (-δ))) 0 := by
    have g1 : HasDerivAt
        (fun t : ℝ => cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
          - δ * t) (-δ) 0 := by
      have g2 := ((hasDerivAt_id (0 : ℝ)).const_mul δ).const_sub
        (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n)
      exact g2.congr_deriv (by ring)
    have g2 := (HasDerivAt.comp (0 : ℝ)
      (by simpa using crra_deriv hσ (h.pos j n)) g1).const_mul
      ((W.house c).π j n)
    exact g2.congr_deriv (by ring)
  have hchild_der : ∀ u : S, HasDerivAt
      (fun t : ℝ => (W.house c).π j (ich n u) * crraUtility (W.σ j)
        (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u)
          + W.r c z (ich n u) * (δ * t)))
      ((W.house c).π j (ich n u)
        * ((cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u))
            ^ (-W.σ j) * (W.r c z (ich n u) * δ))) 0 := by
    intro u
    have g1 : HasDerivAt
        (fun t : ℝ => cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j)
            (ich n u) + W.r c z (ich n u) * (δ * t))
        (W.r c z (ich n u) * δ) 0 := by
      have g0 := (((hasDerivAt_id (0 : ℝ)).const_mul δ).const_mul
        (W.r c z (ich n u))).const_add
        (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u))
      exact g0.congr_deriv (by ring)
    have g2 := (HasDerivAt.comp (0 : ℝ)
      (by simpa using crra_deriv hσ (h.pos j (ich n u))) g1).const_mul
      ((W.house c).π j (ich n u))
    exact g2.congr_deriv (by ring)
  have hGder : HasDerivAt G (δ * bracketX W c q z a d j n) 0 := by
    refine (hnode_der.add
      (HasDerivAt.fun_sum fun u _ => hchild_der u)).congr_deriv ?_
    have hsum_eq :
        (∑ u, (W.house c).π j (ich n u)
          * ((cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n u))
              ^ (-W.σ j) * (W.r c z (ich n u) * δ)))
          = δ * ∑ u, muX W c q z a d j (ich n u) * W.r c z (ich n u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold muX
      ring
    rw [hsum_eq]
    unfold bracketX muX
    ring
  exact slope_nonpos hGder hGle

/-- **At an open node the bracket is at most zero (PROVED).** Carrying a
little more in claims is always inside the limits at an open node: claims
stay nonnegative, there is no closed-node cap at `n` itself, and at each
child the claims brought in rise, so the cap there only relaxes, since
depreciation is at most one. So `bracket_slope_nonpos_of_best` with
`δ = 1` applies to every household in any allocation with fixed loans.
The bracket condition of the support theorems is therefore necessary,
not an extra assumption on an allocation. -/
theorem bracket_le_of_best {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {j : I} {n : IHist S}
    (hkap : W.kap n ≠ 0) :
    bracketX W c q z a d j n ≤ 0 := by
  have hdep : 0 ≤ 1 - (W.house c).dep :=
    sub_nonneg.mpr hb.reg.δ_le_one
  have hlim : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Limits (W.house c) j (claimsPerturb (a j) n 1 t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht m
    have ht0 : 0 < t := ht
    refine ⟨?_, fun hκm => ?_⟩
    · by_cases hm : m = n
      · rw [hm]
        simp [claimsPerturb]
        have h1 := (h.limits j n).1
        linarith
      · simp only [claimsPerturb, ite_eq_right hm]
        exact (h.limits j m).1
    · by_cases hm : m = n
      · rw [hm] at hκm
        exact absurd hκm hkap
      · have hlim_m := (h.limits j m).2 hκm
        simp only [claimsPerturb, ite_eq_right hm]
        rw [ain_claimsPerturb]
        by_cases hpar : ipar m = some n
        · simp only [hpar, ↓reduceIte, one_mul]
          rw [mul_add]
          have h2 := mul_nonneg hdep ht0.le
          linarith
        · simp only [hpar, ↓reduceIte, add_zero]
          exact hlim_m
  have hslope := bracket_slope_nonpos_of_best hb ho h (δ := 1) hlim
  simpa using hslope

/-- **Off its claims limit, with no tight child cap, the bracket is
exactly zero (PROVED).** At an open node where `j` carries positive
claims out of `n`, and at every child either financing is open or the
closed-node cap on the claims carried out of that child is slack against
the claims brought in, carrying a little less is also inside the limits,
so the slope the other way, `δ = -1`, gives the reverse inequality to
`bracket_le_of_best`. The only household that can have a strictly
negative bracket in an allocation is one carrying no claims out of the
node, or facing a tight cap at some child. -/
theorem bracket_eq_of_best_of_slack {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {j : I} {n : IHist S}
    (hkap : W.kap n ≠ 0) (ha : 0 < a j n)
    (hslack : ∀ u : S, W.kap (ich n u) ≠ 0
      ∨ a j (ich n u) < (1 - W.P.δ) * a j n) :
    bracketX W c q z a d j n = 0 := by
  have hchild_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u : S,
      W.kap (ich n u) ≠ 0
        ∨ a j (ich n u) ≤ (1 - W.P.δ) * (a j n - t) := by
    refine eventually_all.mpr fun u => ?_
    rcases hslack u with hk | hlt
    · exact Filter.Eventually.of_forall fun _ => Or.inl hk
    · have htend : Tendsto (fun t : ℝ => (1 - W.P.δ) * (a j n - t))
          (𝓝 0) (𝓝 ((1 - W.P.δ) * a j n)) := by
        have g : Tendsto (fun t : ℝ => (1 - W.P.δ) * (a j n - t))
            (𝓝 0) (𝓝 ((1 - W.P.δ) * (a j n - 0))) :=
          (tendsto_const_nhds.sub tendsto_id).const_mul (1 - W.P.δ)
        simpa using g
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          a j (ich n u) < (1 - W.P.δ) * (a j n - t) :=
        (htend.eventually (Ioi_mem_nhds hlt)).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [hev] with t ht
      exact Or.inr ht.le
  have hlim : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Limits (W.house c) j (claimsPerturb (a j) n (-1) t) := by
    filter_upwards [Ioo_mem_nhdsGT ha, hchild_ev] with t ht hchild m
    refine ⟨?_, fun hκm => ?_⟩
    · by_cases hm : m = n
      · rw [hm]
        simp [claimsPerturb]
        linarith [ht.2]
      · simp only [claimsPerturb, ite_eq_right hm]
        exact (h.limits j m).1
    · by_cases hm : m = n
      · rw [hm] at hκm
        exact absurd hκm hkap
      · have hlim_m := (h.limits j m).2 hκm
        simp only [claimsPerturb, ite_eq_right hm]
        rw [ain_claimsPerturb]
        by_cases hpar : ipar m = some n
        · obtain ⟨u, rfl⟩ := ich_of_par hpar
          simp only [ipar_ich, ↓reduceIte]
          rcases hchild u with hk | hle
          · exact absurd hκm hk
          · have hain_eq : ain (W.house c) j (a j) (ich n u) = a j n := by
              unfold ain
              rw [show (W.house c).tr.par (ich n u) = some n from ipar_ich n u]
            rw [hain_eq]
            have hdep_eq : (W.house c).dep = W.P.δ := rfl
            rw [hdep_eq]
            linarith
        · simp only [hpar, ↓reduceIte, add_zero]
          exact hlim_m
  have hslope := bracket_slope_nonpos_of_best hb ho h (δ := -1) hlim
  have hle : bracketX W c q z a d j n ≤ 0 :=
    bracket_le_of_best hb ho h hkap
  simp at hslope
  linarith

/-- **The bracket condition of support is necessary (PROVED).** At an
open node, in any allocation with fixed loans, the bracket of every
household is at most zero, and it is exactly zero unless the household
carries no claims out of the node or some child cap is tight. That is
the `heuler` hypothesis of `trade_supports_quiet_of_euler_varying`,
derived from `AllocX.best` instead of given, up to the tight-child case
named in the statement. The sufficient side and the necessary side
therefore agree on the bracket where no child cap is tight. What remains
OPEN is finding, from primitives alone, an allocation and price meeting
the bracket and worth conditions together with safety, clearing, the
terminal terms and the blocker conditions. -/
theorem bracket_condition_of_best {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {j : I} {n : IHist S}
    (hkap : W.kap n ≠ 0) :
    bracketX W c q z a d j n ≤ 0
      ∧ (bracketX W c q z a d j n = 0 ∨ a j n = 0
        ∨ ∃ u : S, W.kap (ich n u) = 0
            ∧ ¬ a j (ich n u) < (1 - W.P.δ) * a j n) := by
  refine ⟨bracket_le_of_best hb ho h hkap, ?_⟩
  by_cases ha : a j n = 0
  · exact Or.inr (Or.inl ha)
  · have ha_pos : 0 < a j n := lt_of_le_of_ne (h.limits j n).1 (Ne.symm ha)
    by_cases hslack : ∀ u : S, W.kap (ich n u) ≠ 0
        ∨ a j (ich n u) < (1 - W.P.δ) * a j n
    · exact Or.inl (bracket_eq_of_best_of_slack hb ho h hkap ha_pos hslack)
    · push Not at hslack
      obtain ⟨u, hu⟩ := hslack
      exact Or.inr (Or.inr ⟨u, hu.1, not_lt.mpr hu.2⟩)

/-- **The Euler hypothesis of support, derived from best plans
(PROVED).** Where at every open node every household either carries no
claims out or faces no tight child cap, the bracket of any allocation
meets the exact `heuler` hypothesis of
`trade_supports_quiet_of_euler_varying`: the bracket times any change of
claims within the nonnegative limit is at most zero. So that hypothesis
is not an extra assumption on an allocation with no tight child cap; it
is what best plans already say. The tight-child case, and finding such
an allocation from primitives alone, remain OPEN. -/
theorem euler_condition_of_best_of_slack {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d)
    (hslack : ∀ j n, W.kap n ≠ 0 → a j n = 0
      ∨ ∀ u : S, W.kap (ich n u) ≠ 0
          ∨ a j (ich n u) < (1 - W.P.δ) * a j n)
    {j : I} {n : IHist S} (hkap : W.kap n ≠ 0) {b : ℝ} (hb0 : 0 ≤ b) :
    bracketX W c q z a d j n * (b - a j n) ≤ 0 := by
  have hle : bracketX W c q z a d j n ≤ 0 :=
    bracket_le_of_best hb ho h hkap
  rcases hslack j n hkap with ha | hch
  · rw [ha, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hle hb0
  · by_cases ha : a j n = 0
    · rw [ha, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hle hb0
    · have ha_pos : 0 < a j n :=
        lt_of_le_of_ne (h.limits j n).1 (Ne.symm ha)
      rw [bracket_eq_of_best_of_slack hb ho h hkap ha_pos hch, zero_mul]

/-- **NEGATIVE: a tight child cap can hold the bracket below zero
(PROVED).** Drop only that no child cap is tight in
`bracket_eq_of_best_of_slack`. Numbers with a positive claims holding, a
child holding exactly at its cap against the claims brought in, and a
strictly negative bracket then meet the bracket condition of
`bracket_condition_of_best` through its tight-child half, so that half
cannot be strengthened to equality in general. This is the arithmetic
boundary of the implication, not an economy. -/
theorem bracket_eq_drop_slack_NEGATIVE :
    ∃ (br a achild dep : ℝ), br < 0 ∧ 0 < a ∧ 0 ≤ dep ∧ dep ≤ 1
      ∧ achild = (1 - dep) * a ∧ ¬ achild < (1 - dep) * a ∧ br ≠ 0 :=
  ⟨-1, 1, 1, 0, by norm_num⟩

/-- **The bracket condition is met in the repeated-shocks witness
(PROVED).** Patience differs, the lender lends and the worker owes at
every node, and at every node both households meet the bracket condition
of `bracket_condition_of_best`: the bracket is at most zero, and zero,
or the household carries no claims out, or a child cap is tight. So the
necessary bracket condition is not vacuous, and it is met where the
return differs by shock at every date. Finding such an allocation from
primitives alone, outside tuned economies, remains OPEN. -/
theorem bracket_condition_sharp_witness :
    ∃ (K q c : ℝ) (z : Plan (IHist Bool)) (a d s : Fin 2 → IHist Bool → ℝ),
      VoteEqX (repW K q) s c (fun _ => diffQ) z a d
        ∧ (repW K q).P.β 0 ≠ (repW K q).P.β 1
        ∧ ∀ n, 0 < d 0 n ∧ d 1 n < 0
          ∧ ∀ j, bracketX (repW K q) c (fun _ => diffQ) z a d j n ≤ 0
            ∧ (bracketX (repW K q) c (fun _ => diffQ) z a d j n = 0
              ∨ a j n = 0
              ∨ ∃ u : Bool, (repW K q).kap (ich n u) = 0
                  ∧ ¬ a j (ich n u) < (1 - (repW K q).P.δ) * a j n) := by
  obtain ⟨K, q, c, _Y, _X, z, a, d, s, -, -, hX, -, hb, ho, hβ0, hβ1, hVote,
    hd, -, -, -, -, -, -, -, -⟩ := fixed_repeated_shocks_witness
  refine ⟨K, q, c, z, a, d, s, hVote, ?_, fun n => ?_⟩
  · rw [hβ0, hβ1]
    norm_num [diffQ]
  · have hd0 : 0 < d 0 n := by
      rw [(hd n).2]
      exact hX
    have hd1 : d 1 n < 0 := by
      rw [(hd n).1]
      linarith
    have hkap : (repW K q).kap n ≠ 0 :=
      (owe_necessary hVote.toAllocX hd1).2.2.1
    exact ⟨hd0, hd1, fun j =>
      bracket_condition_of_best hb ho hVote.toAllocX hkap⟩

/-- **Worth and bracket conditions together are necessary (PROVED).** At
an open node, in any allocation with fixed loans, every household meets
the worth condition of `trade_supports_alloc` (`worth_condition_of_best`)
and the bracket condition of `trade_supports_quiet_of_euler_varying`
(`bracket_condition_of_best`), both derived from `AllocX.best` and
neither given. These are the two marginal conditions of the support
theorems. What remains given on the sufficient side, and OPEN to find
from primitives alone, is the allocation itself with safety, clearing,
the terminal terms and the blocker conditions. -/
theorem support_conditions_of_best {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {j : I} {n : IHist S}
    (hkap : W.kap n ≠ 0) :
    ((worthX W c q z a d j n ≤ q n ∧ q n * d j n = -s j n)
        ∨ worthX W c q z a d j n = q n)
      ∧ bracketX W c q z a d j n ≤ 0
      ∧ (bracketX W c q z a d j n = 0 ∨ a j n = 0
        ∨ ∃ u : S, W.kap (ich n u) = 0
            ∧ ¬ a j (ich n u) < (1 - W.P.δ) * a j n) :=
  ⟨worth_condition_of_best hb ho h hkap,
    bracket_condition_of_best hb ho h hkap⟩

/-- **Exact necessary conditions for somebody to owe, with worths and
brackets (PROVED).** `owe_worth_necessary` together with
`bracket_condition_of_best` for the borrower and for the lender it
names: where `j` owes, another household lends there, values a safe
unit at exactly the price when its limit is nonnegative, and meets the
bracket condition there; `j` values a safe unit at no more than the
price, meets the bracket condition there, its limit there is positive,
financing is open there, and what is due is at most the pay of `j` at
every shock. The goods lent and borrowed CANCEL at the node and the due
is PAID by that pay, as in `owe_necessary`. These conditions are
necessary, not sufficient: an allocation meeting them together with
clearing, the terminal terms and the blocker conditions, found from
primitives alone, remains OPEN. -/
theorem owe_support_necessary {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (h : AllocX W s c q z a d) {j : I} {n : IHist S} (hj : d j n < 0)
    (hs : ∀ i, 0 ≤ s i n) :
    (∃ i, i ≠ j ∧ 0 < d i n ∧ worthX W c q z a d i n = q n
        ∧ bracketX W c q z a d i n ≤ 0
        ∧ (bracketX W c q z a d i n = 0 ∨ a i n = 0
          ∨ ∃ u : S, W.kap (ich n u) = 0
              ∧ ¬ a i (ich n u) < (1 - W.P.δ) * a i n))
      ∧ worthX W c q z a d j n ≤ q n
      ∧ bracketX W c q z a d j n ≤ 0
      ∧ (bracketX W c q z a d j n = 0 ∨ a j n = 0
        ∨ ∃ u : S, W.kap (ich n u) = 0
            ∧ ¬ a j (ich n u) < (1 - W.P.δ) * a j n)
      ∧ 0 < s j n ∧ W.kap n ≠ 0
      ∧ ∀ t, -d j n ≤ W.y c z j (ich n t) := by
  obtain ⟨⟨i, hi, hid, hlend⟩, hborrow, hsj, hkap, hdue⟩ :=
    owe_worth_necessary hb ho h hj hs
  exact ⟨⟨i, hi, hid, hlend,
      (bracket_condition_of_best (j := i) hb ho h hkap).1,
      (bracket_condition_of_best (j := i) hb ho h hkap).2⟩,
    hborrow, (bracket_condition_of_best (j := j) hb ho h hkap).1,
    (bracket_condition_of_best (j := j) hb ho h hkap).2, hsj, hkap, hdue⟩

/-- **NEGATIVE: at a closed node the bracket need not be at most zero
(PROVED).** Drop only that financing is open at the node in
`bracket_le_of_best`. Numbers with financing shut, a positive claims
holding exactly at its closed-node cap, and a strictly positive bracket
then exist: carrying more claims is blocked by the cap, so the slope
that gave the sign cannot be run. This is the arithmetic boundary of
the implication, not an economy; whether a closed node with a positive
bracket occurs in an allocation where somebody owes elsewhere remains
OPEN. -/
theorem bracket_le_drop_open_NEGATIVE :
    ∃ (br a ain dep kap : ℝ), kap = 0 ∧ 0 < a ∧ 0 ≤ dep ∧ dep ≤ 1
      ∧ a = (1 - dep) * ain ∧ 0 < br :=
  ⟨1, 1, 1, 0, 0, by norm_num⟩

/-- **Worth and bracket conditions together in the repeated-shocks
witness (PROVED).** Patience differs, the lender lends and the worker
owes at every node, and at every node both households meet the worth
and bracket conditions of `support_conditions_of_best`. So the joint
necessary conditions are not vacuous, and they are met where the return
differs by shock at every date. Finding such an allocation from
primitives alone, outside tuned economies, remains OPEN. -/
theorem support_conditions_sharp_witness :
    ∃ (K q c : ℝ) (z : Plan (IHist Bool)) (a d s : Fin 2 → IHist Bool → ℝ),
      VoteEqX (repW K q) s c (fun _ => diffQ) z a d
        ∧ (repW K q).P.β 0 ≠ (repW K q).P.β 1
        ∧ ∀ n, 0 < d 0 n ∧ d 1 n < 0
          ∧ ∀ j, ((worthX (repW K q) c (fun _ => diffQ) z a d j n ≤ diffQ
                ∧ diffQ * d j n = -s j n)
              ∨ worthX (repW K q) c (fun _ => diffQ) z a d j n = diffQ)
            ∧ bracketX (repW K q) c (fun _ => diffQ) z a d j n ≤ 0
            ∧ (bracketX (repW K q) c (fun _ => diffQ) z a d j n = 0
              ∨ a j n = 0
              ∨ ∃ u : Bool, (repW K q).kap (ich n u) = 0
                  ∧ ¬ a j (ich n u) < (1 - (repW K q).P.δ) * a j n) := by
  obtain ⟨K, q, c, _Y, _X, z, a, d, s, -, -, hX, -, hb, ho, hβ0, hβ1, hVote,
    hd, -, -, -, -, -, -, -, -⟩ := fixed_repeated_shocks_witness
  refine ⟨K, q, c, z, a, d, s, hVote, ?_, fun n => ?_⟩
  · rw [hβ0, hβ1]
    norm_num [diffQ]
  · have hd0 : 0 < d 0 n := by
      rw [(hd n).2]
      exact hX
    have hd1 : d 1 n < 0 := by
      rw [(hd n).1]
      linarith
    have hkap : (repW K q).kap n ≠ 0 :=
      (owe_necessary hVote.toAllocX hd1).2.2.1
    exact ⟨hd0, hd1, fun j =>
      support_conditions_of_best hb ho hVote.toAllocX hkap⟩

end GeneralExistence

/-! ## Two-sided investment ballots: the exact finite gain -/

section InvGain

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable [Fintype S] {W : VInf S I κ J} {s : I → IHist S → ℝ} {c : ℝ}
  {q : IHist S → ℝ} {z : Plan (IHist S)} {a d : I → IHist S → ℝ}

/-- The exact gain, keeping the claims and loans in force, from an
investment ballot: the utility change at the ballot node, where income
moves by `yInv_sub_at_node`, plus the utility changes at its children,
where income moves by the child term of `yInv_sub`. Income moves nowhere
else (`yInv_sub_eq_zero`), so this finite sum is the whole gain of keeping
the plan in force, on both sides of the share in force. It is not the
weighted sum `invWeighted`: that weighs the same income changes at
marginal utility, and `invGain_le_invWeighted` says the exact gain is at
most the weighted sum. -/
noncomputable def invGain (j : I) (n : IHist S) (θ : ℝ) : ℝ :=
  (W.house c).π j n
      * (crraUtility (W.σ j)
          (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
            + xN (W.full c) plain z a n j
              * (iN (W.full c) plain z n - spN (W.full c) plain z n θ))
        - crraUtility (W.σ j)
          (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n))
    + ∑ t, (W.house c).π j (ich n t)
        * (crraUtility (W.σ j)
            (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n t)
              + (incN (W.full c) plain z a j (ich n t)
                  (capTh (W.full c) plain z n θ)
                - incN (W.full c) plain z a j (ich n t)
                  (capTh (W.full c) plain z n (z n 3))))
          - crraUtility (W.σ j)
            (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) (ich n t)))

/-- **The finite gain is zero at the share in force (PROVED).** The
boundary in `inv_gain_of_pos` and `invGain_nonpos_of_blocker` is
attained: at `θ = z n 3` investment does not move, capacity carried out
does not move, and `invGain` is zero, as `invWeighted` is
(`invWeighted_self`). -/
theorem invGain_self (j : I) (n : IHist S) :
    invGain (W := W) (c := c) (q := q) (z := z) (a := a) (d := d)
        j n (z n 3) = 0 := by
  simp [invGain, iN]

/-- **A positive finite gain is a gain (PROVED).** If `invGain j n θ`
is positive and the meals eaten keeping the claims and loans in force
under the ballot are positive, then `j` gains from the investment ballot
`θ` at `n`, keeping its plan in force. The ballot may go below the share
in force, so the node income may rise (`inv_below_NEGATIVE`) while the
children fall: what decides the gain of the plan in force is the exact
finite utility sum, by `gain_keepX` and the locality
`yInv_sub_eq_zero`. A household with `invGain` at most zero may still
gain with a rival plan; that case is not decided here and remains OPEN
where it is the only route to a gain. -/
theorem inv_gain_of_pos (h : AllocX W s c q z a d) {j : I} {n : IHist S}
    {θ : ℝ}
    (hp : ∀ k, 0 < cN (W.house c) (W.r c z)
      (yF q d (yInv (W.full c) plain z a n θ)) j (a j) k)
    (hgain : 0 < invGain (W := W) (c := c) (q := q) (z := z) (a := a)
      (d := d) j n θ) :
    GainsX W s c q z a d j n (yInv (W.full c) plain z a n θ) := by
  have hmeal : ∀ k,
      cN (W.house c) (W.r c z)
          (yF q d (yInv (W.full c) plain z a n θ)) j (a j) k
        = cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) k
          + (yInv (W.full c) plain z a n θ j k - W.y c z j k) := fun k => by
    unfold cN yF
    ring
  have hchild : ∀ t, yInv (W.full c) plain z a n θ j (ich n t)
        - W.y c z j (ich n t)
      = incN (W.full c) plain z a j (ich n t)
          (capTh (W.full c) plain z n θ)
        - incN (W.full c) plain z a j (ich n t)
          (capTh (W.full c) plain z n (z n 3)) := fun t => by
    have hne : ich n t ≠ n := fun e => by
      have h1 := congrArg Sigma.fst e
      simp [ich] at h1
    rw [yInv_sub, ite_eq_right hne,
      ite_eq_left (show (W.full c).tr.par (ich n t) = some n from
        ipar_ich n t), zero_add]
  refine gain_keepX h (N0 := n.1 + 2) (fun k hk => ?_) hp ?_
  · have hk1 : k ≠ n := fun e => by rw [e] at hk; omega
    have hk2 : (W.full c).tr.par k ≠ some n := fun hpar => by
      have hr := (W.full c).tr.rank_par k n hpar
      omega
    have h0 := yInv_sub_eq_zero (W := W) (c := c) (z := z) (a := a)
      (j := j) (n := n) (k := k) (θ := θ) hk1 hk2
    linarith
  · have hdiff : dsum (n.1 + 2)
        (fun k => (W.house c).π j k
            * crraUtility (W.σ j)
              (cN (W.house c) (W.r c z)
                (yF q d (yInv (W.full c) plain z a n θ)) j (a j) k)
          - (W.house c).π j k
            * crraUtility (W.σ j)
              (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) k))
      = invGain (W := W) (c := c) (q := q) (z := z) (a := a) (d := d)
          j n θ := by
      rw [dsum_two (by omega : n.1 + 1 < n.1 + 2) _ (fun k hk hpar => ?_)]
      · unfold invGain
        congr 1
        · rw [hmeal n, yInv_sub_at_node]
          ring
        · refine Finset.sum_congr rfl fun t _ => ?_
          rw [hmeal (ich n t), hchild t]
          ring
      · have hy : yInv (W.full c) plain z a n θ j k = W.y c z j k := by
          have h0 := yInv_sub_eq_zero (W := W) (c := c) (z := z) (a := a)
            (j := j) (n := n) (k := k) (θ := θ) hk hpar
          linarith
        have hc : cN (W.house c) (W.r c z)
              (yF q d (yInv (W.full c) plain z a n θ)) j (a j) k
            = cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) k := by
          rw [hmeal k, hy, sub_self, add_zero]
        rw [hc, sub_self]
    have hpos : 0 < dsum (n.1 + 2)
          (fun k => (W.house c).π j k
            * crraUtility (W.σ j)
              (cN (W.house c) (W.r c z)
                (yF q d (yInv (W.full c) plain z a n θ)) j (a j) k))
        - dsum (n.1 + 2)
          (fun k => (W.house c).π j k
            * crraUtility (W.σ j)
              (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) k)) := by
      rw [← dsum_sub, hdiff]
      exact hgain
    linarith

/-- **A decisive coalition with positive finite gains carries the
investment ballot (PROVED).** If every member of a decisive coalition
has positive `invGain` at `θ` and eats positive meals keeping its plan
under the ballot, every member gains (`inv_gain_of_pos`), so the ballot
moves. This is the positive-gain side of a two-sided investment ballot
in exact form: the finite utility sum, not the weighted sum, is what a
gain keeping the plan in force turns on. Finding such a coalition and
ballot from primitives alone remains OPEN. -/
theorem moves_of_invGain_pos (h : AllocX W s c q z a d) {n : IHist S}
    {θ : ℝ} {G : Finset I}
    (hG : VotingPower.Decisive
      ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G)
    (hp : ∀ j ∈ G, ∀ k, 0 < cN (W.house c) (W.r c z)
      (yF q d (yInv (W.full c) plain z a n θ)) j (a j) k)
    (hgain : ∀ j ∈ G, 0 < invGain (W := W) (c := c) (q := q) (z := z)
      (a := a) (d := d) j n θ) :
    MovesX W s c q z a d n (yInv (W.full c) plain z a n θ) :=
  ⟨G, hG, fun j hj => inv_gain_of_pos h (hp j hj) (hgain j hj)⟩

/-- **In a vote equilibrium some member of every decisive coalition has
nonpositive finite gain (PROVED).** The same statement read the other
way, by `moves_of_invGain_pos` against `VoteEqX.invest_unbeaten`: at
every investment ballot, some member of every decisive coalition has
`invGain` at most zero, provided its meals keeping its plan under the
ballot are positive. So the share in force maximises the finite utility
sum of at least one member of every decisive coalition, along the
ballot, keeping plans in force. It does not say that member cannot gain
with a rival plan, and it does not find the allocation, coalition or
signs from primitives alone: both remain OPEN. -/
theorem exists_invGain_nonpos_of_decisive (h : VoteEqX W s c q z a d)
    {n : IHist S} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {G : Finset I}
    (hG : VotingPower.Decisive
      ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G)
    (hp : ∀ j ∈ G, ∀ k, 0 < cN (W.house c) (W.r c z)
      (yF q d (yInv (W.full c) plain z a n θ)) j (a j) k) :
    ∃ j ∈ G, invGain (W := W) (c := c) (q := q) (z := z) (a := a)
      (d := d) j n θ ≤ 0 := by
  by_contra hcon
  push Not at hcon
  exact h.invest_unbeaten n θ hθ
    (moves_of_invGain_pos h.toAllocX hG hp fun j hj =>
      lt_of_not_ge (hcon j hj))

/-- **With a decisive blocker, the finite gain is nonpositive at every
investment ballot (PROVED).** The singleton case of
`exists_invGain_nonpos_of_decisive`: a household decisive alone has
`invGain` at most zero at every share `θ`, on both sides of the share in
force, provided its meals keeping its plan under the ballot are
positive. Below the share in force its income at the node rises
(`inv_below_NEGATIVE`); what holds it is the children outweighing the
node in exact utility, not only weighed at marginal utility. -/
theorem invGain_nonpos_of_blocker (h : VoteEqX W s c q z a d)
    {j0 : I} {n : IHist S} {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hdec : VotingPower.Decisive
      ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota {j0})
    (hp : ∀ k, 0 < cN (W.house c) (W.r c z)
      (yF q d (yInv (W.full c) plain z a n θ)) j0 (a j0) k) :
    invGain (W := W) (c := c) (q := q) (z := z) (a := a) (d := d)
        j0 n θ ≤ 0 := by
  obtain ⟨j, hj, hle⟩ := exists_invGain_nonpos_of_decisive h hθ hdec
    (fun j hj => by
      rw [Finset.mem_singleton] at hj
      rw [hj]
      exact hp)
  rw [Finset.mem_singleton] at hj
  rw [hj] at hle
  exact hle

/-- **The exact finite gain is at most the weighted sum (PROVED).**
Utility is concave: at each node and child,
`CrraGeneralSigma.crra_supergradient_general` bounds the utility change
by marginal utility times the income change. Summing the node term of
`yInv_sub_at_node` and the child terms of `yInv_sub` gives
`invGain ≤ invWeighted`. So a nonpositive weighted sum blocks the gain
keeping the plan in force as well as every rival plan
(`inv_weighted_nonpos_of_finite`), and a positive exact gain needs a
positive weighted sum (`pos_invWeighted_of_invGain_pos`). The converse
fails: `invWeighted_pos_not_gain_NEGATIVE` is numbers with a positive
weighted sum and a negative exact gain, so the weighted sign alone does
not show a gain. -/
theorem invGain_le_invWeighted [Nonempty S] [DecidableEq S]
    {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    {j : I} {n : IHist S} {θ : ℝ}
    (hpos : ∀ m, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m)
    (hp : ∀ m, 0 < cN (W.house c) (W.r c z)
      (yF q d (yInv (W.full c) plain z a n θ)) j (a j) m) :
    invGain (W := W) (c := c) (q := q) (z := z) (a := a) (d := d) j n θ
      ≤ invWeighted (W := W) (c := c) (q := q) (z := z) (a := a) (d := d)
          j n θ := by
  have hπ : ∀ m, 0 < (W.house c).π j m := fun m =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (ho.pr_pos m)
  have hmeal : ∀ m,
      cN (W.house c) (W.r c z)
          (yF q d (yInv (W.full c) plain z a n θ)) j (a j) m
        = cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m
          + (yInv (W.full c) plain z a n θ j m - W.y c z j m) := fun m => by
    unfold cN yF
    ring
  have hterm : ∀ (m : IHist S) (Δ : ℝ),
      cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m + Δ
        = cN (W.house c) (W.r c z)
          (yF q d (yInv (W.full c) plain z a n θ)) j (a j) m →
      (W.house c).π j m
          * (crraUtility (W.σ j)
              (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m + Δ)
            - crraUtility (W.σ j)
              (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m))
        ≤ muX W c q z a d j m * Δ := by
    intro m Δ hΔ
    have hsg := (crra_supergradient_general
      (by linarith [hb.σ_gt_one j] : (0 : ℝ) < W.σ j)
      (hb.σ_gt_one j).ne' (hpos m)).2
      (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m + Δ)
      (by rw [hΔ]; exact hp m)
    have h2 := mul_le_mul_of_nonneg_left hsg (hπ m).le
    have heq : muX W c q z a d j m * Δ
        = (W.house c).π j m
          * (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m
              ^ (-W.σ j) * Δ) := by
      unfold muX
      ring
    rw [heq]
    have h3 : (W.house c).π j m
          * (crraUtility (W.σ j)
              (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m)
            + cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m
                ^ (-W.σ j)
              * (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m + Δ
                - cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m))
        = (W.house c).π j m
            * crraUtility (W.σ j)
              (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m)
          + (W.house c).π j m
            * (cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m
                ^ (-W.σ j) * Δ) := by
      ring
    rw [h3] at h2
    linarith
  have hnode : cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) n
        + xN (W.full c) plain z a n j
          * (iN (W.full c) plain z n - spN (W.full c) plain z n θ)
      = cN (W.house c) (W.r c z)
          (yF q d (yInv (W.full c) plain z a n θ)) j (a j) n := by
    rw [hmeal n, yInv_sub_at_node]
  have hchild : ∀ t, cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j)
        (ich n t)
        + (incN (W.full c) plain z a j (ich n t)
            (capTh (W.full c) plain z n θ)
          - incN (W.full c) plain z a j (ich n t)
            (capTh (W.full c) plain z n (z n 3)))
      = cN (W.house c) (W.r c z)
          (yF q d (yInv (W.full c) plain z a n θ)) j (a j) (ich n t) := by
    intro t
    have hne : ich n t ≠ n := fun e => by
      have h1 := congrArg Sigma.fst e
      simp [ich] at h1
    have hΔ : yInv (W.full c) plain z a n θ j (ich n t)
          - W.y c z j (ich n t)
        = incN (W.full c) plain z a j (ich n t)
            (capTh (W.full c) plain z n θ)
          - incN (W.full c) plain z a j (ich n t)
            (capTh (W.full c) plain z n (z n 3)) := by
      rw [yInv_sub, ite_eq_right hne,
        ite_eq_left (show (W.full c).tr.par (ich n t) = some n from
          ipar_ich n t), zero_add]
    rw [hmeal (ich n t), hΔ]
  unfold invGain invWeighted
  exact add_le_add (hterm n _ hnode)
    (Finset.sum_le_sum fun t _ => hterm (ich n t) _ (hchild t))

/-- **A positive exact gain needs a positive weighted sum (PROVED).**
`invGain_le_invWeighted` read the other way. So the positive finite sum
of `inv_weighted_pos_NEGATIVE` is necessary for a gain keeping the plan
in force, and by `invWeighted_pos_not_gain_NEGATIVE` it is not
sufficient: the exact boundary for that gain is `invGain`, and a gain
with a rival plan where `invGain` is at most zero remains OPEN. -/
theorem pos_invWeighted_of_invGain_pos [Nonempty S] [DecidableEq S]
    {lbar : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    {j : I} {n : IHist S} {θ : ℝ}
    (hpos : ∀ m, 0 < cN (W.house c) (W.r c z) (yF q d (W.y c z)) j (a j) m)
    (hp : ∀ m, 0 < cN (W.house c) (W.r c z)
      (yF q d (yInv (W.full c) plain z a n θ)) j (a j) m)
    (hgain : 0 < invGain (W := W) (c := c) (q := q) (z := z) (a := a)
      (d := d) j n θ) :
    0 < invWeighted (W := W) (c := c) (q := q) (z := z) (a := a) (d := d)
        j n θ :=
  hgain.trans_le (invGain_le_invWeighted hb ho hpos hp)

/-- **NEGATIVE: a positive weighted sum is not a gain (PROVED).** Drop
only that the exact finite gain is positive, and keep the weighted sum
positive. Numbers then exist, at curvature `2` and meals `1` and `1`,
with income changes `3/5` at the node and `-1/2` at a child, meals
staying positive, the weighted sum `3/5 - 1/2` positive and the exact
utility change `3/8 - 1` negative. So `inv_weighted_pos_NEGATIVE` does
not by itself show a gain keeping the plan in force, and the gap
between `invGain` and `invWeighted` in `invGain_le_invWeighted` is
real. This is the arithmetic boundary of the two finite sums, not an
economy: whether such numbers occur at a ballot in an allocation where
somebody owes remains OPEN. -/
theorem invWeighted_pos_not_gain_NEGATIVE :
    ∃ (σ c0 c1 Δ0 Δ1 : ℝ), 1 < σ ∧ 0 < c0 ∧ 0 < c0 + Δ0
      ∧ 0 < c1 ∧ 0 < c1 + Δ1
      ∧ 0 < c0 ^ (-σ) * Δ0 + c1 ^ (-σ) * Δ1
      ∧ (crraUtility σ (c0 + Δ0) - crraUtility σ c0)
          + (crraUtility σ (c1 + Δ1) - crraUtility σ c1) < 0 := by
  have hu : ∀ x : ℝ, crraUtility 2 x = 1 - x⁻¹ := fun x => by
    unfold crraUtility
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    ring
  refine ⟨2, 1, 1, 3 / 5, -1 / 2, by norm_num [hu, Real.one_rpow]⟩

end InvGain

#print axioms CompleteLoopFixedLoanShocks.invGain_self
#print axioms CompleteLoopFixedLoanShocks.inv_gain_of_pos
#print axioms CompleteLoopFixedLoanShocks.moves_of_invGain_pos
#print axioms CompleteLoopFixedLoanShocks.exists_invGain_nonpos_of_decisive
#print axioms CompleteLoopFixedLoanShocks.invGain_nonpos_of_blocker
#print axioms CompleteLoopFixedLoanShocks.invGain_le_invWeighted
#print axioms CompleteLoopFixedLoanShocks.pos_invWeighted_of_invGain_pos
#print axioms CompleteLoopFixedLoanShocks.invWeighted_pos_not_gain_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.trade_supports_alloc
#print axioms CompleteLoopFixedLoanShocks.trade_supports_quiet
#print axioms CompleteLoopFixedLoanShocks.worthX_zero
#print axioms CompleteLoopFixedLoanShocks.limit_zero_no_trade
#print axioms CompleteLoopFixedLoanShocks.return_differ_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.claims_best_of_euler
#print axioms CompleteLoopFixedLoanShocks.shock_facts
#print axioms CompleteLoopFixedLoanShocks.debt_level
#print axioms CompleteLoopFixedLoanShocks.fixed_shocks_witness
#print axioms CompleteLoopFixedLoanShocks.claims_best_of_euler_varying
#print axioms CompleteLoopFixedLoanShocks.trade_supports_quiet_of_euler_varying
#print axioms CompleteLoopFixedLoanShocks.ySplit_sub
#print axioms CompleteLoopFixedLoanShocks.ySplit_sub_of_ne
#print axioms CompleteLoopFixedLoanShocks.split_below_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.no_gainX_of_weighted_nonpos
#print axioms CompleteLoopFixedLoanShocks.trade_supports_moving_of_euler_varying
#print axioms CompleteLoopFixedLoanShocks.gain_keepX
#print axioms CompleteLoopFixedLoanShocks.split_gainX
#print axioms CompleteLoopFixedLoanShocks.split_at_lower_of_blocker
#print axioms CompleteLoopFixedLoanShocks.split_at_upper_of_blocker
#print axioms CompleteLoopFixedLoanShocks.weighted_nonpos_of_pointwise
#print axioms CompleteLoopFixedLoanShocks.split_weighted_nonpos_of_rising
#print axioms CompleteLoopFixedLoanShocks.trade_supports_moving_of_blocker_set
#print axioms CompleteLoopFixedLoanShocks.split_ballot_singleton_of_two_blockers_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.yInv_sub
#print axioms CompleteLoopFixedLoanShocks.yInv_sub_eq_zero
#print axioms CompleteLoopFixedLoanShocks.yInv_sub_at_node
#print axioms CompleteLoopFixedLoanShocks.inv_below_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.trade_supports_moving_of_pointwise_blocker_set
#print axioms CompleteLoopFixedLoanShocks.inv_weighted_eq
#print axioms CompleteLoopFixedLoanShocks.invWeighted_self
#print axioms CompleteLoopFixedLoanShocks.inv_weighted_nonpos_of_finite
#print axioms CompleteLoopFixedLoanShocks.inv_weighted_pos_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.trade_supports_moving_of_inv_finite_blocker_set
#print axioms CompleteLoopFixedLoanShocks.differing_patience_no_owe_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.diff_facts
#print axioms CompleteLoopFixedLoanShocks.fixed_differing_return_witness
#print axioms CompleteLoopFixedLoanShocks.lastShock_ich
#print axioms CompleteLoopFixedLoanShocks.rep_facts
#print axioms CompleteLoopFixedLoanShocks.fixed_repeated_shocks_witness
#print axioms CompleteLoopFixedLoanShocks.exists_lender_of_owe
#print axioms CompleteLoopFixedLoanShocks.exists_borrower_of_lend
#print axioms CompleteLoopFixedLoanShocks.owe_necessary
#print axioms CompleteLoopFixedLoanShocks.lend_necessary
#print axioms CompleteLoopFixedLoanShocks.single_no_owe_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.shut_no_owe_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.exists_owe_of_support
#print axioms CompleteLoopFixedLoanShocks.necessary_conditions_sharp_witness
#print axioms CompleteLoopFixedLoanShocks.worth_dispersion_of_support
#print axioms CompleteLoopFixedLoanShocks.worth_eq_of_not_at_limit
#print axioms CompleteLoopFixedLoanShocks.worth_lender_drop_nonneg_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.worth_dispersion_sharp_witness
#print axioms CompleteLoopFixedLoanShocks.worth_slope_nonpos_of_best
#print axioms CompleteLoopFixedLoanShocks.worth_le_of_best
#print axioms CompleteLoopFixedLoanShocks.worth_eq_of_best_of_not_at_limit
#print axioms CompleteLoopFixedLoanShocks.worth_condition_of_best
#print axioms CompleteLoopFixedLoanShocks.worth_dispersion_of_alloc
#print axioms CompleteLoopFixedLoanShocks.price_eq_sup_worth_of_lend
#print axioms CompleteLoopFixedLoanShocks.owe_worth_necessary
#print axioms CompleteLoopFixedLoanShocks.worth_eq_drop_not_at_limit_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.price_eq_sup_worth_sharp_witness

#print axioms CompleteLoopFixedLoanShocks.bracket_slope_nonpos_of_best
#print axioms CompleteLoopFixedLoanShocks.bracket_le_of_best
#print axioms CompleteLoopFixedLoanShocks.bracket_eq_of_best_of_slack
#print axioms CompleteLoopFixedLoanShocks.bracket_condition_of_best
#print axioms CompleteLoopFixedLoanShocks.euler_condition_of_best_of_slack
#print axioms CompleteLoopFixedLoanShocks.bracket_eq_drop_slack_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.bracket_condition_sharp_witness
#print axioms CompleteLoopFixedLoanShocks.support_conditions_of_best
#print axioms CompleteLoopFixedLoanShocks.owe_support_necessary
#print axioms CompleteLoopFixedLoanShocks.bracket_le_drop_open_NEGATIVE
#print axioms CompleteLoopFixedLoanShocks.support_conditions_sharp_witness
end CompleteLoopFixedLoanShocks
