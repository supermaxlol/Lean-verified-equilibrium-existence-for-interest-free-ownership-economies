# Stage 1808: Firm optimisation obstruction and derived contestability intensity

Status: PARTIAL. Counts unchanged 0 / 2 / 10, no upgrade.
Author: Shehzad Ahmed.
File: `FirmContestability1808.lean`.
Imports: `FirmEntryContestability1805` (which brings in Stage
1803 `ConstructiveDatedEconomy1803` and Stage 1802
`RestatedCanonicalSemantics1802`).

## What is proved

1. Firm labour choice, exact obstruction. `firmProfitAtLabour
   par t z L := output par t z - wage par t z * L`, with output
   independent of `L` because labour is not in Stage 1803
   production (`outputAtLabour_const`,
   `outputAtLabour_increment`, marginal product of labour
   defined as 0). At a positive wage,
   `firmProfitAtLabour_le_zero_labour` (nonnegative `L` earns at
   most zero hiring), `firmProfitAtLabour_lt_zero_labour_of_pos`
   (strict for positive `L`), and `interior_hours_not_optimum`
   (`L = card I > 0` earns strictly less than `L = 0`).
   `wage_eq_marginalProductLabour_iff` and `wage_eq_zero_iff`:
   wage equals marginal product of labour iff wage is 0 iff
   `alpha = 1` or output is 0 (positive holder count), composed
   in `wage_eq_mpl_iff_alpha_or_output`.
2. Capital marginal returns. `marginalReturnK := shock t *
   techA`, `marginalReturnKc := shock t * techAc`, with exact
   increments `output_increment_K` and `output_increment_Kc`
   (state update `{z with K := z.K + h}` and the `Kc` analogue).
   `split_positive_both`: interior `invShareK` in `(0, 1)` and
   positive investment give `0 < invK` and `0 < invC` whatever
   the returns. `split_positive_in_lower_return_K`: if
   `marginalReturnK < marginalReturnKc` the split still invests
   positively in the lower-return capital, so the share rule is
   not a return-maximising corner unless returns are equal.
3. Contestability intensity derived from named bounds.
   `uniform_floor_of_bounds`: along any path `z : Nat ->
   DatedState I` (successor path not required) with `lam` in
   `[0, 1)`, `card >= 2`, nonnegative legacy base and saving
   amounts, shares at most 1, a uniform lower bound `smin > 0`
   on aggregate saving and a uniform upper bound `B > 0` on the
   legacy base at every date, setting `rho := smin / B` and
   `phi := rho * (1 - lam) * (1 - 1 / card) / (1 + rho)` gives
   `0 < phi` and every successor share at most `1 - phi`. The
   intensity step is `rho * legacyBase <= rho * B = smin <= S`
   at every date; `UniformContestability phi rho lam card`
   holds by construction; the bound composes Stage 1805
   `successor_le_of_uniform_path`.
4. Headline `headline_PARTIAL` assembles 1 to 3 on the explicit
   domains.

## Witness

- `witness_firm_concrete` at the Stage 1803 witness: wage
  `3 / 4`, firm profit `9 / 4` at `L = 1` (interior hours
  `card (Fin 1) = 1`) against `3` at `L = 0`, strict.
- `witness_investment_concrete` at the Stage 1805 witness:
  marginal returns `2` and `1`, investment `3 / 2`, `invK =
  invC = 3 / 4`, positive investment in the lower-return
  compute capital despite the return gap.
- `witness_uniform_concrete`: `uniform_floor_of_bounds` applied
  to the constant Stage 1805 witness path with `smin = 3 / 4`,
  `B = 7 / 4`, so `rho = 3 / 7` and `phi = 3 / 40`, exactly the
  Stage 1805 earned floor; successor share 0 is at most
  `1 - 3 / 40` at every date. All path hypotheses reduce to the
  constant witness values and are discharged by `norm_num` with
  `Fin.sum_univ_two`, following the Stage 1805 witness pattern.

## NEGATIVE

- `floor_and_firm_NEGATIVE`: the floor `1 / 8` is not earned at
  the Stage 1805 witness (earned floor `3 / 40 < 1 / 8`),
  composed from Stage 1805 `floor_not_earned_NEGATIVE`; and at
  the Stage 1803 witness wage `3 / 4` is not the marginal
  product of labour, interior hours earn strictly less than
  zero hiring, and `L = 1` does not maximise firm profit over
  nonnegative `L`.
- `investment_split_NEGATIVE`: marginal returns differ (`2`
  against `1`) yet both split investments are positive,
  including in the lower-return capital.

## Four tests

1. Witness applies the headline parts: `witness_firm_concrete`
   applies the firm obstruction at concrete numbers,
   `witness_uniform_concrete` applies `uniform_floor_of_bounds`
   itself to the constant witness path and reads off
   `phi = 3 / 40`, and `witness_investment_concrete` applies the
   split and marginal-return definitions concretely.
2. NEGATIVE drops one named hypothesis or condition:
   `floor_and_firm_NEGATIVE` drops the uniform intensity (floor
   `1 / 8` not earned) and the degenerate wage condition
   (`alpha = 3 / 4`, output `3`, wage `3 / 4` not equal to the
   zero marginal product, interior hours not optimal);
   `investment_split_NEGATIVE` drops return equality and the
   corner conclusion fails.
3. Composition uses earlier theorems: `uniform_floor_of_bounds`
   composes Stage 1805 `successor_le_of_uniform_path` (and
   through it `successor_share_le_earnedFloor` and the Stage
   1801 mixing bound); `floor_and_firm_NEGATIVE` composes Stage
   1805 `floor_not_earned_NEGATIVE`; the wage characterisation
   unfolds the Stage 1803 wage and output definitions.
4. Hollow test: no conclusion is a supplied hypothesis, a
   structure field, or an unfolded definition restated. The
   firm conclusions are strict inequalities derived from
   positive wage and labour-free production; the uniform floor
   `phi` is constructed from `smin`, `B`, `lam` and `card` and
   the intensity inequality is proved, not assumed; the only
   definitional facts are named as such (`outputAtLabour_const`,
   marginal product of labour zero).

## Honest limits

- General firm optimisation with labour inside production
  remains OPEN. It needs a production restatement (labour as an
  argument of output, then first order conditions), not a
  reinterpretation of the Stage 1803 definitions. This stage
  proves the obstruction exactly; it does not supply the
  restated model.
- The uniform contestability floor is derived only under the
  named uniform bounds `smin` on aggregate saving and `B` on
  the legacy base, plus the one-step domains at every date. It
  is not derived from primitives alone, and no path is shown to
  satisfy the bounds endogenously.
- The investment split rule is shown not to be a
  return-maximising corner under unequal returns; no optimising
  investment rule is constructed.
- Label PARTIAL, counts unchanged 0 / 2 / 10.

## Compile

`~/workspace/lean-local-check/check.sh
~/workspace/residual-1785/drafts1807/FirmContestability1808.lean`
exit 0, 0 warnings. Qualified `#print axioms` on
`headline_PARTIAL`, `uniform_floor_of_bounds`,
`interior_hours_not_optimum`, `witness_firm_concrete`,
`witness_uniform_concrete`, `floor_and_firm_NEGATIVE` and
`investment_split_NEGATIVE`: standard axioms only (propext,
Classical.choice, Quot.sound), no sorryAx.


Two finish lines: engineering verification is separate from the research target, one minimal heterogeneous productive and compute economy on a single recursively reproducing endogenous path with household and firm optimisation, production, distribution, saving, investment, ownership, prices, clearing, successor, viability and TVC derived. This stage is PARTIAL against that target.


Audit repair: `headline_witness` applies the joint headline at the Stage 1805 witness and constant path. `negative_wage_NEGATIVE` drops positive wage: alpha 2 gives wage -3 and reverses the interior-hours inequality. Constant path is not claimed successor iteration.

Audit repair: `firmProfitAtLabour_card_eq_profit` bridges the counterfactual objective to Stage 1803 profit at full labour; `marginalProductLabour_eq_quotient` identifies MPL with the zero increment quotient; echoed return-gap conclusions removed from `split_positive_in_lower_return_K` and `headline_PARTIAL`.
