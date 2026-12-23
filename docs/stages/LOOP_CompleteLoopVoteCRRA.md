# Votes in an economy with CRRA households and any depreciation

Modules: `CompleteLoopVoteMarket.lean`, `CompleteLoopVoteCRRA.lean`,
`CompleteLoopVoteCRRAExistence.lean`, `CompleteLoopVoteCRRAChain.lean`,
`CompleteLoopVoteCRRAWitness.lean`. Label: **PROVED** under an
assumed capital range (named gaps below). Author: Shehzad Ahmed.

The first votes piece (`LOOP_CompleteLoopVote.md`) covers log utility and full depreciation. This one
puts the same two votes on the CRRA household side of `CompleteLoopVoteHouseholds`, at any depreciation
rate. Households vote on who pays the levy, wages or capital income, and on how much of the compute rent
is invested in capacity. The votes change incomes, saving, capacity and output, and those change who
owns what and how the next vote goes.

## The capacity floor is a rule

With CRRA utility returns must stay in a range, so capacity cannot run down to nothing. The floor here
is not a bound assumed of the equilibrium. It is a rule: the first call on the rent keeps capacity at a
small floor `cl`, and households vote on the rest. One inequality on primitives, `floor_rent`, makes
the rent enough for it (`base_le_rent`). Goods balance with that spending included.

## Output, rent and wages are inputs

The economy carries a production side (`Mkt`): output, compute rent and demand for compute at given
capital and capacity, and the shares of capital, compute and labour. `MktReg` lists what the votes ask of
it. `fixedL_reg` proves all of it for the core's production, with labour fixed and compute rationed.
`CompleteLoopVoteHours` gives it chosen hours, with labour paid net of the cost of work. The primitives `E.P.α`, `E.P.γ`, `E.P.A` and `E.P.Lbar` are not the technology unless `prod = fixedL E.P`.

## Results

| Result | Content |
| --- | --- |
| `path_fixed_limit` | Any sequence of maps of a box of paths into itself, each date continuous, has finite-horizon fixed points with a limit, and each date's equation passes to it. Reusable. |
| `vote_equilibrium_exists` | Under `CHyp` and any voting rule with continuous weights, a path on which capital is what households supply, capacity is what the floor rule and the voted investment build, and no split and no investment share beats the one in force at any date. |
| `vote_chain5_closes`, `vote_chain5_exists` | The milestone chain at every date on every such equilibrium: events, evidence, recognition, what each household owes, financing, compute clearing and rent, incomes, budgets, whole-plan optimality with a vanishing tail, ownership, governance, the institution, goods balance. |
| `split_vote_is_utility_vote5`, `invest_vote_is_utility_vote5` | A household prefers an option exactly when it gives more CRRA lifetime utility at the coming returns. |
| `split_top5`, `split_bottom5` | The levy goes to capital income when a decisive coalition holds more labour than claims, and to wages when it holds more claims than labour. |
| `owners_keep_scarce5`, `workers_build_full5`, `full_meets_demand5` | Decisive owners leave compute short and keep a rent. Decisive workers build all that is useful, and the rent is then gone if it can pay for it. |
| `fixedL_reg`, `fixed_labour_clears` | The core's production meets `MktReg`, and with it the compute market of `CompleteLoopRationed` clears at every date. |
| `votes_change_crra_economy` | The witness below. |
| `low_quota_NEGATIVE` | Drop only the quota of one half. With a quota of one quarter there is no vote equilibrium. |

## Witness

Curvature `2`, patience `1/128`, depreciation `1/2`, `Y = 256 K^{1/2} C^{1/4} L^{1/4}`, upkeep `1/16` of output.
One owner with `5/9` of the claims and no labour, two workers with `2/9` of the claims and half of the
labour each. An equilibrium exists under each ballot and the chain closes on it. On **every** equilibrium:

| | votes by claims | one household one vote |
| --- | --- | --- |
| who pays the upkeep at date 0 | wages, all of it | capital income, all of it |
| net wages at date 0 | 45 | 60 |
| what the owner owes at date 0 | 0 | 25/3 |
| compute at date 1 | below demand, rent positive | equal to demand, no rent |

The patience is low because the start condition below needs a low saved fraction when the owner holds a
majority of claims. The witness shows that the conditions can hold together. It is not a calibration.

## Reused

`CompleteLoopVoteHouseholds` for the whole household side; `ballot_limit`, `Carries`, `rpow_tangent`
and the compute market of the log votes; `CompleteLoopOneChain` (`sOpt_mono`, `utilC`);
`CompleteLoopCRRADated` (`dated_crra_bellman`, `Acoef`); `FixedPointToolkit.brouwer_interface`; Stage 1265
`VotingRule`; Stage 1081 `Decisive`; Stage 1862; the institution's levy path.

## Assumptions and gaps

- **The capital range is assumed** (`top`, `bot`), with the return range (`ret_lo`, `ret_hi`) and the
  bounds on discounted factors (`hk`, `hρ`, `hr`). `CompleteLoopOneChain` assumes the same kind of
  range. Deriving it is the capital range piece.
- **The floor rule is not derived from the vote.** Whether households would vote for it themselves
  when compute is very scarce is OPEN.
- One curvature, labour with the most patient, and starting claims of at least `ℓ_j (1 - ulo)`, so that
  claims and vote weights are never negative.
- Voters take the coming returns, wages and votes as given, and look one date ahead on investment. The
  two questions are voted on one at a time.
- Both sides can pay every split on the menu (`cap_ok`, `wage_ok`). An institution that fails after an
  unpaid levy is not modelled on the path.
- This is a chain of its own, not a corollary of `one_chain_milestone`, where output depends on capital
  alone and capacity is fixed. The household side is the shared part (`one_chain_is_block`).
- Labour's part of the levy is charged by labour share, as a head charge, so the split does not change
  output. A levy on hours is not covered.
- The only production side built so far has fixed labour. Curvature one is the log version. Uniqueness is not claimed.
