# With no last date the vote on new compute can end in two ways

Module: `CoreTwoAnswersForever.lean`. Label: **NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

## NEGATIVE

- `two_answers_for_ever_NEGATIVE`: an economy of the core with no last date has two vote equilibria. In one nothing is spent on new compute at the first date. In the other
  the whole rent of compute is, and less capital is carried to the second date. It holds for a class of economies, whenever new compute is dear enough and the workers' first
  claims are small in proportion.
- `two_answers_yearly_witness`, `town_yearly`: the givens hold for the core's yearly technology, with patience `0.96` and curvature 2 for the owner and curvature 3 for the workers.

## The economy

Four people with one vote each, so three are needed. Person 0 is the owner, who also works. Persons 1 and 2 are alike and hold a small part of the first claims. Person 3
starts with nothing. No levy, no risk, financing open. Compute earns a rent at the start and doesn't wear out. New compute is paid from its rent and from nothing else: `topUp` is zero.

## Why

New compute is dear, so the rent buys nearly none of it. But the owner pays the rent all the same, and carries less capital on. Then pay at the second date is lower. A worker with curvature
above one who eats less values an addition to pay more. So where the rent is spent, workers 1 and 2 want it spent, and where it is kept they want it kept. Every group of three has one of
them in it.

## How

1. `Town.band`, `low_level`: a band for capital that is found first, from technology, the start and the owner alone. The owner's own pay keeps capital up. It doesn't know the cost of compute, the
   first claims of the workers or their patience.
2. `Town.numbers`: then the patience below which the three workers never save, the first date included.
3. `Town.runs`: two helper economies with the same four people. In one the owner decides at the first date, in the other person 3 does. After it everybody has one vote.
   `first_none`, `first_all`, `later_all` say what each spends.
4. `Town.near` and `CoreRentPaths.two_seconds`: as compute gets dearer, capital at the second date tends to one number in the first helper and to a lower one in the second.
5. `gain_falls`: so there is a holding of first claims between the two, `ξ / u`, at which workers 1 and 2 want nothing spent in the first and all in the second.
6. `votes_of_line`: then both are outcomes with one vote each at the first date too.

## Limits

- **The workers' patience is not yearly.** It is some number above zero, and it can be far below any yearly number. In rounded numbers two outcomes also turn up at patience 0.9, with one owner and two workers. That is a guide only and is not proved.
- **Compute has to be dear.** No size is given for how dear, or for the gap between the outcomes.
- **The outcomes differ in the first vote only.** After it the workers hold no claims, and the vote goes one way. Whether a vote can go two ways again and again is **OPEN**.
- What people eat is not compared. On two dates everybody eats less where the rent is spent (`CoreTwoAnswers`).
- Voters take capital and returns as given, as everywhere in the core (`yInv`).
- Compute doesn't wear out, and everybody works.
- No levy and no risk. The split of the levy is fixed, since it says nothing.
- `Town.more` asks that more capital makes more at the first level of compute. `MktReg` alone does not say so.
