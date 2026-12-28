# With one ballot on two questions, no outcome may be left

Module: `CoreNoSurvivor.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

In the core each ballot changes one thing at one node: how the levy is split, or how much is invested in compute. `CoreJointBallot` asks what happens when one ballot may change both. It left open whether some outcome always
survives. The answer is no. This file gives an economy of the core where separate votes have an outcome, and where one ballot on both questions is carried against every outcome.

## The idea

Three people, one vote each, two needed. The owner lives from claims. The second person works and owns nothing. The third works, owns a little, and hardly cares for the next date.

- The second and the third want the levy on claims, so that is where separate votes put it.
- The second wants more compute whenever the owner does, because others pay for it. The third never wants more.
- So the owner decides alone how much is invested. With little compute the owner wants more. With all that can be used the owner wants less. So the owner ends where one more unit is worth just what it costs.
- There the owner loses nothing from a little more compute, and the second gains. So the two trade: a little less levy on claims, a little more compute. Both gain, and they are a majority.

## PROVED

- `won_over`: the last step, for any economy of the core, with shocks, closures and small loans. It is about one node.
- `Outcome.start`: what the accounts say about the first two dates of any outcome with no last date.
- `worth_first`: what new compute is worth to each household at the first date, in goods.
- `owner_floor`: a floor on what the owner carries on. It does not know the cost of new compute, the compute at the start, or how patient the others are. This is what lets the numbers be chosen in order.
- `none_survives`: in an economy that meets `Givens`, a ballot on both questions is carried at the first date of every outcome.
- `tri_givens`: such economies exist. The order of choice is: the technology, then the compute at the start, then the cost of new compute, then how patient the third person is.
- `tri_exists`: the core's separate votes have an outcome there, with no last date.

## NEGATIVE

- `no_survivor_NEGATIVE`: the two together. The economy has yearly numbers for technology, wear, the levy and the owner. The compute at the start, the cost of new compute and the third person's patience are small numbers that exist and are not computed. It has an outcome of the separate votes, and none of its outcomes stands when one ballot may set both.

## What is known already

That a majority may find no winner when it votes on two questions at once is an old result (Plott 1967, McKelvey 1976). That voting on one question at a time can give a stable result is old too (Kramer 1972, Shepsle 1979). What is added here is that
it happens inside this economy, with its prices, its capital, its owners and workers, and no last date. It is a reason for the core's rule that each ballot has one question.

- C. R. Plott, A notion of equilibrium and its possibility under majority rule, American Economic Review, 1967.
- G. H. Kramer, Sophisticated voting over multidimensional choice spaces, Journal of Mathematical Sociology, 1972.
- R. D. McKelvey, Intransitivities in multidimensional voting models and some implications for agenda control, Journal of Economic Theory, 1976.
- K. A. Shepsle, Institutional arrangements and equilibrium in multidimensional voting models, American Journal of Political Science, 1979.

## Limits

- **Some economies, not all.** In others an outcome survives (`CoreJointBallot.alike_survive`, `CoreJointBallot.package_proof`).
- **The third person is very impatient.** The proof only says that a patience low enough exists. With rough numbers worked by hand it asks for less than one part in a million, and new compute must be cheap to build. The bounds are crude. How patient that person could be is
  not worked out.
- "Every outcome" means every vote equilibrium whose capital stays in a band above zero, and whose floor on compute is no more than the compute at the start and one that the rent can always pay for (`Outcome.full`).
- **Voters take prices, returns and capital as given**, as everywhere in the core. So the ballot that is carried need not be better for them in the end.
- It is shown at the first date only. The future is certain, and there are no loans.
- Nothing is said about what happens after such a ballot, or about an order in which proposals are made.
