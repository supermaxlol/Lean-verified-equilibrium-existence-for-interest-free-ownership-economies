# The core with people who are born and die inside families

Module: `CoreFamilies.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

The core has a fixed list of households, and each plans for ever. Here each household is
a family. People are born into it and die, at dates and after shocks of any kind.
There is no bound on how many people live, and none on how many are ever born.

A person who lives at a node has a part of the family's claims and the same part of its
labour. When somebody is born or dies the parts change. What moves then is a gift or
an inheritance, and it stays in the family.

## PROVED

- `family_utility`: a family that counts each member with the weight `part ^ σ` can't do better with
  a given amount than to divide it by the parts.
- `family_plan`: the family's plan, person by person, catches up with every other plan
  of claims and of what each person eats.
- `alone_best`: a person whose part never changes again has the best plan for itself
  alone, with its own claims and wages. It needs no care for others.
- `family_accounts`: at every node the claims of the living add up to capital, what
  they eat to what the core's households eat, and their labour to all labour. Each
  person's own budget and limits hold.
- `people_down`: with votes by claims, no group of living people that is decisive gains
  from another split or another investment.
- `families_loop`: the complete loop with no last date and all of this.
- `families_witness`: yearly numbers. One person is born in each family each year, lives
  80 years and dies. Cuts come and the first one closes financing.

## NEGATIVE

- `no_heir_NEGATIVE`: if a family dies out and leaves claims, the claims of the living
  no longer add up to capital.

## Limits

- **Everybody is born into a family.** A person who comes with labour, no claims and no
  family is not covered. The missing step is a labour share that differs by node inside
  the core's proof.
- A family always has a living member, and an heir is always of the same family.
- The family's part of all labour stays fixed. More people in it means less labour each.
  `CoreGrowth` lets families grow at a steady rate.
- The family cares for people not yet born as the core's household cares for its own
  later dates. Lives without such care are in `CoreShortLives`, with a NEGATIVE.
- A person's part of claims and of labour is one number. The family sees to that by
  gifts between dates, and no rule here says who must agree.
- A vote counts a person's gain by the family's plan.
