# One economy: named stocks, steady growth, and people born and dying in families

Module: `CoreOneEconomy.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CoreSectors`, `CoreGrowth` and `CoreFamilies` each read something from an equilibrium of
the core. This file reads all of it from one equilibrium of one economy, in levels.

The economy has sectors that use each other's goods, and each sector has its own stock
of capital. Skill grows, and families grow. People are born and die, and every person
who lives owns a named part of every named stock. There is an institution with a
levy, financing that closes after a failed repair, and votes by claims on the levy's split
and on investment. There is no last date.

## PROVED

- `out_make`: output with compute rationed is the plain product of capital, labour and the
  compute in use.
- `stocks_at`: at every node of a growing equilibrium with a network of sectors, each stock
  is owned in full by living people. It rolls on as the old stock less its wear and the new
  capital put there. New claims equal new capital, stock by stock. After a failed
  repair nobody takes up new claims on any stock. Claims of those who die pass inside the
  family, stock by stock. Every good and all output are used up by named uses. No firm of any
  size in any sector makes a profit.
- `people_plan`, `people_moves`: each family's plan, person by person and in levels, catches up
  with every other plan it can pay for, and no decisive group of living people gains
  from another split or another investment.
- `one_economy`: one equilibrium with no last date has all of this, for any network that
  meets the conditions and for any people. Capital stays between `m0 * G ^ t` and
  `M * G ^ t`, and with growth it passes every bound.
- `one_economy_witness`: yearly numbers, two unlike sectors, 2% growth in skill, one birth in
  each family each year, lives of 80 years, and real cuts of which the first closes
  financing.

## NEGATIVE

- `stock_without_heir_NEGATIVE`: if a family dies out and leaves claims, the claims of the
  living on EVERY stock fall short of it.
- The parts keep their own: `CoreSectors.unlike_wear_NEGATIVE`,
  `CoreGrowth.too_fast_NEGATIVE`, `CoreFamilies.no_heir_NEGATIVE`,
  `CoreShortLives.short_lives_NEGATIVE`.

## Limits

- The limits of the three files stay. All stocks wear at one rate, and the first stocks are
  in the best proportions. No shock hits one stock alone. Growth is given and steady.
  Hours are fixed. Everybody is born into a family, and each family always has a living
  member.
- `H` is how fast a family's labour grows with its size. The list of people is not tied to
  it: `families` may name more or fewer people than `H` says. A family counts a member
  with the weight `part ^ σ`, and dates with `β w H ^ (σ - 1)`.
- That a person whose part stays fixed does as well alone is stated for the economy in units
  that take growth out (`FamilyLoop.alone`).
- Sectors' goods all go into one final good. Unlike baskets of goods are in `CoreGoods`, and are
  not joined here.
