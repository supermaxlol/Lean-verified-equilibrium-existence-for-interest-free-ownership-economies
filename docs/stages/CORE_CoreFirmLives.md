# Firms that enter, leave and fail

Module: `CoreFirmLives.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

In the core one producer makes everything, and in `CoreSectors` one in each sector. Here each
sector has many firms, and firms come and go. **This changes nothing for households, for two
reasons: returns to scale are constant, and all firms that are there use the sector's one best
technique.** Then a firm with a tenth of the inputs makes a tenth of the output, and it
does not matter who holds which part. Where one of the two reasons fails, so does the result, and
the NEGATIVEs below show how.

A history of firms (`Lives`) gives each firm a size, a skill and a damage at every node, and
all three may follow what has happened. A firm enters when its size goes from zero to
positive, and leaves the other way. A firm **fails** when a shock damages its stock, or when it
loses its skill. Failing is not bankruptcy: there is no debt here, so no promise is broken.
What a shock destroys is paid through the shared levy of `CoreHits`, by named people.

## Results

- `firm_loop` (**PROVED**): for each pattern of damage to the sectors there is one equilibrium
  with no last date, and it serves every history of firms with that damage. At every node
  (`FirmNode`) the firms' stocks, labour, compute, goods and output add up to the sector's. Each
  firm makes its output itself and breaks even. No firm on the list, there or not, has a
  plan of any size with a profit. Households own each firm, and claims on all firms return the
  same. A firm never loses more than it has, and named people pay for each loss. Between
  nodes (`FirmStep`) each holder's claims are accounted for. Who holds a firm that leaves
  moves what is left of it into the sector's other firms.
- `FirmNode.leaves` (**PROVED**): a firm that has lost its skill loses on every plan that makes
  anything. So leaving is its own best choice.
- `separate_firms` (**PROVED**): no plan of separate claims on firms does better than the pool.
- `lives_witness` (**PROVED**): yearly numbers. A cut hits a firm, which loses no more than it has. At
  the next date it has lost its skill and has left, and another firm has entered and holds the
  sector's stock.

## NEGATIVE

- `better_firm_NEGATIVE`: at any prices at which a firm with the common technique breaks even, one
  firm with a better technique kept to itself has profit without bound.
- `fixed_cost_NEGATIVE`: with a cost for each firm and date that does not grow with size, every
  firm that is there loses at the core's prices, however small the cost.
- `least_size_NEGATIVE`: with a least stock for each firm, a sector has room for only so many
  firms, and for none if its stock is below that.
- `alone_NEGATIVE`: if the holders of a failed firm paid for its loss alone, claims on firms would
  not return the same.

The second and third show that the core's allocation is not one that such firms would carry
out. They do not show that no other equilibrium exists.

## Limits

- Size, skill and damage are data. People know their chances. The theory does not decide how
  many firms there are or which of them grow, since with constant returns nobody gains or
  loses by it.
- Capital moves between firms of one sector at the start of a date, at no cost and at its
  full worth. So a firm that leaves hands on all that is left of it.
- The damage is a bounded part of output, at most a part `b` for a firm of size one, and it is
  mended the same date, as in `CoreHits`.
- A firm that is hit still produces in full at that date, as in `CoreHits`. The loss comes out of what
  is made. So it is the loss of skill that makes a firm leave, not the damage.
- No debt and no default. No firm has power over prices. No firm keeps a better
  technique to itself, so there is no reward for finding one.
- The list of firms is finite.
