# Capital that starts in the wrong sectors

Module: `CoreWrongSectors.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CoreSectors.sector_loop` starts with every sector's stock in the best proportions. Here the first stocks are any stocks above zero.

At the first date each sector works with the stock it has, and less is made than with the best stocks. At the end of the date the next
stocks are put together, and the core turns capital and the final good into each other one for one. So the wrong start lasts one date. From the
second date on every sector has its best stock.

## Results

- `left_le` (**PROVED**): output is a part of what the best stocks would give. That part is below one as soon as one stock is not the best.
- `wrong_date` (**PROVED**): each sector makes its good from its own stock, goods are used up by name, each stock is paid its own rate, no
  firm of any size makes a profit, and all stocks together get capital's part of output.
- `wrong_loop` (**PROVED**): the complete loop with no last date from such a start. At the first date it names output, the sectors, what each
  household has, and every use of output.
- `wrong_witness` (**PROVED**): yearly numbers. Each of two sectors has half of all capital, where two thirds and one third would be best. At most 5% of
  the first date's output is lost.
- `mended_by_wear` (**PROVED**): when old stocks stay where they are and only new capital can be placed, each gap shrinks at the rate of wear.

## NEGATIVE

- `unlike_pay_NEGATIVE`: at the first date a unit of one stock is not paid what a unit of another is.
- `by_share_NEGATIVE`: when each stock grows in the same proportion as all capital, no wrong share is ever mended.

## Limits

- Everybody holds the same part of every stock at the start. People who hold unlike parts have unlike incomes at the first date. That economy
  is **OPEN**.
- A stock that is too large is turned back into the final good at its worth, as everywhere in the core. If it can't be, the way back can take many
  dates, and prices, claims and votes on that way are **OPEN**.
- What is lost at the first date, with the institution's levy, stays within the core's bound on levies.
- At the first date the split of the institution's levy is given and not voted.
- A part of the first date's new compute may be paid out of other income from claims, because its rent is lower than with the best stocks.
- Firms want all the compute there is at the start. That is a condition on the first numbers.
- All stocks wear at one rate.
