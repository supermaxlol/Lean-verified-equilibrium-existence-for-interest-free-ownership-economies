# The price of access: who sets it, what it takes, and what caps it

Module: `PriceOfAccess.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stage 1867 has a rent of fee less cost, times users, with all three given. Here users
answer to the fee and the owner of the gate sets it. The rent of Stage 1867 is read off
at the end.

`DiscriminationRent` and `VerificationMonopolyRent` take the number served as given, so
the answer of users to the fee is worked out here.

## Results

- `best_fee` (**PROVED**): with `a - b f` users at fee `f` and cost `k` each, the owner's
  best fee is `(a / b + k) / 2`, above cost whenever anyone would pay more than cost.
- `loss_is_half` (**PROVED**): the users who are priced out lose exactly half of what the
  owner takes, over and above what the owner takes from those who pay.
- `rival_caps` (**PROVED**): a second route at cost `k'` caps the fee at `k'`. When `k'`
  is the owner's own cost, the rent is zero and nobody who values access above cost is
  shut out.

## Witness and NEGATIVE

- `fee_witness`: ten users at no fee, one fewer for each unit, cost 2. The fee is 6, four
  users pay, the rent is 16, and the loss of the others is 8.
- `given_users_NEGATIVE`: with the number of users given, as in Stage 1867, the rent has
  no best fee: a higher one always takes more.

## Limits

- Users in a straight line, and one fee for all.
- A second route is a real one: `RoutesUnderOneHand` says when it is under another hand.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1867: demand that answers, a fee that is set, and the loss of those shut out.
- 1972 and 2015: the price of access and the rent.

The older statements and their labels are unchanged. This result stands beside them.
