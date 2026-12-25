# Checks, evasion, and moving to another channel

Module: `CheckingAndMoving.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stage 1870 caps one way of turning wealth into rules, and names evasion and other
channels as open. Stage 1871 gives checkers a weight and does not say when a check
deters. This file answers both with the test of `BoundedPenalty`: a channel tempts when
the gain from using it, if not caught, beats the fine, if caught.

## Results

- `all_or_nothing` (**PROVED**): someone who may pick any channel is kept out of all of
  them exactly when each one is checked at least as often as its own need. One channel
  below its need is enough to keep evasion alive.
- `least_checks` (**PROVED**): the least total cost of checking that keeps people out of
  every channel is the sum of each channel's cost times its need, and it is reached.
- `fine_within_wealth` (**PROVED**): when a fine cannot pass what a person owns, the need
  goes to one as wealth goes to nothing. A budget that checks less than always leaves
  some person who is not deterred.

## Witness and NEGATIVE

- `two_channel_witness`: two channels with the checks that close both.
- `one_cap_NEGATIVE`: the checks that closed the first channel are doubled, and the
  second is left as it was. Evasion goes on through the second.

## Limits

- One person who weighs gain against fine. Mistaken charges are not in it.
- Who pays for the checks is the levy of the core, `CompleteLoopRepairLedger`.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1870: evasion and moving to other channels.
- 1871: when checks deter, and the least they cost.

The older statements and their labels are unchanged. This result stands beside them.
